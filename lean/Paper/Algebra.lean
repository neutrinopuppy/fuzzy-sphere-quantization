module
public import Paper.Core

/-! Equations (24)–(33) for an arbitrary axial multiplier. -/
@[expose] public section
noncomputable section
namespace Axial
open scoped Matrix
variable {n : ℕ}

lemma real_act (x : ℝ) (A : Mat n) : x • A = (x:ℂ) • A := by
  ext i j
  exact Complex.real_smul

lemma map_real (e : Mat n ≃⋆ₐ[ℂ] Mat n) (x : ℝ) (A : Mat n) :
    e (x • A) = x • e A := by rw [real_act,map_smul,real_act]

lemma map_adj (e : Mat n ≃⋆ₐ[ℂ] Mat n) (A : Mat n) : e Aᴴ = (e A)ᴴ :=
  map_star e A

namespace Data
variable (D : Data n)

lemma complete :
    let U : Mat n := D.hermZ.eigenvectorUnitary
    Uᴴ*U = 1 ∧ U*Uᴴ = 1 := D.hermZ.eigenvectorUnitary.property

lemma adjW : D.Wᴴ = D.X - Complex.I • D.Y := by
  rw [W,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,D.hermX.eq,D.hermY.eq,
    Complex.star_def,Complex.conj_I,neg_smul,sub_eq_add_neg]

variable {D} {L : Mat n} {S : Mat n → Mat n} (E : D.Equations L S)
include E
lemma Equations.products :
    D.W*D.Wᴴ = D.R^2 • (1:Mat n) - D.Z^2 + (2*D.h:ℝ) • (L*D.Z) ∧
    D.Wᴴ*D.W = D.R^2 • (1:Mat n) - D.Z^2 - (2*D.h:ℝ) • (L*D.Z) := by
  have k : Complex.I • (D.X*D.Y-D.Y*D.X) = -((2*D.h:ℝ) • (L*D.Z)) := by
    rw [← comm,E.xy,smul_smul,← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_smul,
      real_act,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [D.adjW,W,← E.sphere,add_sub_cancel_right,neg_eq_iff_eq_neg.mp (Eq.symm k)]
  simp only [mul_add,mul_sub,add_mul,sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    Complex.I_mul_I,neg_one_smul,sq,smul_sub]
  constructor <;> abel

lemma Equations.raising (hs : S D.W = S D.X + Complex.I • S D.Y) :
    comm D.Z D.W = (2*D.h:ℝ) • S D.W := by
  have he : comm D.Z D.W = comm D.Z D.X - Complex.I • comm D.Y D.Z := by
    simp only [W,comm,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,smul_sub]
    abel
  rw [he,E.zx,E.yz,hs,smul_smul,← mul_assoc Complex.I Complex.I,Complex.I_mul_I,neg_one_mul,
    neg_smul,sub_neg_eq_add,add_comm,real_act,Complex.ofReal_mul,Complex.ofReal_ofNat,
    smul_add,smul_smul,mul_comm Complex.I (2*(D.h:ℂ))]

lemma Equations.assoc :
    (D.R^2 • (1:Mat n) - D.Z^2 + (2*D.h:ℝ) • (L*D.Z))*D.W =
    D.W*(D.R^2 • (1:Mat n) - D.Z^2 - (2*D.h:ℝ) • (L*D.Z)) := by
  rw [← E.products.1,← E.products.2,mul_assoc]

theorem Equations.spectral {f : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hl : D.basis L = diag (f ∘ D.v))
    (hs : S D.W = S D.X + Complex.I • S D.Y)
    (hm : ∀ i j, D.basis (S D.W) i j = (m (D.v i) (D.v j):ℂ)*D.w i j) :
    D.Spectral f m := by
  have e := congrArg D.basis E.products.1
  have e' := congrArg D.basis E.products.2
  simp only [map_mul,map_adj,map_add,map_sub,map_real,map_one,map_pow,D.diagonalize,hl] at e e'
  refine ⟨e.trans ?_,e'.trans ?_,?_⟩
  · ext i j
    by_cases h : i = j <;> simp [diag,Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal,
      mul_assoc,h,car,Complex.real_smul]
  · ext i j
    by_cases h : i = j <;> simp [diag,Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal,
      mul_assoc,h,out,Complex.real_smul]
  intro i j
  have r := congrArg D.basis (E.raising hs)
  rw [comm,map_sub,map_mul,map_mul,D.diagonalize,map_real] at r
  have a := congrArg (fun x : Mat n => x i j) r
  simp only [diag,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.smul_apply,hm,Complex.real_smul] at a
  push_cast at a ⊢
  linear_combination a

end Data
end Axial
