module
public import Paper.Weyl

/-! The singular axial multiplier. Only invertible Z is used.
The derivative is computed in the noncommutative matrix algebra. -/
@[expose] public section
noncomputable section
namespace Axial
open scoped Matrix Matrix.Norms.Frobenius
variable {n : ℕ}

namespace Pole
variable (a b : ℝ)
def f (x : ℝ) := a + b / x^2
def primitive (x : ℝ) := a*x - b / x
def mean (x y : ℝ) := a + b/(x*y)
def prim (Z : Mat n) := a • Z - b • Z⁻¹
def value (Z : Mat n) := a • (1 : Mat n) + b • (Z⁻¹)^2

lemma J1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt (primitive a b) (f a b x) x := by
  have h := ((hasDerivAt_id' x).const_mul a).sub (((hasDerivAt_id' x).inv hx).const_mul b)
  unfold primitive f
  simp only [div_eq_mul_inv]
  simpa only [mul_one,neg_div,one_div,mul_neg,sub_neg_eq_add] using! h

lemma inverse_deriv {Z : Mat n} (hz : IsUnit Z) (A : Mat n) :
    HasDerivAt (fun t : ℝ => (Z+t • A)⁻¹) (-(Z⁻¹*A*Z⁻¹)) 0 := by
  obtain ⟨u,rfl⟩ := hz
  have q := hasFDerivAt_ringInverse (𝕜:=ℝ) u
  have eq : (fun t : ℝ => (u : Mat n)+t • A) 0 = u := by simp
  rw [← eq] at q
  have h := q.comp_hasDerivAt 0 (line (u : Mat n) A)
  simp only [Matrix.nonsing_inv_eq_ringInverse,Ring.inverse_unit]
  exact h

theorem eq46 {Z : Mat n} (hz : IsUnit Z) (A : Mat n) :
    S (prim a b) Z A = a • A + b • (Z⁻¹*A*Z⁻¹) := by
  have h := ((line Z A).const_smul a).sub ((inverse_deriv hz A).const_smul b)
  rw [smul_neg,sub_neg_eq_add] at h
  exact h.deriv

lemma linear {Z : Mat n} (hz : IsUnit Z) (X Y : Mat n) :
    S (prim a b) Z (X + Complex.I • Y) =
      S (prim a b) Z X + Complex.I • S (prim a b) Z Y := by
  simp only [eq46 a b hz,mul_add,add_mul,smul_add,Matrix.mul_smul,Matrix.smul_mul,
    smul_comm _ Complex.I]
  abel

end Pole

namespace Data
variable {D : Data n} {a b : ℝ}

structure PoleModel (D : Data n) (a b : ℝ) : Prop where
  unitZ : IsUnit D.Z
  base : 0 ≤ a
  residue : 0 < b
  eqs : D.Equations (Pole.value a b D.Z) (S (Pole.prim a b) D.Z)

namespace PoleModel
variable (E : D.PoleModel a b)
include E

lemma J2 (i) : D.v i ≠ 0 := by
  have hu := E.unitZ.map D.basis
  rw [D.diagonalize,diag,Matrix.isUnit_diagonal] at hu
  have hi := hu.map (Pi.evalRingHom _ i)
  simpa using hi

lemma inverse_diag : D.basis D.Z⁻¹ = diag (fun i => (D.v i)⁻¹) := by
  have h : D.basis D.Z * D.basis D.Z⁻¹ = 1 := by
    rw [← map_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp E.unitZ),map_one]
  rw [D.diagonalize,diag] at h
  ext i j
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (E.J2 i))
  have e := congrArg (fun A : Mat n => A i j) h
  simp only [Matrix.diagonal_mul] at e
  rw [e]
  by_cases he : i = j
  · subst j
    simp [diag,E.J2]
  simp [diag,he]

theorem spectral : D.Spectral (Pole.f a b) (Pole.mean a b) := by
  refine E.eqs.spectral ?_ (Pole.linear a b E.unitZ D.X D.Y) ?_
  · rw [Pole.value,map_add,map_real,map_real,map_one,map_pow,E.inverse_diag]
    ext i j
    by_cases he : i = j
    · subst j
      simp [diag,Matrix.diagonal_pow,Complex.real_smul,Pole.f,div_eq_mul_inv,inv_pow]
    simp [diag,Matrix.diagonal_pow,he]
  intro i j
  rw [Pole.eq46 _ _ E.unitZ,map_add,map_real,map_real,map_mul,map_mul,E.inverse_diag]
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,diag,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Pole.mean,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_inv,w]
  ring

end PoleModel
end Data
end Axial
