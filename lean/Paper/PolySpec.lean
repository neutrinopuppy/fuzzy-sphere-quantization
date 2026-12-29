module
public import Paper.Weyl

/-! Evaluation of the Weyl derivative in the axial eigenbasis.
All sums here include the equal-eigenvalue case. -/
@[expose] public section
noncomputable section
namespace Axial
open scoped Matrix
open Finset
variable {n : ℕ}

namespace Poly
variable (p : Polynomial ℝ) (D : Data n)

lemma diagonal_value : D.basis (value p D.Z) = diag (f p ∘ D.v) := by
  simp only [value,map_sum,map_real,map_pow,D.diagonalize,diag,Matrix.diagonal_pow]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply,f,Polynomial.eval_eq_sum_range,Complex.real_smul]
  simp [Matrix.sum_apply,h]

lemma linear (Z A B : Mat n) :
    S (prim p) Z (A+Complex.I • B) =
      S (prim p) Z A + Complex.I • S (prim p) Z B := by
  simp only [eq13,symm,insertions,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    sum_add_distrib,← Finset.smul_sum,smul_add,smul_comm _ Complex.I]

lemma matrix_mean (A : Mat n) (i j : Fin n) :
    D.basis (S (prim p) D.Z A) i j =
      (mean p (D.v i) (D.v j):ℂ) * D.basis A i j := by
  simp only [eq13,symm,insertions,map_sum,map_real,map_mul,map_pow,D.diagonalize,
    diag,Matrix.diagonal_pow,Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Pi.pow_apply,Complex.real_smul,mean,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_pow,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc,sum_mul]
  congr 1
  apply sum_congr rfl
  intro r _
  ring

end Poly

namespace Data
variable {D : Data n} {p : Polynomial ℝ}

def PolynomialModel (D : Data n) (p : Polynomial ℝ) :=
  D.Equations (Poly.value p D.Z) (S (Poly.prim p) D.Z)

lemma PolynomialModel.spectral (E : D.PolynomialModel p) :
    D.Spectral (Poly.f p) (Poly.mean p) :=
  Equations.spectral E (Poly.diagonal_value p D) (Poly.linear p D.Z D.X D.Y)
    (Poly.matrix_mean p D D.W)

end Data
end Axial
