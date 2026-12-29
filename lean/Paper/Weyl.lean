module
public import Paper.Analysis

/-! The sphere specialization of the Weyl prescription (5)–(15).
For one distinguished letter A the possible positions are exactly
the k+1 slots among k copies of Z. -/
@[expose] public section
noncomputable section
namespace Axial
open scoped Matrix Matrix.Norms.Frobenius
open Finset
variable {n : ℕ}

/-- Equation (12), with real perturbation parameter. -/
def S (F : Mat n → Mat n) (Z A : Mat n) := deriv (fun t : ℝ => F (Z + t • A)) 0

lemma line (Z A : Mat n) : HasDerivAt (fun t : ℝ => Z + t • A) A 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add Z)

namespace Poly
variable (p : Polynomial ℝ)
def f (x : ℝ) := p.eval x
def c (k : ℕ) := p.coeff k / ((k:ℝ)+1)
def primitive (x : ℝ) := ∑ k ∈ range (p.natDegree+1), c p k * x^(k+1)
def mean (x y : ℝ) := ∑ k ∈ range (p.natDegree+1),
  c p k * ∑ i ∈ range (k+1), x^i*y^(k-i)
def value (Z : Mat n) := ∑ k ∈ range (p.natDegree+1), p.coeff k • Z^k
def prim (Z : Mat n) := ∑ k ∈ range (p.natDegree+1), c p k • Z^(k+1)
def insertions (Z A : Mat n) (k : ℕ) := ∑ i ∈ range (k+1), Z^i * A * Z^(k-i)
def symm (Z A : Mat n) := ∑ k ∈ range (p.natDegree+1), c p k • insertions Z A k

lemma primitive_deriv (x : ℝ) : HasDerivAt (primitive p) (f p x) x := by
  unfold f
  rw [Polynomial.eval_eq_sum_range]
  unfold primitive
  apply HasDerivAt.fun_sum
  intro k _
  have e := (hasDerivAt_pow (k+1) x).const_mul (c p k)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,← mul_assoc,c,div_mul_cancel₀ _ (by positivity)] at e
  exact e

lemma mean_self (x : ℝ) : mean p x x = f p x := by
  unfold f mean
  rw [Polynomial.eval_eq_sum_range]
  apply sum_congr rfl
  intro k _
  have e := geom_sum₂_self x (k+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at e
  rw [e,← mul_assoc,c,div_mul_cancel₀ _ (by positivity)]

lemma mean_diff (x y : ℝ) : mean p x y * (x-y) = primitive p x - primitive p y := by
  unfold mean primitive
  rw [sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc,← mul_sub,← geom_sum₂_mul,Nat.add_sub_cancel]

lemma insertion_deriv (Z A : Mat n) (k : ℕ) :
    HasDerivAt (fun t : ℝ => (Z + t • A)^(k+1)) (insertions Z A k) 0 := by
  have h := (line Z A).fun_pow' (k+1)
  rw [zero_smul,add_zero,Nat.pred_succ] at h
  unfold insertions
  rw [← sum_range_reflect]
  suffices e : (∑ i ∈ range (k+1), Z^((k+1)-1-i)*A*Z^(k-((k+1)-1-i))) =
      ∑ i ∈ range (k+1), Z^(k-i)*A*Z^i by rw [e]; exact h
  apply sum_congr rfl
  intro i hi
  have hu := mem_range.mp hi
  dsimp
  rw [Nat.sub_sub_self (by omega : i ≤ k)]

theorem eq13 (Z A : Mat n) : S (prim p) Z A = symm p Z A := by
  unfold S prim symm
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro k _
  exact (insertion_deriv Z A k).const_smul (c p k)

/-- Average over the positions of A, extended linearly in the coefficients. -/
def weyl (Z A : Mat n) := ∑ k ∈ range (p.natDegree+1),
  p.coeff k • ((((k:ℝ)+1)⁻¹) • insertions Z A k)

theorem eq14 (Z A : Mat n) : weyl p Z A = S (prim p) Z A := by
  simp only [eq13,weyl,symm,c,div_eq_mul_inv,smul_smul]

theorem axial (Z : Mat n) : weyl p Z Z = value p Z * Z := by
  rw [eq14,eq13,symm,value,sum_mul]
  apply sum_congr rfl
  intro k _
  have e : insertions Z Z k = ((k:ℝ)+1) • Z^(k+1) := by
    unfold insertions
    have a (i) (hi : i ∈ range (k+1)) : Z^i * Z * Z^(k-i) = Z^(k+1) := by
      have hi' := mem_range.mp hi
      rw [← pow_succ,← pow_add,show i+1+(k-i)=k+1 by omega]
    rw [sum_congr rfl a,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_add,Nat.cast_one]
  rw [e,smul_smul,c,div_mul_cancel₀ _ (by positivity),pow_succ,Matrix.smul_mul]

end Poly

namespace Data
variable (D : Data n) (p : Polynomial ℝ)

/-- Eqs. (5) and (6) on the sphere. The gradient of (7) is twice
the coordinate vector. Weyl ordering averages one marked factor. -/
structure WeylRules : Prop where
  surface : D.X^2 + D.Y^2 + D.Z^2 - D.R^2 • (1 : Mat n) = 0
  xy : comm D.X D.Y = (Complex.I * D.h) • ((2:ℝ) • Poly.weyl p D.Z D.Z)
  yz : comm D.Y D.Z = (Complex.I * D.h) • ((2:ℝ) • Poly.weyl p D.Z D.X)
  zx : comm D.Z D.X = (Complex.I * D.h) • ((2:ℝ) • Poly.weyl p D.Z D.Y)

theorem specialize_sphere (h : D.WeylRules p) :
    D.Equations (Poly.value p D.Z) (S (Poly.prim p) D.Z) := by
  have act (A : Mat n) : (Complex.I * (D.h:ℂ)) • ((2:ℝ) • A) =
      (Complex.I * (2*D.h:ℂ)) • A := by
    rw [real_act,Complex.ofReal_ofNat,smul_smul]
    congr 1
    ring
  refine ⟨sub_eq_zero.mp h.surface,?_,?_,?_⟩
  · rw [h.xy,Poly.axial,act]
  · rw [h.yz,Poly.eq14,act]
  · rw [h.zx,Poly.eq14,act]

end Data
end Axial
