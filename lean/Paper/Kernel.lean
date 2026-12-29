module
public import Paper.Trapezoid

/-! Positivity on the closed interval, (29)–(36) and the corrected
trapezoid identity from Appendix F. -/
@[expose] public section
noncomputable section
namespace Axial.Poly
open Polynomial Set
variable (p : ℝ[X])

def Positive (R : ℝ) := ∀ x ∈ Icc (-R) R, 0 < f p x
def H : ℝ[X] := X * derivative (derivative p) + C 3 * derivative p
def weight (a b x : ℝ) := (b-x)*(x-a)*(H p).eval x

lemma mean_attained {a b : ℝ} (h : a < b) :
    ∃ t ∈ Ioo a b, mean p b a = f p t := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (primitive p) (f p) h
    (fun x _ => (primitive_deriv p x).continuousAt.continuousWithinAt)
    (fun x _ => primitive_deriv p x)
  exact ⟨t,ht,he.symm ▸ (eq_div_iff (sub_ne_zero.mpr h.ne')).mpr (mean_diff p b a)⟩

lemma mean_pos {R : ℝ} (hp : Positive p R) {a b : ℝ}
    (ha : a ∈ Icc (-R) R) (hb : b ∈ Icc (-R) R) : 0 < mean p b a := by
  have aux (x y : ℝ) (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) (lt : x < y) :
      0 < mean p y x := by
    obtain ⟨z,⟨l,u⟩,e⟩ := mean_attained p lt
    rw [e]
    exact hp z ⟨hx.1.trans l.le,u.le.trans hy.2⟩
  rcases lt_trichotomy a b with h|h|h
  · exact aux _ _ ha hb h
  · subst b
    rw [mean_self]
    exact hp a ha
  have e : mean p b a = mean p a b := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h.ne)
    rw [mean_diff,← neg_sub a b,mul_neg,mean_diff,neg_sub]
  rw [e]
  exact aux _ _ hb ha h

lemma cont : Continuous (fun x => p.eval x) :=
  continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt

lemma weight_cont (a b : ℝ) : Continuous (weight p a b) :=
  ((continuous_const.sub continuous_id).mul (continuous_id.sub continuous_const)).mul
    (cont (H p))

def zLambda (z : ℝ) := z * primitive p z
def slope (z : ℝ) := primitive p z + z*f p z
def curvature (z : ℝ) := 2*f p z + z*(derivative p).eval z

lemma zLambda_deriv (z : ℝ) : HasDerivAt (zLambda p) (slope p z) z := by
  simpa only [one_mul] using! (hasDerivAt_id' z).mul (primitive_deriv p z)

lemma slope_deriv (z : ℝ) : HasDerivAt (slope p) (curvature p z) z := by
  have h := (primitive_deriv p z).add ((hasDerivAt_id' z).mul (p.hasDerivAt z))
  simpa only [one_mul,curvature,two_mul,add_assoc] using! h

lemma curvature_deriv (z : ℝ) : HasDerivAt (curvature p) ((H p).eval z) z := by
  have h := ((p.hasDerivAt z).const_mul 2).add
    ((hasDerivAt_id' z).mul ((derivative p).hasDerivAt z))
  convert h using 1
  · rfl
  simp [H]
  ring

theorem eq35 : deriv (deriv (deriv (zLambda p))) = fun z => (H p).eval z := by
  rw [show deriv (zLambda p) = slope p from funext fun z => (zLambda_deriv p z).deriv,
    show deriv (slope p) = curvature p from funext fun z => (slope_deriv p z).deriv]
  exact funext fun z => (curvature_deriv p z).deriv

/-- (F1) evaluated on (z Λ(z))'. The difference of primitives
has the minus sign dictated by (34). -/
theorem trapezoid (a b : ℝ) :
    (∫ z in a..b, weight p a b z) =
    (b-a)*(b*f p b+a*f p a) - (b+a)*(primitive p b-primitive p a) := by
  have c : Continuous (slope p) :=
    continuous_iff_continuousAt.mpr (fun z => (slope_deriv p z).continuousAt)
  unfold weight
  rw [F1_scaled (slope_deriv p) (curvature_deriv p) (cont (H p)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => zLambda_deriv p z)
      (c.intervalIntegrable _ _)]
  unfold slope zLambda
  ring

lemma mean_integral (a b : ℝ) :
    (∫ z in a..b, f p z) = mean p b a * (b-a) := by
  rw [mean_diff]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_deriv p x)
    ((cont p).intervalIntegrable _ _)

end Axial.Poly

namespace Axial.Data.PolynomialModel
open Poly
variable {n : ℕ} {D : Data n} {p : Polynomial ℝ} (E : D.PolynomialModel p)
include E

lemma increasing (hp : Positive p D.R) {j i} (e : D.Edge j i) : D.v j < D.v i := by
  apply sub_pos.mp
  rw [E.spectral.step e]
  exact mul_pos (mul_pos (by norm_num) D.planck)
    (mean_pos p hp (E.spectral.bounds j) (E.spectral.bounds i))

theorem eq31 (hp : Positive p D.R) {i j} (h : D.v i ≤ D.v j) : D.w i j = 0 :=
  by_contra fun e => h.not_gt (E.increasing hp e)

lemma edge_square {j i} (e : D.Edge j i) :
    (D.v i-D.v j)^2 = 2*D.h*(primitive p (D.v i) - primitive p (D.v j)) := by
  rw [← mean_diff,← mul_assoc,← E.spectral.step e,sq]

theorem eq36 {j i} (e : D.Edge j i) :
    (∫ z in D.v j..D.v i, weight p (D.v j) (D.v i) z) = 0 := by
  rw [trapezoid,← mean_diff]
  linear_combination (D.v i-D.v j)*E.spectral.functional e

end Axial.Data.PolynomialModel
