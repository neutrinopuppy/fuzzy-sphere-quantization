module
public import Paper.Crossing

/-! Scalar estimates in Appendix J, with the two minimizations replaced
by exact factorizations on ρ > η. -/
@[expose] public section
noncomputable section
namespace Axial
namespace Pole
variable {x u h a b R ρ η : ℝ}

lemma J14 (hx : 0 < x) (hu : 0 < u) (hh : 0 < h) (hb : 0 < b)
    (step : x+u = 2*h*(a-b/(x*u))) :
    0 < a ∧ b/a < x*u ∧ 2*h*a*(x*u-b/a) = x*u*(x+u) ∧
    x*u/(x*u-b/a)*(x+u) = 2*h*a := by
  have h1 : 0 < 2*h*(a-b/(x*u)) := step ▸ add_pos hx hu
  have h2 := sub_pos.mp (pos_of_mul_pos_right h1 (by positivity))
  have ha := (div_pos hb (mul_pos hx hu)).trans h2
  have lt := (div_lt_iff₀ ha).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (mul_pos hx hu)).mp h2)
  have e : 2*h*a*(x*u-b/a) = x*u*(x+u) := by
    rw [step]
    field_simp
  refine ⟨ha,lt,e,?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff (sub_ne_zero.mpr lt.ne')]
  exact e.symm

lemma J15 (x u : ℝ) : 4*(x*u) ≤ (x+u)^2 := by nlinarith [sq_nonneg (x-u)]

lemma sum_norms (hx : 0 < x) (hu : 0 < u) (step : x+u = 2*h*(a-b/(x*u)))
    (p : x^2+2*h*(a*x+b/x) ≤ R^2) (q : u^2+2*h*(a*u+b/u) ≤ R^2) :
    2*h*a*(x+u) ≤ R^2 + x*u := by
  have id : (a*x+b/x)+(a*u+b/u) = (x+u)*(a+b/(x*u)) := by
    field_simp
    ring
  linear_combination p/2 + q/2 - h*id - (x+u)/2*step

lemma radius_estimate (hρ : 0 < ρ) (lt : η < ρ)
    (e : 2*h*a*(ρ-η) = ρ*(x+u)) (am : 4*ρ ≤ (x+u)^2)
    (hs : 2*h*a*(x+u) ≤ R^2 + ρ) :
    η ≤ R^2/(7+4*Real.sqrt 3) := by
  have hc : 4*ρ^2 ≤ (R^2+ρ)*(ρ-η) := by
    have c1 := mul_le_mul_of_nonneg_left am hρ.le
    have c2 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr lt.le)
    linear_combination c1 + c2 - (x+u)*e
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (sub_pos.mpr lt)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have sq := sq_nonneg (Real.sqrt 3 * (ρ-η) - 2*η)
  linear_combination hc + sq + (ρ-η)^2*h3

lemma h_estimate (hh : 0 < h) (ha : 0 < a) (hη : 0 < η) (lt : η < ρ)
    (e : 2*h*a*(ρ-η) = ρ*(x+u)) (am : 4*ρ ≤ (x+u)^2) :
    (3*Real.sqrt 3/2)*(1/a)*Real.sqrt η ≤ h := by
  have h1 : 27*η*(ρ-η)^2 ≤ 4*ρ^3 := by
    have h2 := mul_nonneg (sq_nonneg (ρ-3*η)) (by linarith : 0 ≤ 4*ρ-3*η)
    linarith only [show 4*ρ^3-27*η*(ρ-η)^2 = (ρ-3*η)^2*(4*ρ-3*η) by ring,h2]
  have h2 : 4*ρ^3 ≤ (2*h*a*(ρ-η))^2 := by
    rw [e,mul_pow]
    convert mul_le_mul_of_nonneg_left am (sq_nonneg ρ) using 1
    ring
  have h3 : 3*Real.sqrt 3*Real.sqrt η*(ρ-η) ≤ 2*h*a*(ρ-η) := by
    apply (sq_le_sq₀ (by have := sub_pos.mpr lt; positivity)
      (by have := sub_pos.mpr lt; positivity)).mp
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hη.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h1.trans h2]
  have h4 := le_of_mul_le_mul_right h3 (sub_pos.mpr lt)
  field_simp
  linarith

end Pole
end Axial
