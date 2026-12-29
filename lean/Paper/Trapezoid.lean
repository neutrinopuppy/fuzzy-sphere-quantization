module
public import Paper.PolySpec

/-! The exact trapezoid remainder (F1) for twice differentiable functions
with continuous second derivative. No division is needed at equal endpoints. -/
@[expose] public section
noncomputable section
namespace Axial
open intervalIntegral
variable {g g₁ g₂ : ℝ → ℝ} (d₁ : ∀ x, HasDerivAt g (g₁ x) x)
  (d₂ : ∀ x, HasDerivAt g₁ (g₂ x) x) (c₂ : Continuous g₂)
include d₁ d₂ c₂

theorem F1_scaled (a b : ℝ) :
    (∫ z in a..b, (b-z)*(z-a)*g₂ z) =
    (b-a)*(g a+g b) - 2*(∫ z in a..b, g z) := by
  let w := fun z => (b-z)*(z-a)*g₂ z
  let G := fun z => (b-z)*(z-a)*g₁ z - (a+b-2*z)*g z
  have der (z : ℝ) : HasDerivAt G (w z+2*g z) z := by
    have i := hasDerivAt_id' z
    have h := (((i.const_sub b).mul (i.sub_const a)).mul (d₂ z)).sub
      (((i.const_mul 2).const_sub (a+b)).mul (d₁ z))
    convert h using 1
    dsimp [w]
    ring
  have c : Continuous g := continuous_iff_continuousAt.mpr (fun x => (d₁ x).continuousAt)
  have cw : Continuous w :=
    ((continuous_const.sub continuous_id).mul (continuous_id.sub continuous_const)).mul c₂
  have ci : Continuous (fun z => 2*g z) := continuous_const.mul c
  have hw := cw.intervalIntegrable a b (μ:=MeasureTheory.volume)
  have hi := ci.intervalIntegrable a b (μ:=MeasureTheory.volume)
  have e := integral_eq_sub_of_hasDerivAt (fun x _ => der x) (hw.add hi)
  rw [integral_add hw hi,integral_const_mul] at e
  unfold G w at e
  linear_combination e

theorem F1 {a b : ℝ} (h : a < b) :
    (g a+g b) - 2/(b-a)*(∫ z in a..b, g z) =
    1/(b-a)*(∫ z in a..b, (b-z)*(z-a)*g₂ z) := by
  rw [F1_scaled d₁ d₂ c₂]
  have := sub_ne_zero.mpr h.ne'
  field_simp

end Axial
