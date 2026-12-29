module
public import Paper.PoleBounds

/-! The existence obstruction and the dimension-independent lower bound.
No division by a is used to infer its positivity. -/
@[expose] public section
noncomputable section
namespace Axial.Data.PoleModel
open Pole Filter
open scoped Topology
variable {n : ℕ} {D : Data n} {a b : ℝ}

theorem bounds (E : D.PoleModel a b) :
    0 < a ∧ b/a ≤ D.R^2/(7+4*Real.sqrt 3) ∧
    (3*Real.sqrt 3/2)*(1/a)*Real.sqrt (b/a) ≤ D.h := by
  obtain ⟨x,u,hx,hu,step,p,q⟩ := E.crossing
  obtain ⟨ha,lt,e,_⟩ := J14 hx hu D.planck E.residue step
  exact ⟨ha,radius_estimate (mul_pos hx hu) lt e (J15 x u) (sum_norms hx hu step p q),
    h_estimate D.planck ha (div_pos E.residue ha) lt e (J15 x u)⟩

theorem no_zero_base : ¬ D.PoleModel 0 b := fun E => (lt_irrefl _ E.bounds.1)

theorem eq47 (E : D.PoleModel a b) :
    0 < a ∧ b/a ≤ D.R^2/(7+4*Real.sqrt 3) := ⟨E.bounds.1,E.bounds.2.1⟩

theorem eq48 (E : D.PoleModel a b) :
    0 < (3*Real.sqrt 3/2)*(1/a)*Real.sqrt (b/a) ∧
    (3*Real.sqrt 3/2)*(1/a)*Real.sqrt (b/a) ≤ D.h := by
  have := E.bounds.1
  have := E.residue
  exact ⟨by positivity,E.bounds.2.2⟩

/-- Arbitrarily late realizations suffice, so this also applies to an even
subsequence, with arbitrary dimensions and radii and fixed a and b. -/
theorem no_classical_limit {H : ℕ → ℝ}
    (realized : ∃ᶠ k in atTop, ∃ m, ∃ A : Data m, A.PoleModel a b ∧ A.h = H k) :
    ¬ Tendsto H atTop (𝓝 0) := by
  intro tend
  obtain ⟨_,_,_,E,_⟩ := realized.exists
  obtain ⟨k,⟨m,A,P,he⟩,hlt⟩ :=
    (realized.and_eventually (tend.eventually_lt_const E.eq48.1)).exists
  exact hlt.not_ge (he ▸ P.eq48.2)

end Axial.Data.PoleModel
