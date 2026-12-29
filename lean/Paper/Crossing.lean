module
public import Paper.Parity

/-! Appendix J. A transition into the smallest positive eigenvalue
must cross the pole. Each norm inequality is kept separately. -/
@[expose] public section
noncomputable section
namespace Axial.Data.PoleModel
open Pole Finset
variable {n : ℕ} {D : Data n} {a b : ℝ} (E : D.PoleModel a b)
include E

lemma smallest : ∃ i, 0 < D.v i ∧ ∀ j, 0 < D.v j → D.v i ≤ D.v j := by
  let A := univ.filter fun i => 0 < D.v i
  have ne : A.Nonempty := by
    let i : Fin n := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) D.dim⟩
    rcases (E.J2 i).lt_or_gt with hi|hi
    · obtain ⟨j,hj⟩ := E.opposite i
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,by linarith⟩⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image A D.v ne
  exact ⟨i,(mem_filter.mp hi).2,fun j hj => hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

theorem J12 {i} (hi : 0 < D.v i) : 0 < ∑ j, ‖D.w i j‖^2 := by
  rw [E.spectral.incoming,car]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr
    (pow_le_pow_left₀ hi.le (E.spectral.bounds i).2 _))
    (mul_pos (mul_pos (mul_pos (by norm_num) D.planck) (positive E.base E.residue hi.ne')) hi)

theorem J13 : ∃ i j, 0 < D.v i ∧ D.v j < 0 ∧ D.Edge j i ∧
    D.v i - D.v j = 2*D.h*(a+b/(D.v i*D.v j)) := by
  obtain ⟨i,hi,hmin⟩ := E.smallest
  have exists_edge : ∃ j, D.Edge j i := by
    by_contra! h
    have ht := E.J12 hi
    rw [E.spectral.incoming,E.spectral.source h] at ht
    exact lt_irrefl _ ht
  obtain ⟨j,e⟩ := exists_edge
  have step := E.spectral.step e
  refine ⟨i,j,hi,?_,e,step⟩
  rcases (E.J2 j).lt_or_gt with hj|hj
  · exact hj
  have h : 0 < mean a b (D.v i) (D.v j) :=
    add_pos_of_nonneg_of_pos E.base (div_pos E.residue (mul_pos hi hj))
  exact ((hmin j hj).not_gt (sub_pos.mp (step.symm ▸ mul_pos (mul_pos (by norm_num) D.planck) h))).elim

theorem crossing : ∃ x u : ℝ, 0 < x ∧ 0 < u ∧
    x+u = 2*D.h*(a-b/(x*u)) ∧
    x^2+2*D.h*(a*x+b/x) ≤ D.R^2 ∧ u^2+2*D.h*(a*u+b/u) ≤ D.R^2 := by
  obtain ⟨i,j,hi,hj,_,step⟩ := E.J13
  refine ⟨D.v i,-D.v j,hi,neg_pos.mpr hj,?_,?_,?_⟩
  · simpa only [mul_neg,div_neg,sub_neg_eq_add,sub_eq_add_neg,neg_neg] using step
  · have h := (E.spectral.nonneg i).2
    rw [theta_out _ _ _ _ hi.ne',theta,neg_sq,mul_neg,div_neg] at h
    linarith
  have h := (E.spectral.nonneg j).1
  rw [theta_car _ _ _ _ hj.ne,theta] at h
  rw [neg_sq,mul_neg,div_neg]
  linarith

end Axial.Data.PoleModel
