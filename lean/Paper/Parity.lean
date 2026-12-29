module
public import Paper.Theta

/-! Appendix J. Remove pairs by index, so repeated eigenvalues remain
distinct occurrences. The induction preserves the full multiset equality. -/
@[expose] public section
noncomputable section
namespace Axial.Data.PoleModel
open Finset Pole
variable {n : ℕ} {D : Data n} {a b : ℝ} (E : D.PoleModel a b)
include E

theorem peel (s : Finset (Fin n))
    (h : s.val.map (fun i => (theta D.R D.h a b (D.v i):ℂ)) =
      s.val.map (fun i => (theta D.R D.h a b (-D.v i):ℂ))) :
    Even s.card ∧ s.val.map D.v = s.val.map (fun i => -D.v i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | ne
    · simp [e]
    obtain ⟨i,hi,hm⟩ := exists_min_image s (fun k => primitive a b (D.v k)) ne
    have mem : (theta D.R D.h a b (D.v i):ℂ) ∈
        s.val.map (fun k => (theta D.R D.h a b (-D.v k):ℂ)) := by
      rw [← h]
      exact Multiset.mem_map.mpr ⟨i,hi,rfl⟩
    obtain ⟨j,hj,eq⟩ := Multiset.mem_map.mp mem
    have neg := min_pair D.planck E.base E.residue (E.J2 i) (E.J2 j)
      (Complex.ofReal_injective eq.symm) (hm j hj)
    have hji : j ≠ i := by
      rintro rfl
      exact E.J2 _ (by linarith)
    have hje : j ∈ s.erase i := mem_erase.mpr ⟨hji,hj⟩
    let t := (s.erase i).erase j
    have decomp : s.val = i ::ₘ j ::ₘ t.val := by
      rw [show t.val = (s.erase i).val.erase j from erase_val _ _,
        Multiset.cons_erase hje,erase_val,Multiset.cons_erase hi]
    rw [decomp] at h
    simp only [Multiset.map_cons,neg,neg_neg] at h
    rw [Multiset.cons_swap,Multiset.cons_inj_right,Multiset.cons_inj_right] at h
    obtain ⟨⟨l,hl⟩,symm⟩ := ih t (lt_trans (erase_ssubset hje) (erase_ssubset hi)) h
    constructor
    · have hc := congrArg Multiset.card decomp
      simp only [Multiset.card_cons,card_val] at hc
      exact ⟨l+1, by omega⟩
    rw [decomp]
    simp only [Multiset.map_cons,neg,neg_neg,symm]
    exact Multiset.cons_swap _ _ _

theorem paired :
    univ.val.map D.v = univ.val.map (fun i => -D.v i) := (E.peel univ E.gram_match).2

theorem even : Even n := by
  simpa using (E.peel univ E.gram_match).1

lemma opposite (i) : ∃ j, D.v j = -D.v i := by
  have h : -D.v i ∈ univ.val.map D.v := by
    rw [E.paired]
    exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  obtain ⟨j,_,e⟩ := Multiset.mem_map.mp h
  exact ⟨j,e⟩

end Axial.Data.PoleModel
