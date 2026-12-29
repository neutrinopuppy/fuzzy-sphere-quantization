module
public import Paper.Signs

/-! A finite directed path from a lowest eigenvalue to a terminal
eigenvalue. Strict progress uses only the multiplier and the edge. -/
@[expose] public section
noncomputable section
namespace Axial
open Finset
open Set (nonempty_Icc)
variable {n : ℕ}

namespace Poly
variable (p : Polynomial ℝ) (R : ℝ)
def index (x : ℝ) := ((changes p R).filter (· < x)).card

lemma index_le (x : ℝ) : index p R x ≤ nH p R := card_filter_le _ _

lemma max_exists (hr : 0 < R) : ∃ L : ℝ, IsGreatest (f p '' Set.Icc (-R) R) L := by
  have h : (-R) ≤ R := by linarith
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h)
    (f:=f p) (cont p).continuousOn
  refine ⟨f p x,⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact he hy

def maximum := sSup (f p '' Set.Icc (-R) R)

lemma max_spec (hr : 0 < R) : IsGreatest (f p '' Set.Icc (-R) R) (maximum p R) := by
  obtain ⟨l,hl⟩ := max_exists p R hr
  unfold maximum
  rwa [hl.csSup_eq]

lemma max_pos (hr : 0 < R) (hp : Positive p R) : 0 < maximum p R := by
  obtain ⟨x,hx,e⟩ := (max_spec p R hr).1
  rw [← e]
  exact hp x hx

end Poly

namespace Data
open Poly
variable (D : Data n)

def Source (i : Fin n) := ∀ j, ¬D.Edge j i
def Sink (i : Fin n) := ∀ j, ¬D.Edge i j

inductive Path (D : Data n) (s : Fin n) : Fin n → ℕ → Prop where
  | start : Path D s s 0
  | step {i j k} : Path D s i k → D.Edge i j → Path D s j (k+1)

def Reaches (s i : Fin n) := ∃ k, D.Path s i k

lemma lowest : ∃ s, ∀ i, D.v s ≤ D.v i := by
  have ne : (univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0,lt_of_lt_of_le (by decide : 0 < 2) D.dim⟩,mem_univ _⟩
  obtain ⟨i,_,h⟩ := exists_min_image _ D.v ne
  exact ⟨i,fun j => h j (mem_univ _)⟩

namespace PolynomialModel
variable {D} {p : Polynomial ℝ} (E : D.PolynomialModel p)
  (hp : Positive p D.R) (hd : 0 < p.natDegree)
include E hp

lemma lowest_source {s} (hs : ∀ i, D.v s ≤ D.v i) : D.Source s :=
  fun j e => (hs j).not_gt (E.increasing hp e)

lemma terminal_path : ∃ s t k, D.Source s ∧ D.Sink t ∧ D.Path s t k := by
  classical
  obtain ⟨s,hs⟩ := D.lowest
  let A := univ.filter (D.Reaches s)
  have ne : A.Nonempty := ⟨s,mem_filter.mpr ⟨mem_univ _,0,.start⟩⟩
  obtain ⟨t,ht,hm⟩ := exists_max_image _ D.v ne
  obtain ⟨k,hk⟩ := (mem_filter.mp ht).2
  refine ⟨s,t,k,E.lowest_source hp hs,?_,hk⟩
  intro j e
  exact (hm j (mem_filter.mpr ⟨mem_univ _,k+1,.step hk e⟩)).not_gt (E.increasing hp e)

lemma step_le {i j} (e : D.Edge i j) :
    D.v j - D.v i ≤ 2*D.h*maximum p D.R := by
  obtain ⟨x,hx,he⟩ := mean_attained p (E.increasing hp e)
  rw [E.spectral.step e,he]
  exact mul_le_mul_of_nonneg_left ((max_spec p D.R D.rad).2 ⟨x,
    ⟨(E.spectral.bounds i).1.trans hx.1.le,hx.2.le.trans (E.spectral.bounds j).2⟩,rfl⟩)
    (mul_pos (by norm_num) D.planck).le

theorem G8 {s t k} (p0 : D.Path s t k) :
    D.v t - D.v s ≤ 2*k*D.h*maximum p D.R := by
  induction p0 with
  | start => simp
  | step _ e ih =>
    push_cast
    linarith only [ih,E.step_le hp e]

include hd

lemma progress {i j} (e : D.Edge i j) :
    index p D.R (D.v i) < index p D.R (D.v j) := by
  obtain ⟨x,hx,hl,hu⟩ := E.edge_change hp hd e
  apply card_lt_card
  apply (ssubset_iff_of_subset (by
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,lt_trans (mem_filter.mp hy).2 (E.increasing hp e)⟩)).mpr
  exact ⟨x,mem_filter.mpr ⟨hx,hu⟩,fun h => hl.not_gt (mem_filter.mp h).2⟩

lemma path_count {s t k} (h : D.Path s t k) :
    index p D.R (D.v s)+k ≤ index p D.R (D.v t) := by
  induction h with
  | start => simp
  | step _ e ih => exact Nat.succ_le_of_lt (ih.trans_lt (E.progress hp hd e))

theorem G5 {s t k} (h : D.Path s t k) : k ≤ nH p D.R :=
  (Nat.le_add_left _ _).trans ((E.path_count hp hd h).trans (index_le _ _ _))

end PolynomialModel
end Data
end Axial
