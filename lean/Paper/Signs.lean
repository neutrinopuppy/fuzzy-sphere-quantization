module
public import Paper.Kernel

/-! A sign change means both strict signs occur in every neighborhood.
The count is of distinct interior sign changes, without multiplicities. -/
@[expose] public section
noncomputable section
namespace Axial.Poly
open Polynomial Set
variable (p : ℝ[X])

lemma H_coeff (k : ℕ) :
    (H p).coeff k = p.coeff (k+1) * ((k:ℝ)+1) * ((k:ℝ)+3) := by
  cases k with
  | zero =>
    rw [H,coeff_add,coeff_X_mul_zero,coeff_C_mul,coeff_derivative]
    norm_num
    ring
  | succ k =>
    rw [H,coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative,coeff_derivative]
    push_cast
    ring

lemma H_degree : (H p).natDegree ≤ p.natDegree - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k h
  rw [H_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k+1),zero_mul,zero_mul]

lemma H_ne (hd : 0 < p.natDegree) : H p ≠ 0 := by
  have hp : p ≠ 0 := by intro h; simp [h] at hd
  have h := H_coeff p (p.natDegree-1)
  rw [Nat.sub_add_cancel hd,coeff_natDegree] at h
  intro e
  rw [e,coeff_zero] at h
  exact (mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (by positivity))
    (by positivity)) h.symm

def Change (q : ℝ[X]) (x : ℝ) :=
  x ∈ closure {t | q.eval t < 0} ∩ closure {t | 0 < q.eval t}

open Classical in
def changes (p : ℝ[X]) (R : ℝ) : Finset ℝ :=
  (H p).roots.toFinset.filter (fun x => x ∈ Ioo (-R) R ∧ Change (H p) x)

def nH (p : ℝ[X]) (R : ℝ) := (changes p R).card

theorem eq39 (R : ℝ) : nH p R ≤ p.natDegree - 1 := by
  classical
  unfold nH changes
  exact (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (H_degree p)))

lemma change_zero {x} (h : Change p x) : p.eval x = 0 := by
  have hn : closure {t | p.eval t < 0} ⊆ {t | p.eval t ≤ 0} :=
    closure_minimal (by intro t h; exact (show p.eval t < 0 from h).le) (isClosed_le (cont p) continuous_const)
  have hp : closure {t | 0 < p.eval t} ⊆ {t | 0 ≤ p.eval t} :=
    closure_minimal (by intro t h; exact (show 0 < p.eval t from h).le) (isClosed_le continuous_const (cont p))
  exact le_antisymm (hn h.1) (hp h.2)

lemma sign_dense (hp : p ≠ 0) (x : ℝ) :
    x ∈ closure {t | p.eval t < 0} ∪ closure {t | 0 < p.eval t} := by
  rw [← closure_union,mem_closure_iff_nhds]
  intro s hs
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hs
  rw [Real.ball_eq_Ioo] at hsub
  obtain ⟨t,ht,hne⟩ := (Ioo_infinite (by linarith : x-ε < x+ε)).exists_notMem_finite
    (finite_setOfPred_isRoot hp)
  exact ⟨t,hsub ht,lt_or_gt_of_ne (show p.eval t ≠ 0 from hne)⟩

lemma both_signs {a b : ℝ} (hab : a < b) (hd : 0 < p.natDegree)
    (hi : (∫ z in a..b, weight p a b z) = 0) :
    (∃ z ∈ Ioo a b, (H p).eval z < 0) ∧ (∃ z ∈ Ioo a b, 0 < (H p).eval z) := by
  obtain ⟨x,hx,hne⟩ := (Ioo_infinite hab).exists_notMem_finite
    (finite_setOfPred_isRoot (H_ne p hd))
  change (H p).eval x ≠ 0 at hne
  have hw : 0 < (b-x)*(x-a) := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)
  have hc := (weight_cont p a b).continuousOn (s := Icc a b)
  constructor
  · by_contra! hn
    have le (z) (hz : z ∈ Ioc a b) : 0 ≤ weight p a b z := by
      rcases hz.2.eq_or_lt with rfl|lt
      · simp [weight]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr hz.1.le))
        (hn z ⟨hz.1,lt⟩)
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f:=fun _ => 0) hab continuousOn_const hc le
      ⟨x,Ioo_subset_Icc_self hx,mul_pos hw ((hn x hx).lt_of_ne hne.symm)⟩
    simp [hi] at h
  · by_contra! hn
    have le (z) (hz : z ∈ Ioc a b) : weight p a b z ≤ 0 := by
      rcases hz.2.eq_or_lt with rfl|lt
      · simp [weight]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr hz.1.le)) (hn z ⟨hz.1,lt⟩)
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (g:=fun _ => 0) hab hc continuousOn_const le
      ⟨x,Ioo_subset_Icc_self hx,mul_neg_of_pos_of_neg hw ((hn x hx).lt_of_ne hne)⟩
    simp [hi] at h

lemma sign_change {a b : ℝ} (hab : a < b) (hd : 0 < p.natDegree)
    (hi : (∫ z in a..b, weight p a b z) = 0) :
    ∃ x ∈ Ioo a b, Change (H p) x := by
  obtain ⟨⟨x,hx,hn⟩,⟨y,hy,hp⟩⟩ := both_signs p hab hd hi
  exact isPreconnected_closed_iff.mp isPreconnected_Ioo _ _ isClosed_closure isClosed_closure
    (fun t _ => sign_dense _ (H_ne p hd) t)
    ⟨x,hx,subset_closure hn⟩ ⟨y,hy,subset_closure hp⟩

end Axial.Poly

namespace Axial.Data.PolynomialModel
open Poly Set
variable {n : ℕ} {D : Data n} {p : Polynomial ℝ}

theorem edge_change (E : D.PolynomialModel p) (hp : Positive p D.R) (hd : 0 < p.natDegree)
    {j i} (e : D.Edge j i) : ∃ x ∈ changes p D.R, D.v j < x ∧ x < D.v i := by
  obtain ⟨x,⟨l,u⟩,hc⟩ := sign_change p (E.increasing hp e) hd (E.eq36 e)
  refine ⟨x,?_,l,u⟩
  classical
  rw [changes,Finset.mem_filter,Multiset.mem_toFinset,Polynomial.mem_roots (H_ne p hd)]
  exact ⟨change_zero _ hc,⟨(E.spectral.bounds j).1.trans_lt l,
    u.trans_le (E.spectral.bounds i).2⟩,hc⟩

end Axial.Data.PolynomialModel
