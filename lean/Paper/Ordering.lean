module
public import Paper.Weyl
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin

/-! Weyl symmetrization by averaging over all labeled permutations.
Double counting proves the uniform average over the marked positions. -/
@[expose] public section
noncomputable section
namespace Axial.Weyl
open Equiv Finset
variable {n k : ℕ}

def average (g : Fin k → Mat n) : Mat n :=
  (Fintype.card (Perm (Fin k)):ℝ)⁻¹ •
    ∑ σ : Perm (Fin k), (List.ofFn fun i => g (σ.symm i)).prod

def word (l : List (Mat n)) := average l.get

lemma word_of_length (l : List (Mat n)) (h : l.length = k) :
    word l = average (fun i : Fin k => l[i.val]'(h.symm ▸ i.isLt)) := by
  subst k
  rfl

lemma uniform (g : Fin (k+1) → Mat n) :
    (Fintype.card (Perm (Fin (k+1))):ℝ)⁻¹ • (∑ σ : Perm (Fin (k+1)), g (σ 0)) =
      ((k:ℝ)+1)⁻¹ • (∑ i, g i) := by
  let G := Perm (Fin (k+1))
  have eq (i : Fin (k+1)) : (∑ σ : Perm (Fin (k+1)), g (σ i)) =
      ∑ σ : Perm (Fin (k+1)), g (σ 0) := by
    simpa using Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 i))
      (fun σ : Perm (Fin (k+1)) => g (σ 0))
  have cnt : ((k:ℝ)+1) • (∑ σ : Perm (Fin (k+1)), g (σ 0)) =
      (Fintype.card G:ℝ) • ∑ i, g i := by
    calc
      _ = ∑ i : Fin (k+1), ∑ σ : Perm (Fin (k+1)), g (σ i) := by
        simp only [eq,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
          Nat.cast_add,Nat.cast_one]
      _ = _ := by
        rw [sum_comm]
        simp only [Equiv.sum_comp,sum_const,card_univ,Nat.cast_smul_eq_nsmul,G]
  have hG : (Fintype.card G:ℝ) ≠ 0 := by unfold G; positivity
  apply smul_right_injective (Mat n) (by positivity : (k:ℝ)+1 ≠ 0)
  dsimp only
  rw [smul_comm ((k:ℝ)+1),cnt,inv_smul_smul₀ hG,smul_inv_smul₀ (by positivity)]

lemma marked_prod (Z A : Mat n) (j : Fin (k+1)) :
    (List.ofFn fun i => if i=j then A else Z).prod = Z^j.val*A*Z^(k-j.val) := by
  induction k with
  | zero => fin_cases j; simp [List.ofFn_succ]
  | succ k ih =>
    cases j using Fin.cases with
    | zero => simp [List.ofFn_succ,List.ofFn_const,pow_succ']
    | succ j =>
      simp only [List.ofFn_succ (n:=k+1),List.prod_cons,ite_eq_right (Fin.succ_ne_zero j).symm,
        Fin.succ_inj,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
      rw [ih,pow_succ']
      simp only [mul_assoc]

theorem marked (Z A : Mat n) (k : ℕ) :
    word (A :: List.replicate k Z) = ((k:ℝ)+1)⁻¹ • Poly.insertions Z A k := by
  rw [word_of_length _ (show (A :: List.replicate k Z).length = k+1 by simp)]
  have elem : (fun i : Fin (k+1) => (A :: List.replicate k Z)[i.val]'(by simp; omega)) =
      (fun i => if i=0 then A else Z) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [elem,average]
  simp only [Equiv.symm_apply_eq,marked_prod]
  rw [uniform (fun j : Fin (k+1) => Z^j.val*A*Z^(k-j.val)),Poly.insertions,
    Fin.sum_univ_eq_sum_range (fun i => Z^i*A*Z^(k-i))]

theorem repeated (A : Mat n) (k : ℕ) : word (List.replicate k A) = A^k := by
  rw [word_of_length _ (List.length_replicate (n:=k) (a:=A)),average]
  simp only [List.getElem_replicate,List.ofFn_const,List.prod_replicate,sum_const,
    card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (by positivity) _

end Axial.Weyl
