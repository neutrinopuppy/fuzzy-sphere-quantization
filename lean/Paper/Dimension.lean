module
public import Paper.Graph

/-! Ordering and dimension. Only this argument about a single path through
all the states needs simplicity and irreducibility. -/
@[expose] public section
noncomputable section
namespace Axial.Data
open Poly
variable {n : ℕ} {D : Data n} {p : Polynomial ℝ}

theorem Spectral.eq25 {f : ℝ → ℝ} {m : ℝ → ℝ → ℝ} (P : D.Spectral f m) :
    Monotone (D.v ∘ D.order) ∧ ∀ i, D.v (D.order i) ∈ Set.Icc (-D.R) D.R :=
  ⟨Tuple.monotone_sort _,fun i => P.bounds (D.order i)⟩

theorem Simple.eq42 (hv : D.Simple) : StrictMono (D.v ∘ D.order) :=
  (Tuple.monotone_sort _).strictMono_of_injective (Function.Injective.comp hv D.order.injective)

namespace PolynomialModel
variable (E : D.PolynomialModel p) (hp : Positive p D.R) (hv : D.Simple)
  (hi : D.Irreducible)
include E hp hv

lemma path_le {s i j k l} (a : D.Path s i k) (b : D.Path s j l) (h : k ≤ l) :
    D.v i ≤ D.v j := by
  induction b with
  | start =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact le_of_eq (congrArg D.v (E.unique_at hv a .start))
  | @step t j m b e ih =>
    rcases h.eq_or_lt with h' | h'
    · subst k
      exact le_of_eq (congrArg D.v (E.unique_at hv a (.step b e)))
    exact (ih (Nat.le_of_lt_succ h')).trans (E.increasing hp e).le

include hi

theorem consecutive {i j} (lt : D.v i < D.v j)
    (gap : ∀ k, D.v i < D.v k → D.v k < D.v j → False) : D.Edge i j := by
  obtain ⟨s,hs⟩ := D.lowest
  have src := E.lowest_source hp hs
  obtain ⟨k,a⟩ := E.connected hv hi src i
  obtain ⟨l,b⟩ := E.connected hv hi src j
  have h : k < l := lt_of_not_ge fun h => lt.not_ge (E.path_le hp hv b a h)
  cases b with
  | start => omega
  | @step t j m b e =>
    have hh := E.path_le hp hv a b (Nat.le_of_lt_succ h)
    have ht := hv (hh.eq_or_lt.resolve_right fun q => gap t q (E.increasing hp e))
    rwa [ht]

theorem eq43 (i j : Fin n) (h : i.val+1 = j.val) : D.Edge (D.order i) (D.order j) := by
  apply E.consecutive hp hv hi (hv.eq42 (show i < j by omega))
  intro t a b
  obtain ⟨k,rfl⟩ := D.order.surjective t
  have h1 : i < k := hv.eq42.lt_iff_lt.mp a
  have h2 : k < j := hv.eq42.lt_iff_lt.mp b
  omega

theorem eq44 (hd : 0 < p.natDegree) :
    n - 1 ≤ nH p D.R ∧ nH p D.R ≤ p.natDegree - 1 ∧
    n ≤ nH p D.R + 1 ∧ nH p D.R + 1 ≤ p.natDegree ∧ n ≤ p.natDegree := by
  obtain ⟨s,hs⟩ := D.lowest
  have all : ∀ i, ∃ k, D.Path s i k := E.connected hv hi (E.lowest_source hp hs)
  choose k paths using all
  let code : Fin n → Fin (nH p D.R + 1) :=
    fun i => ⟨k i,Nat.lt_succ_of_le (E.G5 hp hd (paths i))⟩
  have inj : Function.Injective code := by
    intro i j hij
    have e : k i = k j := congrArg Fin.val hij
    exact E.unique_at hv (paths i) (e.symm ▸ paths j)
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_fin] at h
  have := eq39 p D.R
  omega

end PolynomialModel
end Axial.Data
