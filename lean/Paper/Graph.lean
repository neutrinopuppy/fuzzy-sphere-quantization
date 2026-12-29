module
public import Paper.Paths
public import Paper.Basis
public import Paper.Irreducible

/-! No four corners on two rows and two columns. Row and column
orthogonality then imply a single incoming and outgoing edge at most. -/
@[expose] public section
noncomputable section
namespace Axial.Data
open Finset
open scoped Matrix
variable {n : ℕ} {D : Data n} {p : Polynomial ℝ}

def Simple (D : Data n) := Function.Injective D.v

namespace PolynomialModel
variable (E : D.PolynomialModel p) (hv : D.Simple)
include E hv

lemma rectangle {a b c d} (e₁ : D.Edge a c) (e₂ : D.Edge a d)
    (e₃ : D.Edge b c) (e₄ : D.Edge b d) : a=b ∨ c=d := by
  have h : (D.v a-D.v b)*(D.v c-D.v d) = 0 := by
    linear_combination (-1/2:ℝ)*E.edge_square e₁ + (1/2:ℝ)*E.edge_square e₂ +
      (1/2:ℝ)*E.edge_square e₃ + (-1/2:ℝ)*E.edge_square e₄
  exact (mul_eq_zero.mp h).imp (fun t => hv (sub_eq_zero.mp t)) (fun t => hv (sub_eq_zero.mp t))

theorem H4 {a c d} (ec : D.Edge a c) (ed : D.Edge a d) : c=d := by
  by_contra h
  have eq : ∑ b, D.w c b * star (D.w d b) = 0 :=
    (E.spectral.H1_H2 h).2
  have aux (b) (_ : b ∈ univ) (ne : b ≠ a) : D.w c b * star (D.w d b) = 0 := by
    by_cases he : D.w c b = 0
    · rw [he,zero_mul]
    have hz : D.w d b = 0 := by
      by_contra hne
      exact h ((E.rectangle hv ec ed he hne).resolve_left ne.symm)
    rw [hz,star_zero,mul_zero]
  rw [sum_eq_single_of_mem a (mem_univ _) aux] at eq
  exact mul_ne_zero ec (star_ne_zero.mpr ed) eq

theorem H5 {a b c} (ea : D.Edge a c) (eb : D.Edge b c) : a=b := by
  by_contra h
  have eq : ∑ d, star (D.w d a) * D.w d b = 0 := by
    change (D.wᴴ*D.w) a b = 0
    rw [E.spectral.right,diag,Matrix.diagonal_apply_ne _ h]
  have aux (d) (_ : d ∈ univ) (ne : d ≠ c) : star (D.w d a) * D.w d b = 0 := by
    by_cases he : D.w d a = 0
    · rw [he,star_zero,zero_mul]
    rw [show D.w d b = 0 by
      by_contra hne
      exact ne ((E.rectangle hv ea he eb hne).resolve_left h).symm,mul_zero]
  rw [sum_eq_single_of_mem c (mem_univ _) aux] at eq
  exact mul_ne_zero (star_ne_zero.mpr ea) eb eq

lemma connected (hi : D.Irreducible) {s} (hs : D.Source s) (j) : D.Reaches s j := by
  classical
  let c : Fin n → ℂ := fun i => if D.Reaches s i then 1 else 0
  have he (i k) (e : D.Edge i k) : D.Reaches s i ↔ D.Reaches s k := by
    constructor
    · rintro ⟨l,hl⟩
      exact ⟨l+1,.step hl e⟩
    rintro ⟨l,hl⟩
    cases hl with
    | start => exact (hs _ e).elim
    | step h' e' => rw [E.H5 hv e e']; exact ⟨_,h'⟩
  have e := hi.constant c (by intro i k h; simp only [c,he i k h]) s j
  have hh : D.Reaches s s := ⟨0,.start⟩
  by_contra hn
  simp [c,hh,hn] at e

lemma unique_at {s i j k} (a : D.Path s i k) (b : D.Path s j k) : i=j := by
  induction a generalizing j with
  | start => cases b; rfl
  | step _ e ih =>
    cases b with
    | step h' e' =>
      obtain rfl := ih h'
      exact E.H4 hv e e'

end PolynomialModel
end Axial.Data
