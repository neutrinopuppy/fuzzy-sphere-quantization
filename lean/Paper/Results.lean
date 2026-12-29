module
public import Paper.Sphere
public import Paper.Planck
public import Paper.Dimension
public import Paper.Classical

/-! Entry points for the checklist. The polynomial assumptions may be
given directly as PolynomialModel, or obtained via Weyl.Rules.equations.
Only the dimension theorem below adds simplicity and irreducibility. -/
@[expose] public section
noncomputable section
namespace Axial
open Poly Data Filter
open scoped Topology
variable {n : ℕ} {D : Data n} {p : Polynomial ℝ} {a b R : ℝ}

theorem Poly.mem_changes (hd : 0 < p.natDegree) {x : ℝ} :
    x ∈ changes p R ↔ x ∈ Set.Ioo (-R) R ∧ Change (H p) x := by
  classical
  rw [changes,Finset.mem_filter,Multiset.mem_toFinset,Polynomial.mem_roots (H_ne p hd)]
  exact ⟨And.right,fun h => ⟨change_zero _ h.2,h⟩⟩

theorem Poly.average_formula (p : Polynomial ℝ) (x y : ℝ) :
    mean p x y = if x = y then f p x else (∫ z in y..x, f p z)/(x-y) := by
  split
  · subst x; exact mean_self _ _
  next h => rw [mean_integral,mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)]

theorem Data.PolynomialModel.eq29 (E : D.PolynomialModel p) (i j) :
    ((D.v i - D.v j:ℝ):ℂ)*D.w i j =
    ((2*D.h*mean p (D.v i) (D.v j):ℝ):ℂ)*D.w i j := E.spectral.shift i j

theorem Data.PolynomialModel.eq34 (E : D.PolynomialModel p) {i j} (e : D.Edge j i) :
    D.v i * f p (D.v i) + D.v j * f p (D.v j) -
    (D.v i + D.v j) * mean p (D.v i) (D.v j) = 0 := E.spectral.functional e

/-- Every direct connection crosses a sign change strictly inside its interval. -/
theorem polynomial_sign (E : D.PolynomialModel p) (hp : Positive p D.R)
    (hd : 0 < p.natDegree) {i j} (e : D.Edge j i) :
    D.v j < D.v i ∧ (∃ x ∈ changes p D.R, D.v j < x ∧ x < D.v i) ∧
    nH p D.R ≤ p.natDegree - 1 :=
  ⟨E.increasing hp e,E.edge_change hp hd e,eq39 p D.R⟩

def degreeBound (p : Polynomial ℝ) (r : ℝ) :=
  r / (maximum p r * Real.sqrt ((p.natDegree:ℝ)^2-1))

/-- Equations (39)–(40), also proving that degree one cannot occur. -/
theorem polynomial_bounds (E : D.PolynomialModel p) (hp : Positive p D.R)
    (hd : 0 < p.natDegree) :
    let k : ℝ := nH p D.R
    1 ≤ nH p D.R ∧ nH p D.R ≤ p.natDegree-1 ∧ 2 ≤ p.natDegree ∧
    0 < degreeBound p D.R ∧
    degreeBound p D.R ≤ D.R/(maximum p D.R*Real.sqrt (k*(k+2))) ∧
    D.R/(maximum p D.R*Real.sqrt (k*(k+2))) ≤ D.h := by
  obtain ⟨hk,hl,hu⟩ := E.eq40 hp hd
  have hk' : 0 < nH p D.R := by exact_mod_cast hk
  have hN := eq39 p D.R
  have dd : 2 ≤ p.natDegree := by omega
  refine ⟨hk',hN,dd,?_,hu,hl⟩
  have d : (2:ℝ) ≤ p.natDegree := by exact_mod_cast dd
  have h : 0 < (p.natDegree:ℝ)^2 - 1 := by nlinarith
  have := max_pos p _ D.rad hp
  have := D.rad
  unfold degreeBound
  positivity

/-- Equations (43)–(44), with an explicit spectral permutation. -/
theorem polynomial_dimension (E : D.PolynomialModel p) (hp : Positive p D.R)
    (hd : 0 < p.natDegree) (hi : D.Irreducible) (hv : D.Simple) :
    StrictMono (D.v ∘ D.order) ∧
    (∀ i j : Fin n, i.val+1 = j.val → D.Edge (D.order i) (D.order j)) ∧
    n-1 ≤ nH p D.R ∧ nH p D.R ≤ p.natDegree-1 ∧
    n ≤ nH p D.R+1 ∧ nH p D.R+1 ≤ p.natDegree ∧ n ≤ p.natDegree :=
  ⟨hv.eq42,E.eq43 hp hv hi,E.eq44 hp hv hi hd⟩

/-- For a fixed nonconstant positive polynomial and radius, even an
arbitrarily late subsequence of realizations rules out a zero limit. -/
theorem polynomial_no_classical_limit (hp : Positive p R) (hd : 0 < p.natDegree)
    {h : ℕ → ℝ} (realized : ∃ᶠ k in atTop, ∃ m, ∃ A : Data m,
      A.PolynomialModel p ∧ A.R = R ∧ A.h = h k) : ¬ Tendsto h atTop (𝓝 0) := by
  intro tend
  have lower {m} {A : Data m} (E : A.PolynomialModel p) (er : A.R = R) :
      0 < degreeBound p R ∧ degreeBound p R ≤ A.h := by
    subst R
    obtain ⟨_,_,_,pos,le,le'⟩ := polynomial_bounds E hp hd
    exact ⟨pos,le.trans le'⟩
  obtain ⟨_,_,_,E,er,_⟩ := realized.exists
  obtain ⟨k,⟨m,A,P,r,he⟩,hlt⟩ :=
    (realized.and_eventually (tend.eventually_lt_const (lower E er).1)).exists
  exact hlt.not_ge (he ▸ (lower P r).2)

/-- (45)–(48) with invertibility and the fundamental commutation relations.
The bound on the ratio is necessary for existence. -/
theorem inverse_square (E : D.PoleModel a b) :
    Even n ∧ 0 < a ∧ b/a ≤ D.R^2/(7+4*Real.sqrt 3) ∧
    0 < (3*Real.sqrt 3/2)*(1/a)*Real.sqrt (b/a) ∧
    (3*Real.sqrt 3/2)*(1/a)*Real.sqrt (b/a) ≤ D.h :=
  ⟨E.even,E.eq47.1,E.eq47.2,E.eq48⟩

end Axial
