module
public import Paper.Spectra
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Irreducibility is stated using common invariant subspaces.
We prove the scalar commutant criterion (H6) in the direction used. -/
@[expose] public section
noncomputable section
namespace Axial.Data
open scoped Matrix
open Matrix
variable {n : ℕ} (D : Data n)

def Preserves (A : Mat n) (U : Submodule ℂ (Fin n → ℂ)) :=
  ∀ x ∈ U, A *ᵥ x ∈ U

def Irreducible := ∀ U : Submodule ℂ (Fin n → ℂ),
  Preserves D.X U → Preserves D.Y U → Preserves D.Z U → U = ⊥ ∨ U = ⊤

variable {D}
theorem Irreducible.H6 (h : D.Irreducible) {B : Mat n}
    (hx : B*D.X=D.X*B) (hy : B*D.Y=D.Y*B) (hz : B*D.Z=D.Z*B) :
    ∃ c : ℂ, B = c • (1:Mat n) := by
  let : Nonempty (Fin n) := ⟨⟨0,lt_of_lt_of_le (by decide : 0 < 2) D.dim⟩⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (toLin' B)
  let U := Module.End.eigenspace (toLin' B) c
  have hp (A : Mat n) (ha : B*A=A*B) : Preserves A U := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change B *ᵥ x = c • x at hx
    change B *ᵥ A *ᵥ x = c • (A *ᵥ x)
    rw [mulVec_mulVec,ha,← mulVec_mulVec,hx,mulVec_smul]
  have he := (h U (hp _ hx) (hp _ hy) (hp _ hz)).resolve_left
    (Module.End.hasEigenvalue_iff.mp hc)
  refine ⟨c,toLin'.injective ?_⟩
  apply LinearMap.ext
  intro x
  have hmem : x ∈ U := he.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ _))
  rw [map_smul]
  change B *ᵥ x = c • ((1 : Mat n) *ᵥ x)
  rw [one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp hmem

lemma commute_from_W {B : Mat n} (hw : B * D.W = D.W * B) (ha : B * D.Wᴴ = D.Wᴴ * B) :
    B*D.X=D.X*B ∧ B*D.Y=D.Y*B := by
  rw [D.adjW,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul] at ha
  rw [W,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul] at hw
  have hx : B*D.X=D.X*B := by
    apply smul_right_injective (Mat n) (by norm_num : (2:ℂ) ≠ 0)
    dsimp only
    rw [two_smul,two_smul]
    exact (show B*D.X+B*D.X = (B*D.X+Complex.I • (B*D.Y))+(B*D.X-Complex.I • (B*D.Y))
      by abel).trans (by rw [hw,ha]; abel)
  rw [hx] at hw
  exact ⟨hx,smul_right_injective (Mat n) Complex.I_ne_zero (add_left_cancel hw)⟩

/-- Any labeling constant across the nonzero entries of W must be constant. -/
theorem Irreducible.constant (h : D.Irreducible) (c : Fin n → ℂ)
    (hc : ∀ i j, D.Edge i j → c i = c j) : ∀ i j, c i = c j := by
  let B := D.basis.symm (diagonal c)
  have he : D.basis B = diagonal c := D.basis.apply_symm_apply _
  have cw (A : Mat n) (ha : ∀ i j, D.basis A i j ≠ 0 → c i = c j) : B*A=A*B := by
    apply D.basis.injective
    change D.basis (B*A) = D.basis (A*B)
    rw [map_mul,map_mul,he]
    ext i j
    rw [diagonal_mul,mul_diagonal]
    by_cases hn : D.basis A i j = 0
    · rw [hn,mul_zero,zero_mul]
    rw [ha _ _ hn,mul_comm]
  have e := commute_from_W (D:=D) (cw D.W (fun i j hij => (hc j i hij).symm))
    (cw D.Wᴴ (by
      intro i j hne
      apply hc
      rw [map_adj,conjTranspose_apply] at hne
      exact fun hz => hne (by rw [show D.basis D.W j i = 0 from hz,star_zero])))
  have hz : B*D.Z=D.Z*B := by
    apply D.basis.injective
    change D.basis (B*D.Z) = D.basis (D.Z*B)
    rw [map_mul,map_mul,he,D.diagonalize,diag,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]
  obtain ⟨a,ha⟩ := h.H6 e.1 e.2 hz
  rw [ha,map_smul,map_one] at he
  have eq (i) : c i = a := by
    have hh := congrArg (fun A : Mat n => A i i) he.symm
    simpa using hh
  exact fun i j => (eq i).trans (eq j).symm

end Axial.Data
