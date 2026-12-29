module
public import Paper.Spectra
public import Mathlib.Data.Fin.Tuple.Sort

/-! Completeness and the Casimir estimate. Coordinates in this file are
those of the orthonormal Z-eigenbasis except where U is explicit. -/
@[expose] public section
noncomputable section
namespace Axial.Data
open Matrix
open scoped Matrix
variable {n : ℕ} (D : Data n)

def order := Tuple.sort D.v

theorem eq24 :
    let U : Mat n := D.hermZ.eigenvectorUnitary
    (∀ r s, (∑ j, U r j * star (U s j)) = if r=s then 1 else 0) ∧
    (∀ i j, (∑ r, star (U r i) * U r j) = if i=j then 1 else 0) := by
  let U : Mat n := D.hermZ.eigenvectorUnitary
  constructor
  · intro r s
    change (U*Uᴴ) r s = _
    rw [show U*Uᴴ = 1 from D.complete.2,Matrix.one_apply]
  intro i j
  change (Uᴴ*U) i j = _
  rw [show Uᴴ*U = 1 from D.complete.1,Matrix.one_apply]

lemma square_coordinate (A : Mat n) (ha : A.IsHermitian) (i : Fin n) :
    D.basis (A^2) i i = ((∑ j, ‖D.basis A i j‖^2:ℝ):ℂ) := by
  rw [map_pow,sq,← row_norm,← map_adj,ha.eq]

/-- (25) follows from Hermiticity and (10) alone. -/
theorem eq25 (sphere : D.X^2+D.Y^2+D.Z^2 = (D.R^2:ℝ) • (1:Mat n)) :
    Monotone (D.v ∘ D.order) ∧ ∀ i, D.v (D.order i) ∈ Set.Icc (-D.R) D.R := by
  refine ⟨Tuple.monotone_sort _,fun r => ?_⟩
  let i := D.order r
  have e := congrArg (fun A => D.basis A i i) sphere
  simp only [map_add,Matrix.add_apply,D.square_coordinate _ D.hermX,D.square_coordinate _ D.hermY,
    map_real,map_one,Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one] at e
  simp only [map_pow,D.diagonalize,diag,diagonal_pow,diagonal_apply_eq,Pi.pow_apply] at e
  have eq : (∑ j, ‖D.basis D.X i j‖^2) + (∑ j, ‖D.basis D.Y i j‖^2) +
      D.v i ^ 2 = D.R^2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add,Complex.ofReal_pow] using e
  apply abs_le.mp
  apply (sq_le_sq₀ (abs_nonneg _) D.rad.le).mp
  rw [sq_abs,← eq]
  exact le_add_of_nonneg_left (by positivity)

theorem G2 (i : Fin n) :
    D.wᴴ *ᵥ Pi.single i 1 = ∑ j, star (D.w i j) • (Pi.single j 1 : Fin n → ℂ) := by
  rw [mulVec_single_one]
  funext r
  rw [Matrix.col_apply,Matrix.conjTranspose_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

variable {D} {f : ℝ → ℝ} {m : ℝ → ℝ → ℝ}

theorem Spectral.H1_H2 (P : D.Spectral f m) {i j} (h : i ≠ j) :
    (D.w*D.wᴴ) i j = 0 ∧ (∑ k, D.w i k * star (D.w j k)) = 0 := by
  have e : (D.w*D.wᴴ) i j = 0 := by
    rw [P.left,diag,diagonal_apply_ne _ h]
  exact ⟨e,e⟩

end Axial.Data
