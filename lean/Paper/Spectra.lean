module
public import Paper.Algebra

/-! Diagonal entries of the Gram matrices, bounds and edge identities.
There are no simplicity or irreducibility hypotheses here. -/
@[expose] public section
noncomputable section
namespace Axial.Data
open scoped Matrix
open Finset
variable {n : ℕ} {D : Data n} {f : ℝ → ℝ} {m : ℝ → ℝ → ℝ}

lemma row_norm (A : Mat n) (i : Fin n) :
    (A*Aᴴ) i i = ((∑ j, ‖A i j‖^2 : ℝ):ℂ) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

lemma column_norm (A : Mat n) (i : Fin n) :
    (Aᴴ*A) i i = ((∑ j, ‖A j i‖^2 : ℝ):ℂ) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

namespace Spectral
variable (P : D.Spectral f m)
include P

lemma incoming (i) : (∑ j, ‖D.w i j‖^2) = car D.R D.h (D.v i) (f (D.v i)) := by
  apply Complex.ofReal_injective
  rw [← row_norm,P.left,diag,Matrix.diagonal_apply_eq]

lemma outgoing (i) : (∑ j, ‖D.w j i‖^2) = out D.R D.h (D.v i) (f (D.v i)) := by
  apply Complex.ofReal_injective
  rw [← column_norm,P.right,diag,Matrix.diagonal_apply_eq]

lemma nonneg (i) : 0 ≤ car D.R D.h (D.v i) (f (D.v i)) ∧
    0 ≤ out D.R D.h (D.v i) (f (D.v i)) := by
  rw [← P.incoming,← P.outgoing]
  constructor <;> exact sum_nonneg fun _ _ => sq_nonneg _

lemma bounds (i) : D.v i ∈ Set.Icc (-D.R) D.R := by
  obtain ⟨a,b⟩ := P.nonneg i
  unfold car at a
  unfold out at b
  have hs : (D.v i)^2 ≤ D.R^2 := by linarith
  exact (sq_le_sq₀ (abs_nonneg _) D.rad.le).mp (by rwa [sq_abs]) |> abs_le.mp

lemma source {i} (h : ∀ j, ¬D.Edge j i) : car D.R D.h (D.v i) (f (D.v i)) = 0 := by
  rw [← P.incoming]
  simp only [Edge,ne_eq,not_not] at h
  simp [h]

lemma sink {i} (h : ∀ j, ¬D.Edge i j) : out D.R D.h (D.v i) (f (D.v i)) = 0 := by
  rw [← P.outgoing]
  simp only [Edge,ne_eq,not_not] at h
  simp [h]

lemma associate (i j) :
    (car D.R D.h (D.v i) (f (D.v i)):ℂ)*D.w i j =
    (out D.R D.h (D.v j) (f (D.v j)):ℂ)*D.w i j := by
  have e := mul_assoc D.w D.wᴴ D.w
  rw [P.left,P.right,diag,diag] at e
  have b := congrArg (fun A : Mat n => A i j) e
  simpa only [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (D.w i j)] using b

lemma tied {i j} (e : D.Edge j i) :
    car D.R D.h (D.v i) (f (D.v i)) = out D.R D.h (D.v j) (f (D.v j)) :=
  Complex.ofReal_injective (mul_right_cancel₀ e (P.associate i j))

lemma step {i j} (e : D.Edge j i) : D.v i - D.v j = 2*D.h*m (D.v i) (D.v j) :=
  Complex.ofReal_injective (mul_right_cancel₀ e (P.shift i j))

lemma functional {i j} (e : D.Edge j i) :
    D.v i * f (D.v i) + D.v j * f (D.v j) - (D.v i + D.v j) * m (D.v i) (D.v j) = 0 := by
  have t := P.tied e
  unfold car out at t
  apply mul_left_cancel₀ (show 2*D.h ≠ 0 from (mul_pos (by norm_num) D.planck).ne')
  linear_combination t + (D.v i + D.v j)*P.step e

end Spectral
end Axial.Data
