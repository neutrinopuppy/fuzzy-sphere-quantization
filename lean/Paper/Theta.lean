module
public import Paper.Inverse

/-! Appendix J. The characteristic-polynomial identity for AB and BA
counts every occurrence of zero as well as every positive eigenvalue. -/
@[expose] public section
noncomputable section
namespace Axial
open scoped Matrix
open Finset
variable {n : ℕ}

namespace Pole
variable (r h a b : ℝ)

def theta (x : ℝ) := r^2-x^2 + 2*h*(a*x+b/x)

lemma theta_car {x : ℝ} (hx : x ≠ 0) :
    car r h x (f a b x) = theta r h a b x := by
  unfold car f theta
  field_simp

lemma theta_out {x : ℝ} (hx : x ≠ 0) :
    out r h x (f a b x) = theta r h a b (-x) := by
  rw [← theta_car _ _ _ _ (neg_ne_zero.mpr hx)]
  unfold out car f
  rw [neg_sq]
  ring

lemma J8 {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    theta r h a b x - theta r h a b (-y) =
    (x+y) * (-(x-y) + 2*h*mean a b x y) := by
  unfold theta mean
  field_simp
  ring

lemma mean_diff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x-y)*mean a b x y = primitive a b x - primitive a b y := by
  unfold primitive mean
  field_simp
  ring

variable {r h a b}

lemma positive (ha : 0 ≤ a) (hb : 0 < b) {x : ℝ} (hx : x ≠ 0) :
    0 < f a b x := add_pos_of_nonneg_of_pos ha (div_pos hb (sq_pos_of_ne_zero hx))

theorem J9_J11 (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 < b) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (he : theta r h a b x = theta r h a b (-y))
    (hne : x+y ≠ 0) : x-y = 2*h*mean a b x y ∧ x ≠ y ∧
    (x-y)^2 = 2*h*(primitive a b x - primitive a b y) := by
  have h₁ := J8 r h a b hx hy
  rw [he,sub_self] at h₁
  have h₂ := (mul_eq_zero.mp h₁.symm).resolve_left hne
  have h₃ : x-y = 2*h*mean a b x y := by linarith
  refine ⟨h₃,?_,?_⟩
  · rintro rfl
    have hm : 0 < mean a b x x := by simpa only [mean,f,sq] using positive ha hb hx
    exact (mul_pos (mul_pos (by norm_num) hh) hm).ne' (h₃.symm.trans (sub_self x))
  rw [← mean_diff _ _ hx hy]
  linear_combination (x-y)*h₃

lemma min_pair (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 < b) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (he : theta r h a b x = theta r h a b (-y))
    (hle : primitive a b x ≤ primitive a b y) : y = -x := by
  by_contra hne
  obtain ⟨_,hne',hs⟩ := J9_J11 hh ha hb hx hy he
    (fun e => hne (by linarith))
  have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr hne')
  rw [hs] at hpos
  exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle))

end Pole

lemma diag_roots (g : Fin n → ℝ) :
    (diag g).charpoly.roots = univ.val.map (fun i => (g i:ℂ)) := by
  rw [diag,Matrix.charpoly_diagonal,Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton]
  exact prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

namespace Data.PoleModel
open Pole
variable {D : Data n} {a b : ℝ} (E : D.PoleModel a b)
include E

theorem J4 : D.w*D.wᴴ = diag (fun i => theta D.R D.h a b (D.v i)) ∧
    D.wᴴ*D.w = diag (fun i => theta D.R D.h a b (-D.v i)) := by
  rw [E.spectral.left,E.spectral.right]
  constructor
  · exact congrArg diag (funext fun i => theta_car _ _ _ _ (E.J2 i))
  exact congrArg diag (funext fun i => theta_out _ _ _ _ (E.J2 i))

theorem J5 : comm D.Z D.W =
    (2*D.h:ℝ) • (a • D.W + b • (D.Z⁻¹*D.W*D.Z⁻¹)) := by
  rw [E.eqs.raising (Pole.linear a b E.unitZ D.X D.Y),Pole.eq46 _ _ E.unitZ]

theorem gram_match :
    univ.val.map (fun i => (theta D.R D.h a b (D.v i):ℂ)) =
    univ.val.map (fun i => (theta D.R D.h a b (-D.v i):ℂ)) := by
  have e := Matrix.charpoly_mul_comm D.w D.wᴴ
  rw [E.J4.1,E.J4.2] at e
  simpa only [diag_roots] using congrArg Polynomial.roots e

end Data.PoleModel
end Axial
