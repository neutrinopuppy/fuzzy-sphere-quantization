module
public import Paper.Paths

/-! Appendix G and inequality (40), for arbitrary spectral multiplicities. -/
@[expose] public section
noncomputable section
namespace Axial.Poly

lemma terminal_estimate {r h y z L : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hz : 0 < z) (hm : z ≤ L) (e : r^2 = y^2 + 2*h*z*y)
    (h0 : 0 ≤ r^2 - y^2 + 2*h*z*y) :
    0 < y ∧ r^2 ≤ y^2+2*h*L*y ∧ Real.sqrt (r^2+(h*L)^2) ≤ y+h*L := by
  have h1 : 0 ≤ y := nonneg_of_mul_nonneg_right
    (by linarith only [e,h0] : 0 ≤ 2*h*z*y) (by positivity)
  have hy : 0 < y := h1.lt_of_ne fun he => by
    rw [← he] at e
    nlinarith
  have hb : r^2 ≤ y^2+2*h*L*y := by
    rw [e]
    gcongr
  refine ⟨hy,hb,Real.sqrt_le_iff.mpr ⟨?_,?_⟩⟩
  · have : 0 < L := hz.trans_le hm
    positivity
  linarith

lemma final_estimate {r h L k d : ℝ} (hr : 0 < r) (hh : 0 < h) (hl : 0 < L)
    (hk : 0 ≤ k) (hd : k+1 ≤ d)
    (h0 : Real.sqrt (r^2+(h*L)^2) ≤ (k+1)*(h*L)) :
    0 < k ∧ r/(L*Real.sqrt (k*(k+2))) ≤ h ∧
    r/(L*Real.sqrt (d^2-1)) ≤ r/(L*Real.sqrt (k*(k+2))) := by
  have he := (Real.sqrt_le_iff.mp h0).2
  have ks : r^2 ≤ (h*L)^2*(k*(k+2)) := by linarith
  have kp : 0 < k := hk.lt_of_ne fun e => by rw [← e] at ks; nlinarith
  have hz : 0 < k*(k+2) := by positivity
  refine ⟨kp,(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · rw [← mul_assoc]
    apply (sq_le_sq₀ hr.le (by positivity : 0 ≤ h*L*Real.sqrt (k*(k+2)))).mp
    rwa [mul_pow,Real.sq_sqrt hz.le]
  have hd' : k*(k+2) ≤ d^2-1 := by nlinarith
  gcongr

end Axial.Poly

namespace Axial.Data.PolynomialModel
open Poly
variable {n : ℕ} {D : Data n} {p : Polynomial ℝ} (E : D.PolynomialModel p)
  (hp : Positive p D.R) (hd : 0 < p.natDegree)
include E hp

theorem G6_G7 {s t : Fin n} (hs : D.Source s) (ht : D.Sink t) :
    let B := D.h*maximum p D.R
    D.v s < 0 ∧ 0 < D.v t ∧
    D.R^2 ≤ (D.v s)^2+2*B*(-D.v s) ∧ D.R^2 ≤ (D.v t)^2+2*B*D.v t ∧
    2*(Real.sqrt (D.R^2+B^2)-B) ≤ D.v t - D.v s := by
  have a := E.spectral.source hs
  have b := E.spectral.sink ht
  have c := (E.spectral.nonneg s).2
  have d := (E.spectral.nonneg t).1
  unfold car at a d
  unfold out at b c
  have m (i) : f p (D.v i) ≤ maximum p D.R :=
    (max_spec p D.R D.rad).2 ⟨D.v i,E.spectral.bounds i,rfl⟩
  obtain ⟨h1,h2,h3⟩ := terminal_estimate D.rad D.planck
    (hp _ (E.spectral.bounds s)) (m s) (y:=-D.v s) (by linarith) (by linarith)
  obtain ⟨h4,h5,h6⟩ := terminal_estimate D.rad D.planck
    (hp _ (E.spectral.bounds t)) (m t) (y:=D.v t) (by linarith) d
  dsimp only
  exact ⟨by linarith,h4,by linarith,by linarith,by linarith⟩

include hd

theorem eq40 :
    let L := maximum p D.R
    let k : ℝ := nH p D.R
    let d : ℝ := p.natDegree
    0 < k ∧ D.R/(L*Real.sqrt (k*(k+2))) ≤ D.h ∧
    D.R/(L*Real.sqrt (d^2-1)) ≤ D.R/(L*Real.sqrt (k*(k+2))) := by
  obtain ⟨s,t,l,hs,ht,path⟩ := E.terminal_path hp
  have h0 := (E.G6_G7 hp hs ht).2.2.2.2
  have h1 := E.G8 hp path
  have h2 := E.G5 hp hd path
  have h3 : nH p D.R+1 ≤ p.natDegree := by have := eq39 p D.R; omega
  have hL := max_pos p _ D.rad hp
  have hh := D.planck
  have h4 : 2*l*D.h*maximum p D.R ≤ 2*(nH p D.R:ℝ)*D.h*maximum p D.R := by gcongr
  exact final_estimate D.rad hh hL (Nat.cast_nonneg _) (by exact_mod_cast h3) (by linarith)

end Axial.Data.PolynomialModel
