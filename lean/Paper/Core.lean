module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Basic matrix framework for the axial Weyl sphere. -/
@[expose] public section
noncomputable section
namespace Axial
open scoped Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

structure Data (n : ℕ) where
  dim : 2 ≤ n
  R : ℝ
  h : ℝ
  rad : 0 < R
  planck : 0 < h
  X : Mat n
  Y : Mat n
  Z : Mat n
  hermX : X.IsHermitian
  hermY : Y.IsHermitian
  hermZ : Z.IsHermitian

variable {n : ℕ}
def comm (A B : Mat n) := A*B-B*A
def diag (v : Fin n → ℝ) : Mat n := Matrix.diagonal fun i => (v i : ℂ)
def car (r h x y : ℝ) := r^2 - x^2 + 2*h*y*x
def out (r h x y : ℝ) := r^2 - x^2 - 2*h*y*x

namespace Data
variable (D : Data n)

def W := D.X + Complex.I • D.Y
abbrev basis := Unitary.conjStarAlgAut ℂ (Mat n) (star D.hermZ.eigenvectorUnitary)
abbrev v := D.hermZ.eigenvalues
abbrev w := D.basis D.W

lemma diagonalize : D.basis D.Z = diag D.v :=
  D.hermZ.conjStarAlgAut_star_eigenvectorUnitary

structure Equations (L : Mat n) (S : Mat n → Mat n) : Prop where
  sphere : D.X^2+D.Y^2+D.Z^2 = (D.R^2:ℝ) • (1:Mat n)
  xy : comm D.X D.Y = (Complex.I * (2*D.h:ℂ)) • (L*D.Z)
  yz : comm D.Y D.Z = (Complex.I * (2*D.h:ℂ)) • S D.X
  zx : comm D.Z D.X = (Complex.I * (2*D.h:ℂ)) • S D.Y

/-- The two Gram identities and the entrywise raising relation in the
orthonormal eigenbasis. Each multiplier below supplies a proof of these. -/
structure Spectral (f : ℝ → ℝ) (m : ℝ → ℝ → ℝ) : Prop where
  left : D.w*D.wᴴ = diag (fun i => car D.R D.h (D.v i) (f (D.v i)))
  right : D.wᴴ*D.w = diag (fun i => out D.R D.h (D.v i) (f (D.v i)))
  shift : ∀ i j, ((D.v i-D.v j:ℝ):ℂ)*D.w i j =
    ((2*D.h*m (D.v i) (D.v j):ℝ):ℂ)*D.w i j

/-- j → i in the paper. -/
def Edge (j i : Fin n) := D.w i j ≠ 0

end Data
end Axial
