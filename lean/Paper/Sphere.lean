module
public import Paper.Ordering
public import Paper.PolySpec
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Equations (5)–(8) as multivariate polynomials with actual partial
derivatives. Quantization extends the full Weyl average by linearity. -/
@[expose] public section
noncomputable section
namespace Axial.Weyl
open MvPolynomial Finset
variable {n : ℕ} (D : Data n)

abbrev P := MvPolynomial (Fin 3) ℝ
def F (r : ℝ) : P := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - C (r^2)
def multiplier (p : Polynomial ℝ) : P :=
  ∑ k ∈ range (p.natDegree+1), p.coeff k • (X 2 : P)^k
def coordinate (i : Fin 3) : Mat n := ![D.X,D.Y,D.Z] i

def letters (d : Fin 3 →₀ ℕ) :=
  List.replicate (d 0) D.X ++ List.replicate (d 1) D.Y ++ List.replicate (d 2) D.Z

def Q : P →ₗ[ℝ] Mat n := (basisMonomials (Fin 3) ℝ).constr ℝ (fun d => word (letters D d))

lemma Q_monomial (d : Fin 3 →₀ ℕ) : Q D (monomial d 1) = word (letters D d) := by
  change Q D (basisMonomials (Fin 3) ℝ d) = _
  rw [Q,Module.Basis.constr_basis]

lemma Q_constant (r : ℝ) : Q D (C r) = r • (1:Mat n) := by
  rw [show (C r:P) = r • monomial 0 1 by rw [smul_monomial,smul_eq_mul,mul_one,C_apply],
    map_smul,Q_monomial]
  have e := repeated D.X 0
  simpa [letters] using congrArg (fun x : Mat n => r • x) e

lemma Q_power (i : Fin 3) (k : ℕ) : Q D (X i ^ k) = coordinate D i ^ k := by
  rw [X_pow_eq_monomial,Q_monomial]
  have l : letters D (Finsupp.single i k) = List.replicate k (coordinate D i) := by
    fin_cases i <;> norm_num [letters,Finsupp.single_apply,coordinate]
  rw [l,repeated]

lemma Q_marked (i : Fin 3) (k : ℕ) :
    Q D (X i * X 2 ^ k) = ((k:ℝ)+1)⁻¹ • Poly.insertions D.Z (coordinate D i) k := by
  rw [X_pow_eq_monomial,X,monomial_mul_monomial,one_mul,Q_monomial]
  have l : letters D (Finsupp.single i 1 + Finsupp.single 2 k) =
      coordinate D i :: List.replicate k D.Z := by
    fin_cases i <;> norm_num [letters,Finsupp.single_apply,coordinate,Nat.add_comm 1,
      List.replicate_succ]
  rw [l,marked]

lemma Q_multiplier (p : Polynomial ℝ) (i : Fin 3) :
    Q D (multiplier p * X i) = Poly.weyl p D.Z (coordinate D i) := by
  rw [mul_comm (multiplier p)]
  simp only [multiplier,mul_sum,mul_smul_comm,map_sum,map_smul,
    Q_marked,Poly.weyl]

lemma Q_F : Q D (F D.R) = D.X^2 + D.Y^2 + D.Z^2 - D.R^2 • (1 : Mat n) := by
  rw [F,map_sub,map_add,map_add,Q_constant,Q_power,Q_power,Q_power]
  rfl

lemma gradient (r : ℝ) (i : Fin 3) : pderiv i (F r) = (2:ℝ) • (X i:P) := by
  fin_cases i <;> norm_num [F,pderiv_pow,Pi.single_apply,two_smul,two_mul]

lemma Q_gradient (p : Polynomial ℝ) (i : Fin 3) :
    Q D (multiplier p * pderiv i (F D.R)) = (2:ℝ) • Poly.weyl p D.Z (coordinate D i) := by
  rw [gradient,mul_smul_comm,map_smul,Q_multiplier]

structure Rules (p : Polynomial ℝ) : Prop where
  surface : Q D (F D.R) = 0
  xy : comm D.X D.Y = (Complex.I * D.h) • Q D (multiplier p * pderiv 2 (F D.R))
  yz : comm D.Y D.Z = (Complex.I * D.h) • Q D (multiplier p * pderiv 0 (F D.R))
  zx : comm D.Z D.X = (Complex.I * D.h) • Q D (multiplier p * pderiv 1 (F D.R))

variable {D} {p : Polynomial ℝ}

theorem Rules.specialize (r : Rules D p) : D.WeylRules p := by
  refine ⟨(Q_F D).symm.trans r.surface,?_,?_,?_⟩
  · rw [r.xy,Q_gradient]; rfl
  · rw [r.yz,Q_gradient]; rfl
  · rw [r.zx,Q_gradient]; rfl

theorem Rules.equations (r : Rules D p) : D.PolynomialModel p :=
  D.specialize_sphere p r.specialize

theorem eq14 (D : Data n) (p : Polynomial ℝ) (i : Fin 3) :
    Q D (multiplier p * X i) = S (Poly.prim p) D.Z (coordinate D i) := by
  rw [Q_multiplier,Poly.eq14]

end Axial.Weyl
