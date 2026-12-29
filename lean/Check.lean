module
import Paper

/-! Print the statements of the main results, then the axiom dependencies
of every named theorem and lemma in the companion. -/

open Axial

#check Weyl.Rules.equations
#check Poly.eq13
#check Weyl.eq14
#check Data.eq25
#check Data.PolynomialModel.eq36
#check polynomial_sign
#check polynomial_bounds
#check polynomial_dimension
#check polynomial_no_classical_limit
#check Pole.eq46
#check Data.PoleModel.paired
#check inverse_square
#check Data.PoleModel.no_classical_limit

-- Integration checks starting with the unspecialized Weyl equations.
section
variable {n : ℕ} {D : Data n} {p : Polynomial ℝ}
  (r : Weyl.Rules D p) (hp : Poly.Positive p D.R) (hd : 0 < p.natDegree)
include r hp hd

example : 0 < degreeBound p D.R ∧ degreeBound p D.R ≤ D.h := by
  obtain ⟨_,_,_,pos,lo,hi⟩ := polynomial_bounds r.equations hp hd
  exact ⟨pos,lo.trans hi⟩

example (irr : D.Irreducible) (simple : D.Simple) : n ≤ p.natDegree := by
  obtain ⟨_,_,_,_,_,_,h⟩ := polynomial_dimension r.equations hp hd irr simple
  exact h

end

-- Paper.Core
#print axioms Axial.Data.diagonalize

-- Paper.Algebra
#print axioms Axial.real_act
#print axioms Axial.map_real
#print axioms Axial.map_adj
#print axioms Axial.Data.complete
#print axioms Axial.Data.adjW
#print axioms Axial.Data.Equations.products
#print axioms Axial.Data.Equations.raising
#print axioms Axial.Data.Equations.assoc
#print axioms Axial.Data.Equations.spectral

-- Paper.Spectra
#print axioms Axial.Data.row_norm
#print axioms Axial.Data.column_norm
#print axioms Axial.Data.Spectral.incoming
#print axioms Axial.Data.Spectral.outgoing
#print axioms Axial.Data.Spectral.nonneg
#print axioms Axial.Data.Spectral.bounds
#print axioms Axial.Data.Spectral.source
#print axioms Axial.Data.Spectral.sink
#print axioms Axial.Data.Spectral.associate
#print axioms Axial.Data.Spectral.tied
#print axioms Axial.Data.Spectral.step
#print axioms Axial.Data.Spectral.functional

-- Paper.Basis
#print axioms Axial.Data.eq24
#print axioms Axial.Data.square_coordinate
#print axioms Axial.Data.eq25
#print axioms Axial.Data.G2
#print axioms Axial.Data.Spectral.H1_H2

-- Paper.Weyl
#print axioms Axial.line
#print axioms Axial.Poly.primitive_deriv
#print axioms Axial.Poly.mean_self
#print axioms Axial.Poly.mean_diff
#print axioms Axial.Poly.insertion_deriv
#print axioms Axial.Poly.eq13
#print axioms Axial.Poly.eq14
#print axioms Axial.Poly.axial
#print axioms Axial.Data.specialize_sphere

-- Paper.PolySpec
#print axioms Axial.Poly.diagonal_value
#print axioms Axial.Poly.linear
#print axioms Axial.Poly.matrix_mean
#print axioms Axial.Data.PolynomialModel.spectral

-- Paper.Ordering
#print axioms Axial.Weyl.word_of_length
#print axioms Axial.Weyl.uniform
#print axioms Axial.Weyl.marked_prod
#print axioms Axial.Weyl.marked
#print axioms Axial.Weyl.repeated

-- Paper.Sphere
#print axioms Axial.Weyl.Q_monomial
#print axioms Axial.Weyl.Q_constant
#print axioms Axial.Weyl.Q_power
#print axioms Axial.Weyl.Q_marked
#print axioms Axial.Weyl.Q_multiplier
#print axioms Axial.Weyl.Q_F
#print axioms Axial.Weyl.gradient
#print axioms Axial.Weyl.Q_gradient
#print axioms Axial.Weyl.Rules.specialize
#print axioms Axial.Weyl.Rules.equations
#print axioms Axial.Weyl.eq14

-- Paper.Trapezoid
#print axioms Axial.F1_scaled
#print axioms Axial.F1

-- Paper.Kernel
#print axioms Axial.Poly.mean_attained
#print axioms Axial.Poly.mean_pos
#print axioms Axial.Poly.cont
#print axioms Axial.Poly.weight_cont
#print axioms Axial.Poly.zLambda_deriv
#print axioms Axial.Poly.slope_deriv
#print axioms Axial.Poly.curvature_deriv
#print axioms Axial.Poly.eq35
#print axioms Axial.Poly.trapezoid
#print axioms Axial.Poly.mean_integral
#print axioms Axial.Data.PolynomialModel.increasing
#print axioms Axial.Data.PolynomialModel.eq31
#print axioms Axial.Data.PolynomialModel.edge_square
#print axioms Axial.Data.PolynomialModel.eq36

-- Paper.Signs
#print axioms Axial.Poly.H_coeff
#print axioms Axial.Poly.H_degree
#print axioms Axial.Poly.H_ne
#print axioms Axial.Poly.eq39
#print axioms Axial.Poly.change_zero
#print axioms Axial.Poly.sign_dense
#print axioms Axial.Poly.both_signs
#print axioms Axial.Poly.sign_change
#print axioms Axial.Data.PolynomialModel.edge_change

-- Paper.Paths
#print axioms Axial.Poly.index_le
#print axioms Axial.Poly.max_exists
#print axioms Axial.Poly.max_spec
#print axioms Axial.Poly.max_pos
#print axioms Axial.Data.lowest
#print axioms Axial.Data.PolynomialModel.lowest_source
#print axioms Axial.Data.PolynomialModel.terminal_path
#print axioms Axial.Data.PolynomialModel.step_le
#print axioms Axial.Data.PolynomialModel.G8
#print axioms Axial.Data.PolynomialModel.progress
#print axioms Axial.Data.PolynomialModel.path_count
#print axioms Axial.Data.PolynomialModel.G5

-- Paper.Planck
#print axioms Axial.Poly.terminal_estimate
#print axioms Axial.Poly.final_estimate
#print axioms Axial.Data.PolynomialModel.G6_G7
#print axioms Axial.Data.PolynomialModel.eq40

-- Paper.Irreducible
#print axioms Axial.Data.Irreducible.H6
#print axioms Axial.Data.commute_from_W
#print axioms Axial.Data.Irreducible.constant

-- Paper.Graph
#print axioms Axial.Data.PolynomialModel.rectangle
#print axioms Axial.Data.PolynomialModel.H4
#print axioms Axial.Data.PolynomialModel.H5
#print axioms Axial.Data.PolynomialModel.connected
#print axioms Axial.Data.PolynomialModel.unique_at

-- Paper.Dimension
#print axioms Axial.Data.Spectral.eq25
#print axioms Axial.Data.Simple.eq42
#print axioms Axial.Data.PolynomialModel.path_le
#print axioms Axial.Data.PolynomialModel.consecutive
#print axioms Axial.Data.PolynomialModel.eq43
#print axioms Axial.Data.PolynomialModel.eq44

-- Paper.Inverse
#print axioms Axial.Pole.J1
#print axioms Axial.Pole.inverse_deriv
#print axioms Axial.Pole.eq46
#print axioms Axial.Pole.linear
#print axioms Axial.Data.PoleModel.J2
#print axioms Axial.Data.PoleModel.inverse_diag
#print axioms Axial.Data.PoleModel.spectral

-- Paper.Theta
#print axioms Axial.Pole.theta_car
#print axioms Axial.Pole.theta_out
#print axioms Axial.Pole.J8
#print axioms Axial.Pole.mean_diff
#print axioms Axial.Pole.positive
#print axioms Axial.Pole.J9_J11
#print axioms Axial.Pole.min_pair
#print axioms Axial.diag_roots
#print axioms Axial.Data.PoleModel.J4
#print axioms Axial.Data.PoleModel.J5
#print axioms Axial.Data.PoleModel.gram_match

-- Paper.Parity
#print axioms Axial.Data.PoleModel.peel
#print axioms Axial.Data.PoleModel.paired
#print axioms Axial.Data.PoleModel.even
#print axioms Axial.Data.PoleModel.opposite

-- Paper.Crossing
#print axioms Axial.Data.PoleModel.smallest
#print axioms Axial.Data.PoleModel.J12
#print axioms Axial.Data.PoleModel.J13
#print axioms Axial.Data.PoleModel.crossing

-- Paper.PoleBounds
#print axioms Axial.Pole.J14
#print axioms Axial.Pole.J15
#print axioms Axial.Pole.sum_norms
#print axioms Axial.Pole.radius_estimate
#print axioms Axial.Pole.h_estimate

-- Paper.Classical
#print axioms Axial.Data.PoleModel.bounds
#print axioms Axial.Data.PoleModel.no_zero_base
#print axioms Axial.Data.PoleModel.eq47
#print axioms Axial.Data.PoleModel.eq48
#print axioms Axial.Data.PoleModel.no_classical_limit

-- Paper.Results
#print axioms Axial.Poly.mem_changes
#print axioms Axial.Poly.average_formula
#print axioms Axial.Data.PolynomialModel.eq29
#print axioms Axial.Data.PolynomialModel.eq34
#print axioms Axial.polynomial_sign
#print axioms Axial.polynomial_bounds
#print axioms Axial.polynomial_dimension
#print axioms Axial.polynomial_no_classical_limit
#print axioms Axial.inverse_square
