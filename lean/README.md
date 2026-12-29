# A Numerical Approach to Quantization · Lean companion

This project proves the six results in the checklist for the axial fuzzy sphere in `2611.19646v1.pdf`. It also derives the matrix equations from Weyl ordering. All matrices have entries in ℂ, all bounds use exact real arithmetic, and the dimension is a variable.

Start with [Paper/Results.lean](Paper/Results.lean) for the main statements. [Check.lean](Check.lean) shows how to use the original Weyl rules directly. [Verification.txt](Verification.txt) records the build, theorem statements, axiom audit and Lean kernel replay.

## Run the checks

The project pins Lean 4.37.1 and Mathlib v4.37.1. With Git and elan available, run these commands in a fresh copy of the project.

```sh
lake exe cache get
sh verify.sh
```

The first command downloads the pinned dependencies and their prebuilt cache. The archive contains the Lean source and Lake manifest. The machine used for verification already had these dependencies cached. The script runs the following checks and rejects a change to the expected axiom reports.

```sh
lake build Paper
lake env lean -DwarningAsError=true Check.lean
LEAN_NUM_THREADS=3 lake env leanchecker --verbose Paper
```

The last command replays the declarations of each project module in the Lean kernel against its imports. It uses the same kernel as Lean. The audit prints the axiom dependencies of all 156 named theorems and lemmas. The only dependencies in the pinned run were `propext`, `Classical.choice` and `Quot.sound`. The project contains no proof placeholders, extra axioms or native decision procedures.

## Reading the hypotheses

All names below are in the namespace `Axial`. The type `Data n` in [Core.lean](Paper/Core.lean) includes n ≥ 2, positive radius `R`, positive parameter `h` and three Hermitian matrices. `Data.Equations` supplies (10), (11) and (15). `S` is the real directional derivative in (12), and `D.W` is (26). Mathlib provides the orthonormal eigenbasis of the Hermitian matrix `D.Z`. The values `D.v i` are indexed by eigenvectors. The permutation `D.order` puts them in increasing order. An edge `D.Edge j i` means that the entry in row i and column j of W in this basis is nonzero.

| Main theorem | Hypotheses beyond the underlying data | Conclusion |
| --- | --- | --- |
| `Weyl.Rules.equations` | (5) and (6) applied to (7) and (8) | The polynomial matrix equations (10), (11), (15) |
| `polynomial_sign` | Polynomial matrix equations, positivity on [−R,R], positive degree, a direct edge | The edge is increasing and its open interval contains a sign change of H |
| `polynomial_bounds` | Polynomial matrix equations, positivity, positive degree | (39) and both bounds in (40), with at least one sign change and degree at least two |
| `polynomial_dimension` | The same assumptions plus irreducibility and a simple Z spectrum | (42)–(44), including every consecutive edge and n ≤ n_H + 1 ≤ d |
| `Data.PoleModel.paired`, `inverse_square` | Invertible Z, (45) with a = λ₀ ≥ 0 and b = λ₋₂ > 0, matrix equations with (12) | Opposite pairs with multiplicity, even n, a > 0, (47) and (48) |
| `polynomial_no_classical_limit`, `Data.PoleModel.no_classical_limit` | Arbitrarily late exact realizations with fixed p and R, or fixed a and b, respectively | The parameter cannot tend to zero, even along an infinite subsequence of realizations |

A sign change means that both strict signs occur in every neighborhood. The proof counts distinct roots strictly in (−R,R) and proves the criterion in `Poly.mem_changes`. The constant polynomial case belongs to the separate discussion around (37). The dimension and lower bounds for nonconstant polynomials use `0 < p.natDegree` explicitly. Irreducibility means the only common invariant complex subspaces are the zero subspace and the whole space. Only the dimension argument requires it and spectral simplicity.

## Guide to the proof

| Checklist and paper | Files in `Paper/` | Key declarations |
| --- | --- | --- |
| (5)–(8), (12) ⇒ (10)–(11), (13)–(15) | [Ordering](Paper/Ordering.lean), [Sphere](Paper/Sphere.lean), [Weyl](Paper/Weyl.lean) | `Weyl.Q`, `Weyl.marked`, `Weyl.gradient`, `Poly.primitive_deriv`, `Poly.eq13`, `Weyl.eq14`, `Weyl.Rules.equations` |
| 1 · (24)–(28), (32)–(33) | [Basis](Paper/Basis.lean), [Algebra](Paper/Algebra.lean), [Spectra](Paper/Spectra.lean) | `Data.eq24`, `Data.eq25`, `Data.Equations.products`, `raising`, `assoc`, `Data.Spectral.associate` |
| 2 · (29)–(36), (F1), (39) | [PolySpec](Paper/PolySpec.lean), [Trapezoid](Paper/Trapezoid.lean), [Kernel](Paper/Kernel.lean), [Signs](Paper/Signs.lean) | `Poly.matrix_mean`, `Poly.average_formula`, `Data.PolynomialModel.eq29`, `eq31`, `eq34`, `F1`, `Poly.eq35`, `eq36`, `Poly.sign_change`, `Poly.eq39` |
| 3 · (38), (G1)–(G8), (40) | [Spectra](Paper/Spectra.lean), [Basis](Paper/Basis.lean), [Paths](Paper/Paths.lean), [Planck](Paper/Planck.lean) | `incoming`, `outgoing`, `Data.G2`, `source`, `sink`, `terminal_path`, `G5`, `G6_G7`, `G8`, `Poly.max_spec`, `eq40` |
| 4 · (H1)–(H6), (41)–(44) | [Basis](Paper/Basis.lean), [Graph](Paper/Graph.lean), [Irreducible](Paper/Irreducible.lean), [Dimension](Paper/Dimension.lean) | `H1_H2`, `step`, `edge_square`, `rectangle`, `H4`, `H5`, `Irreducible.H6`, `connected`, `eq43`, `eq44` |
| 5 · (45)–(46), (J1)–(J11), parity | [Inverse](Paper/Inverse.lean), [Theta](Paper/Theta.lean), [Parity](Paper/Parity.lean) | `Pole.J1`, `Pole.inverse_deriv`, `Pole.eq46`, `J2`, `Pole.theta`, `J4`, `J5`, `gram_match`, `Pole.J8`, `Pole.J9_J11`, `peel`, `paired`, `even` |
| 6 · (J12)–(J15), (47)–(48) | [Crossing](Paper/Crossing.lean), [PoleBounds](Paper/PoleBounds.lean), [Classical](Paper/Classical.lean) | `J12`, `J13`, `crossing`, `Pole.J14`, `Pole.J15`, `no_zero_base`, `eq47`, `eq48`, `no_classical_limit` |

## Proof choices and manuscript notes

* Weyl ordering is the linear extension of the uniform average over all labeled permutations of a monomial. Double counting reduces a monomial with one distinguished letter to an average over its possible positions. The factor in (13) follows by differentiating each matrix power.
* The parity proof uses equality of the characteristic polynomials of WW† and W†W. Removing a pair of **indices** preserves the multiset equality. Choosing the least remaining primitive value at every step implements (J6)–(J11), including repeated eigenvalues and zero singular values.
* The estimates in Appendix J use square factorizations. The proof forces a > 0 from the crossing equation before dividing by a. Equation (47) is a necessary condition for existence. The theorems make no sufficiency claim and perform no numerical fitting.
* On pages 38–39 the sign before the divided difference in (F5) and in the next expression for it should be minus. For endpoints a < b, the corrected expression is `b λ(b) + a λ(a) − (b+a)(Λ(b)−Λ(a))/(b−a)`. This agrees with (34). The proof of `Poly.trapezoid` derives the sign from (F1).
* On page 45 the primitive of z⁻² in Appendix I should be −z⁻¹, including inside the differentiated expression. This gives the positive inverse term in (46) and agrees with (J1).
* On page 44 the phrase “not the lowest” under zero-based increasing order corresponds to j ≠ 0. The connectivity proof uses the minimum directly.

The source PDF was left unchanged. Its SHA-256 digest is `4a3190f5e9844d0056f7d689045c6a6a4549233bb289f991987613eb87d3b1cb`.
