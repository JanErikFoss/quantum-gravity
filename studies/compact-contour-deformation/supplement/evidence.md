# Compact contour deformation after a finite spin sum

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## SPINFOAM_FIXED_BOUNDARY_CONTOUR_METHODS_DRAFT.md lines 5-48

Source file · output/SPINFOAM_FIXED_BOUNDARY_CONTOUR_METHODS_DRAFT.md

SHA-256 · 9e1d64e8a485f545b3a43899fc8e5b10bdd470d658cbe8b544316d195ce0d4ab

````text
We test compact complex contour deformations on three-coordinate integration sections of a Lorentzian EPRL spin foam. A finite four-spin sector is summed before deforming the continuous variables. A polydisk approximation of the spin rates and bounds on positive absolute spin mass exclude zeros of the spin weight throughout the deformation on two boundary geometries. The exact quadratures reduce phase cancellation on both sections. On the independent geometry, refining the two active quadrature orders reduces the relative discrepancy in the straight and deformed complex amplitudes from $4.37\times10^{-3}$ to $2.98\times10^{-5}$ while retaining a phase-magnitude gain of 0.0195. The estimates apply to the specified sector and continuous sections.

## Finite-spin weight and contour

Write the finite-spin factor as $W(z)=\sum_{j\in S}a_j\exp[(j-j_0)\cdot r(z)]$, with nonnegative spin coefficients $a_j$, center labels $j_0$, and complex rates $r$ from the microscopic overlaps. The remaining factors of the local density are denoted by $G$. The variables in $S$ are the four summed twice-spins, and other labels are held fixed. The cuboid parametrization is

\[
z_k(t,\tau)=R_k t_k+i\tau h_k t_k\prod_m (1-t_m^2),\qquad
t\in[-1,1]^3,\quad 0\le\tau\le1.
\]

All boundary points stay fixed. If $G$ and the chosen insertions are holomorphic on a neighborhood of the deformation, integration of their product with $W\,dz_1\wedge dz_2\wedge dz_3$ gives the same continuous amplitude at either end. We evaluate the complex Jacobian in each quadrature. The ratio of complex amplitude modulus to integrated absolute mass can change under the deformation. Analytic continuation of the microscopic wedges and the use of complex contours in Lorentzian spin foams follow earlier work. The calculation here concerns the exact finite spin factor on a local continuous section. [Han and Liu](https://arxiv.org/abs/2104.06902) · [Han et al.](https://doi.org/10.1103/PhysRevD.103.084026)

## Bounds on the logarithm of the spin weight

Choose support radii $s_i\ge\max_{j\in S}|j_i-j_{0,i}|$. For a transverse rate difference from a reference $z_a$ at the same spectator coordinate, let

\[
\epsilon=\sum_i s_i|r_i(z)-r_i(z_a)|,\qquad
\kappa(z_a)=\frac{\sum_{j\in S} a_j |\exp[(j-j_0)\cdot r(z_a)]|}{|W(z_a)|}.
\]

Termwise comparison gives $|W(z)/W(z_a)-1|\le\kappa(z_a)(e^\epsilon-1)$. A bound below one excludes zeros in the corresponding tile. The essential inputs are a uniform rate remainder on a three-variable complex polydisk and a uniform condition bound on each one-variable reference corridor. Fourier coefficient extraction and Cauchy estimates supply the rate remainder. The numerator of the condition number is a positive partition sum whose logarithm is convex in any real rate. This permits interpolation between exact positive mass evaluations. The denominator is bounded using the modulus of the fitted weight and its analytic error envelope. The rate difference carries one error allowance at each endpoint.

The $v=0.005$ contour needs six references for the bound used here. Its maximum bound on $|W(z)/W(z_a)-1|$ is 0.972882. The independent $v=0.002$ contour uses one reference and has the corresponding bound 0.944915. The nonzero region contains the full straight-to-bent homotopy. Scaling the imaginary coordinates to zero retracts the homotopy onto the real box. Integrating $dW/W$ along a real segment from the origin and then along a vertical segment constructs a consistent branch. The same construction works on a sufficiently small neighborhood by compactness. [Six-reference audit](SPINFOAM_ENDPOINT_SECOND_GEOMETRY_JOINT_WEIGHT_NONZERO_0.005.txt) · [Single-reference audit](SPINFOAM_ENDPOINT_P12_CONDITIONAL_JOINT_WEIGHT_NONZERO_0.002.txt)

## Observable agreement and phase improvement

Relative discrepancies below compare the straight and deformed calculations. The covariance is the connected boost covariance with the complex normalized amplitude. The signed combination on v=0.005 combines the raw integrals before forming normalized observables.

| Geometry | Rule with exact spin weights | Straight phase magnitude | Deformed phase magnitude | Relative amplitude discrepancy | Relative covariance discrepancy |
| --- | --- | ---: | ---: | ---: | ---: |
| 0.002 | Weighted (3,3,8) | 0.97225830 | 0.99250720 | 4.37e-3 | 1.02e-3 |
| 0.002 | Weighted (5,5,8) | 0.97333698 | 0.99287013 | 2.98e-5 | 1.35e-5 |
| 0.005 | Weighted (6,6,6) | 0.95057475 | 0.98691639 | 1.16e-4 | 1.92e-4 |
| 0.005 | Signed combination of three weighted rules | 0.95057049 | 0.98679284 | 7.37e-6 | 2.49e-5 |

The straight and deformed calculations on v=0.002 also change separately when the rule is refined. The relative changes in amplitude are 1.07e-3 and 3.26e-3. Their residual agreement at the finer rule and the small shift in the phase gain are distinct numerical checks. [Exact v=0.002 refinement](SPINFOAM_ENDPOINT_P12_QUADRATURE_CONVERGENCE_0.002.txt) · [Exact v=0.005 signed combination](SPINFOAM_ENDPOINT_SECOND_GEOMETRY_WIDE_FIBER_CORRECTION_EXACT_0.005.txt)

## Scope and remaining checks

The analytic truncation and perturbation estimates use high-working-precision arithmetic. A rounding audit with outward enclosures would strengthen their numerical certification. The quadrature errors above are measured through comparisons between finite rules. A further exact rule or independent error enclosure would help separate the remaining quadrature error from the contour and observable tests. The larger spin sums, the complement of these continuous sections, and the dependence on triangulation refinement remain separate physical tests.

The research journal contains the commands, checkpoint provenance, and systems for reproducing the exact nodes and audits. [Reproduction](SPINFOAM_ENDPOINT_HOLOMORPHIC_CONTINUATION.md#reproduction)
````
