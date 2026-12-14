# Source-sensitive cubic errors and a cutoff exchange

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## source_resolved_spinfoam_cubics.tex lines 1-45

Source file · manuscript/source_resolved_spinfoam_cubics.tex

SHA-256 · 075bf026667e2cde8c53491a7f07e0e71d2de61946ba2702d903ef293931c8f7

````text
\documentclass[11pt]{article}
\usepackage{amsmath,amssymb,booktabs}
\usepackage[hidelinks]{hyperref}
\title{Lattice resonances and the Einstein limit in Lorentzian Regge and spin-foam tree amplitudes}
\author{}
\date{Working draft}

\begin{document}
\maketitle

\begin{abstract}
We compare stationary cubic responses of bare Regge calculus and a microscopic spin-foam saddle on flat Lorentzian slabs. For one oblique momentum triad, a pair of source-driven lattice modes dominates a large bare cubic error. A reference-field residual swap attributes most of the improvement to the microscopic interior operator with its matched boundary force. On a reflected triangulation, the negative-residue partner of a coarse spectral collision moves to the cutoff and can still contribute appreciably to cubic exchange at finite spacing. We follow it into an exactly balanced bare four-point tree with all exchange channels and the contact term. At a second spatial transfer the combined relative error over sixteen locally balanced polarization combinations falls from $8.05\%$ to $2.01\%$ to $0.503\%$ under successive mesh doublings, with similar inverse-square scaling of both tested Ward defects and the isolated cutoff exchange. Resolving this behavior requires high precision in the local vertices as well as in the pole and inverse calculations. The microscopic comparison remains a finite-spacing test of an implemented saddle.
\end{abstract}

\section{Observable and comparison}

Each periodic spatial slice has three Bloch momenta that sum to zero. We resolve two tensor polarizations per momentum and compare the resulting eight complex cubic coefficients as a vector $C$. The relative error is $\|C-C_{\rm E}\|_2/\|C_{\rm E}\|_2$, with $C_{\rm E}$ computed from the finite-duration Einstein solution having the same tensor cap sources. The main benchmark uses covectors $(.57,.36,-.28)$, $(-.33,.49,.41)$ and $(-.24,-.85,-.13)$, and nominal normal-frequency signs $(+,+,-)$. The two fixed caps generally excite both signs. We solve the discrete cap problem in the gauge-fixed length variables and use a common normal-clock representative for the cubic metric readout.

The microscopic model retains a length action, a spin--deficit term, area-plane and area-variance terms, and two wedge contributions. We evaluate these six terms on fields obtained from the auxiliary and length saddle. The comparison is motivated by the large-spin effective action and its numerical tests on Lorentzian triangulations \cite{Qu2026}. The continuum observable is the stationary Einstein cubic on this flat slab. A separate calculation of the Euclidean three-point function and its Regge limit uses a different family of observables \cite{RovelliZhang}.

\section{Resolving the lattice response}

Let $K$ be the bordered bare Regge matrix, $R$ the real diagonal scaling used for congruence equilibration, and $x_0$ the sampled Einstein field with compatible discrete cap values. Write $r=f-Kx_0$ for the residual on the free and gauge rows. For the orthonormal eigenvectors $u_j$ of $RKR$ with eigenvalues $\lambda_j$, the stationary difference is
\begin{equation}
 x-x_0 = R\sum_j u_j\,\frac{u_j^\dagger Rr}{\lambda_j}.
\end{equation}
The cubic change is attributed to these modes by integrating each leg derivative along the straight field path $x(s)=x_0+s(x-x_0)$. The derivative of a trilinear map along this path is quadratic in $s$. Two Gauss points give its exact integral. This attribution retains the phases and mixed terms among the three legs.

At 48 layers the bare error is $9.19$. The two largest cubic contributions come from modes that are also first by driven field norm on their respective legs. The spatial-edge time series peak at signed coordinate frequencies $-18.46$ and $+18.46$. The continuum modes on the same legs have coordinate frequency magnitudes below $3.76$. The mixed term isolated by suppressing the two modal responses is $9.86$ in Einstein-response units. Suppressing just these two contributions from the computed field gives a residual error of $0.273$. This intervention diagnoses the stationary solution. The dynamics used in the main comparison are obtained from the action.

\section{Matched boundary force and operator}

Write the quadratic equations in auxiliary and metric blocks with auxiliary block $A_{aa}$ and cross blocks $A_{am}$ and $A_{ma}$. Eliminating the auxiliary field changes the interior operator and the cap force together. In the units of the Regge operator, their action on an interior reference field obeys
\begin{equation}
 \delta f-\delta K x_0
 =-\frac{A_{ma}A_{aa}^{-1}(r_a-A_{am}x_0)}{i\gamma},
\end{equation}
where $r_a$ is the auxiliary cap load. At 48 layers the two terms on the left are individually much larger than their difference. Their norms in the equilibrated variables are $0.042$--$0.047$. The paired change is $0.14$--$0.40\%$ of either size.

The two bare modes have equilibrated eigenvalues $8.53\,10^{-6}$ and $-9.55\,10^{-6}$. Projecting the microscopic inverse on those same modes gives inverse matrix elements $(5.03+4.12i)10^{-5}$ and $(1.22+8.07i)10^{-5}$. For a fixed sampled Einstein field, applying the microscopic inverse to the bare residual yields a metric cubic error of $0.199$. Applying the bare inverse to the microscopic residual yields $8.66$. The fully matched microscopic metric cubic gives $0.194$. This comparison isolates how the two operators amplify residuals on the common reference field.

\section{Geometry and resolution controls}

The cap duration and continuum data are held fixed while the middle spatial slice moves by a normal displacement $h$. The surrounding half-slabs remain flat and their tetrahedra are assigned from the moved geometry. The continuum cubic computed separately on the two pieces agrees with the undisplaced continuum value within $1.4\,10^{-14}$ on the three points in Table~\ref{tab:retime}. The reference fields and triangulated auxiliary action are likewise used in the local cap charts. Such changes probe the finite-discretization sensitivity relevant to the recovery of continuum symmetry \cite{BahrDittrich,DittrichEmbedding}.

````

## README.md lines 27692-27706

Source file · Quantum gravity research/README.md

SHA-256 · 3855d032ca1d405de132ab7c480a715074ace921a57e3184fba388a91a82a48b

````text
```

### Source-resolved cubic spike at 48 layers

The source-resolved check diagonalizes the equilibrated gauge-fixed bare Regge operator on each of the three legs. It expands the defect of the sampled Einstein field, with the compatible discrete cap data restored, in that eigenbasis. The amplitude of each mode is its projected force divided by its eigenvalue. Integrating the cubic derivative along the straight path from the sampled to the stationary fields attributes their difference to the modes, including interactions between legs. Two Gauss nodes suffice for the quadratic derivative. At the 48-layer spike the reconstructed three fields agree with the direct solves to 2.7e-8 or better, and the modal contributions reproduce the cubic difference to 3.0e-8 in units of the Einstein cubic.

Two modes on different momentum legs dominate the attribution. Each ranks first by the norm of its quadratic source-driven field on its own leg. Their sampled spatial edge profiles peak at coordinate frequencies near −18.5 and +18.5. The corresponding Einstein frequencies have magnitudes below 3.8. Their overlaps with the sampled Einstein spans are 0.363 and 0.159 in the chosen Euclidean edge norm. Removing either modal response while keeping the others reduces the bare error from 919% to 67–68%. Removing both reduces it to 27.3%. The mixed contribution isolated by the two removals is 9.86 times the norm of the Einstein response. The removals act directly on the reconstructed fields as a diagnostic. [Source-resolved spectrum and mode interventions](../output/SPINFOAM_CUBIC_SPECTRUM_CHARACTER.txt)

A selector using only quadratic data identifies the same pair. It checks the largest source-driven mode on each leg and flags it if the frequency peak exceeds twice the largest corresponding Einstein frequency in magnitude. It removes neither mode at 46 or 50 steps, selects two at 47 and 48, and selects one at 49. At 47 and 49 steps the resulting errors are 29.5% and 54.3%, down from 79.7% and 112.6%. At resolution 64 and the original duration it selects no modes. The factor of two is an empirical diagnostic threshold. [Quadratic selector at resolution 48](../output/SPINFOAM_CUBIC_SPECTRUM_QUADRATIC_SCREEN.txt) [Resolution-64 control](../output/SPINFOAM_CUBIC_SPECTRUM_QUADRATIC_SCREEN_64.txt)

The independently assembled microscopic solution on the same geometry largely suppresses the spike. At 47, 48 and 49 steps the full six-term error relative to Einstein is 19.39%, 19.50% and 24.63%. At 48 steps, the metric vertex evaluated on the microscopic stationary fields already gives 19.42% error, and the other five terms change the result by 0.39% of the Einstein norm. Most of the improvement therefore enters through the quadratic solution used as input to the cubic evaluation. [Microscopic duration scan](../output/SPINFOAM_CUBIC_MICROSCOPIC_DURATION.txt)

Eliminating the auxiliary block produces a dressed interior operator and a dressed cap force. Reconstructing the full microscopic metric and gauge solution with the Schur-complement force agrees with the direct solve to within 1.1e-10 on all three legs. The errors of the metric cubic in Einstein units are 9.19 for bare operator and force, 216 for bare operator and dressed force, 2788 for dressed operator and bare force, and 0.194 for the matched microscopic pair. The two unmatched configurations are diagnostics of the dependence on the consistent boundary reduction. The projected inverse susceptibilities of the two bare modes change from 8.53e-6 and −9.55e-6 to (5.03+4.12i)e-5 and (1.22+8.07i)e-5 under the microscopic operator. These are reciprocals of propagator matrix elements projected onto the equilibrated bare modes. [Operator and boundary force swaps](../output/SPINFOAM_CUBIC_SOURCE_SWAP_48.txt)

At 64 layers and the original duration, the bare and matched microscopic errors are 17.62% and 13.96%, respectively. The operator and source swaps still give large excursions, with errors of 3718 and 281 in Einstein units. This indicates a strong dependence on the matched pair even at a resolution where the largest source-driven bare modes lie near zero frequency in the finite window. [Resolution-64 matched-pair control](../output/SPINFOAM_CUBIC_SOURCE_SWAP_64.txt)
````

## README.md lines 27887-27909

Source file · Quantum gravity research/README.md

SHA-256 · d414bb2f6f4a85b503b7cc49e82d06282973051cdad0e029d41335c19f3caa4f

````text
& $julia --startup-file=no --project=vendor/Effective-Spinfoam audit_native_cutoff_exchange.jl 64 128 --bare --ward
& $julia --startup-file=no --project=vendor/Effective-Spinfoam audit_native_cutoff_exchange.jl 64 128 --ward
```

### Exact shell at the reflected cutoff transfer

Keep the two incoming spatial momenta from the exchange test and rotate the outgoing relative momentum by 0.7 radians about their sum in the physical spatial metric. The reference rotation preserves continuum energy. At finite lattice spacing retune only the outgoing radial scale so all four frequencies lie on their own dispersion poles and sum to zero. The bare scale is real. The microscopic calculation allows a complex radial continuation to balance the damped modes, holding the total spatial momentum real and fixed. This checks an analytic four-point amplitude. It does not assign scattering probabilities to four damped modes at finite spacing.

Evaluate the contact and all three exchanges on those four poles. Compare with the independently assembled Einstein tree using the unretuned, balanced continuum geometry and the lattice tensor readouts for the four polarizations. For the Ward comparison replace the first leg by a quadratically null vertex displacement at its own balanced frequency, leaving the other three wave amplitudes and both momentum closures intact. The continuum control on the same momenta gives relative normal and tangential Ward defects of \(1.28\,10^{-12}\) and \(1.74\,10^{-12}\). The de Donder and projected continuum exchanges agree to \(1.28\,10^{-10}\) in this check. [Continuum Ward control](../output/SPINFOAM_REFLECTED_EXACT_CUTOFF_EINSTEIN_WARD.txt)

In the bare calculation, high-precision pole locations and inverses with double-precision vertices gave a mixed-branch discrepancy that grew from 287% to 504% between 1024 and 2048 layers, despite energy closure to machine precision. Rebuilding the metric geometry and local cubic and quartic derivatives in high precision, and retaining that precision through the wave phases and source assembly, changes this conclusion. The table compares absolute Einstein discrepancies divided by the corresponding Einstein amplitude for each exactly balanced branch. Each branch is retuned separately.

| Bare branch | 1024 layers | 2048 layers |
| --- | ---: | ---: |
| (1,1,1,1) | 7.97% | 1.65% |
| (2,2,1,1) | 207.47% | 53.14% |
| (2,2,2,2) | 10.91% | 2.63% |

For the mixed branch the absolute normal Ward defect falls from \(2.85\,10^{-3}\) to \(6.59\,10^{-4}\), and the isolated cutoff exchange norm falls from \(4.99\,10^{-3}\) to \(1.24\,10^{-3}\). Exact pole balance and accurate linear solves alone are insufficient precision checks for the connected response. The end-to-end precision control supports a decreasing discrepancy in this kinematic family, while the mixed branch still has a large finite-spacing error. [Double vertices with precise poles and inverse](../output/SPINFOAM_REFLECTED_EXACT_CUTOFF_BARE_PRECISE.txt) [High-precision bare tree](../output/SPINFOAM_REFLECTED_EXACT_CUTOFF_BARE_BIG_TREE.txt)

The mixed-branch external modes also allow a direct geometry check. Each mode can be moved along the four exact linear vertex-displacement directions toward the continuum edge-integrated polarization at the corresponding spatial momentum and lattice frequency. This moves the edge representative by a relative norm as large as 1.27. After the move, the largest relative edge discrepancy across the four legs is \(1.38\,10^{-5}\), \(3.46\,10^{-6}\) and \(8.65\,10^{-7}\) at 512, 1024 and 2048 layers. The gauge-aligned connected amplitudes have Einstein discrepancies of 108.1%, 91.5% and 25.6%, compared with 705.1%, 207.5% and 53.1% in the original gauge chart. The edge polarizations are already close to the geometric waves modulo linear gauge. A change of representative remains significant for the interacting observable and should be tracked alongside its Ward defect. [External representative comparison](../output/SPINFOAM_REFLECTED_EXACT_CUTOFF_BARE_GAUGE_ALIGN.txt)

At 4096 and 8192 layers the double companion pencil is unnecessary for locating the incoming and outgoing pairs. The continuum frequencies seed the precise local Hermitian solver, and the previously measured cutoff dispersion seeds an independent root refinement for the isolated high-frequency branch. The mixed branch has Einstein discrepancies of 13.36% and 3.34% in the original chart and 6.54% and 1.65% after aligning its linear gauge representatives. The absolute normal Ward defect falls from \(6.59\,10^{-4}\) at 2048 layers to \(1.62\,10^{-4}\) and \(4.02\,10^{-5}\), while the cutoff exchange norm drops from \(1.24\,10^{-3}\) to \(3.08\,10^{-4}\) and \(7.70\,10^{-5}\). This provides an inverse-square check for the bare connected Einstein error, the residual Ward defect and the isolated exchange in the same retuned branch. [Finest bare mixed-branch runs](../output/SPINFOAM_REFLECTED_EXACT_CUTOFF_BARE_FINE_BIG.txt)
````
