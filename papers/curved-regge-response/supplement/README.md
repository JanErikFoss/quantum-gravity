# Reproducing the computational checks

[Article with proof appendices](../curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf) · [Appendix sources](latex/proofs-and-dependencies.tex)

Revision 5 keeps the seven-page article and all ten proof appendices in one PDF. The guide on page 9 and the PDF bookmarks link to the estimates. The public preprint is [alphaXiv v5](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev5). The reader needs no private data, notebook, research register or saved run. The computational checks test specific identities, counterexamples and normalization conventions. They cannot establish uniformity in the spin scale.

## How to review the proof

| Question | Reading path |
| --- | --- |
| Which array is being integrated? | S1 specifies incidence, coherent directions, phase calibration and pairing. S2 bounds a positive moment before the regulator is removed. |
| Why does the full exterior norm see the signed list? | S3 treats the old folds, the original integration cycle and the open cut. |
| Where does the leading order come from? | S4 extracts the angular crossing and sums the remaining integer. The final vertex limit in Theorem S4.10 uses the local integrability estimate of Section S6.2. Check the sign under reversal, the vertex estimate and uniformity as one ratio tends to zero. |
| Can a shell escaping with the scale change the answer? | Theorem S5.2 recovers the moving metric to bound the integral before the limit. Theorem S6.2 integrates the absolute residue after the limit. |
| Can the curved branch cancel? | S7 determines the square root and averages the transform at fixed feedback. S8 proves real rank on the physical section. S9 constructs a common geometric patch. Lemma S9.3 bounds near cancellation uniformly over a compact positive T-interval, first in source coordinates and then in exterior squared lengths. Theorem S6.2 fixes the same integral for all T. Check the mass and the bare coefficient before applying the bound to the physical amplitude. |
| How can the observer tell flat and curved solutions apart? | Section 5, Eq. (10) gives the probability of passing the curvature test. Proposition S9.4 uses the independent diagonals in Proposition S3.3 to control recovery of the lengths even when sign choices tie. The test uses the measured pair of lengths and momenta. The proof alone uses a nearest branch assignment. Several curved solutions can pass. |
| What if only some measurements are kept? | Proposition S9.5 proves Eqs. (11) and (12). Check the bound from S6 and the common normalization of the total and passing densities. Their convergence in the integral of the absolute difference controls the optimum uniformly over retained shares. The proof fixes T, the prepared window and the packet transform. Remark S9.6 checks the conditional normalization on an example. |
| Which historical tests still matter? | S10 records the controls, separates earlier sampling assumptions and explains the relationship to prior work. Neither a fifteen-column diagnostic nor a successful sample is used to prove the ten-real-direction theorem. |

## Versions

The [published PDF and sources for revision 5](https://github.com/JanErikFoss/quantum-gravity/tree/d04bcb1a6b3939215642c79401c16329474ba012/papers/curved-regge-response) are fixed at papers commit `d04bcb1a6b3939215642c79401c16329474ba012`. The alphaXiv and GitHub PDF downloads have SHA-256 `51616a3ab2c7b7390a016517523f86113c4b17ad9abfdd5a7857cefa277e7cde`. The [supplement linked on page 8](https://github.com/JanErikFoss/quantum-gravity/tree/2099ad731ab8f557d121d9aa429ca362a6d188dc/papers/global-integration/supplement) uses the folder name at the time of that commit.

The exact [Julia tree](julia/) in the paper is fixed at papers commit `6b08260548d13d0f36e834588f0d3cdb84ca2640`. To compare it to the committed sources after the folder rename, run the following from the repository root. An unchanged tree produces no output.

~~~sh
git diff --exit-code 6b08260548d13d0f36e834588f0d3cdb84ca2640:papers/global-integration/supplement/julia HEAD:papers/curved-regge-response/supplement/julia
~~~

The [published PDF and sources for revision 4](https://github.com/JanErikFoss/quantum-gravity/tree/7fb935de51dcdce7e771525876ff85c0529053ad/papers/global-integration) are fixed at papers commit `7fb935de51dcdce7e771525876ff85c0529053ad`. Revision 5 proves a quantitative bound on near cancellation, derives the curvature test in Eq. (10), bounds its stability in Eq. (11) and obtains the exact minimum for length-based selection in Eq. (12). The signed cell momentum check concerns the input predictions. The selection argument is analytical. The v4 Julia tree remains available at `351acea5383057eb9e7684b094addcba1bfd99c9`. The SHA-256 digest of the published v4 PDF is `08c3dfd19e66ccd1fd425904473122b1e5e554e4924aa069fee3677d529e0fff`.

The published v3 source is papers commit `630ce594c6381f8baf0a0fdd3192548378502e51`. The analytical synthesis is R1993 at research commit `586d826860e49bc209c85d580201ece0efdd73cb`, with underlying derivations at `7fd3abe6d50d35a7e896c73dbf6b3c647d0d543b`. The compact-interval estimate in Lemma S9.3 adapts R1795 at research commit `2ec9e9508f802404053e010062f0ca87a91bb4e2`. It restores the positive mass and the unrefined coefficient on a smaller open patch using the R1993 identification. The two-atom example in Section 4 illustrates the obstruction in R1697. The research revisions document provenance only. All arguments needed here are in the PDF.

The first thirteen controls and the optional historical notes derive from research commit `011d7cd5f4c33bdea5a53adc5ee72401ff0ccf99`. The rational split certificate in `geometry_reach_check.jl` checks the 99 Gram polynomials in the local example for Lemma S9.1, reproduced in S10. The normalization regression in `unrestricted_trace_check.jl` now runs alongside the signed momenta control, adapted from `exterior_test_check.jl` at research commit `76b5fda9e9930f34a985484803cc74557723cddc`. The ten further controls cover the angular and scale estimates. The shared vertex tests run inside the weak-spoke check. The projective-pole control compares the connection forms by exact arithmetic.

## What the checks cover

Use Julia 1.12.3 and its standard libraries. Run the following in a POSIX shell from the supplement directory. In PowerShell replace the export line with `$env:OPENBLAS_NUM_THREADS='1'`. The files here are the local checks and their dependencies. The `--local-only` switch excludes recursive replay of earlier studies in the research archive.

```sh
cd julia
export OPENBLAS_NUM_THREADS=1
julia --startup-file=no --threads=1 -O1 --check-bounds=yes unrestricted_trace_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes null_threshold_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes geometry_reach_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes boost_reach_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes edge_trace_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes exterior_tail_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes relative_tail_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes projected_radial_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes positive_tail_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes singleton_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes odd_period_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes edge_mass_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes exterior_recovery_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes held_vertex_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes comparable_vertex_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes weak_spoke_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes intermediate_cut_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes held_shell_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes held_angles_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes positive_matching_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes real_edge_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes edge_displacement_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes projective_pole_check.jl --local-only
```

| Check | Expected passes | Diagnostic |
| --- | ---: | --- |
| [Exterior trace](julia/unrestricted_trace_check.jl) | 62 + 43 | Orientation pairing, normalization by symbol, a packet model and signed cell momenta |
| [Null threshold](julia/null_threshold_check.jl) | 579 + 38 | Endpoint separation and a cancellation example |
| [Geometry](julia/geometry_reach_check.jl) | 69 + 5 | Both gauges give 186259 + 915211 i. Exact signs for the local split in S9.1 |
| [Boost](julia/boost_reach_check.jl) | 4,072 | Both gauges give 228228 + 541173 i |
| [Compact edge](julia/edge_trace_check.jl) | 11,809 | Polarity recombination, threshold and dyadic gain |
| [High shells](julia/exterior_tail_check.jl) | 13,301 | Displaced centers, signed folds and power counts |
| [Relative collars](julia/relative_tail_check.jl) | 12,625 | Angular strips and displacement bounds |
| [Projected radius](julia/projected_radial_check.jl) | 1,076 | Derivative tests and counterexamples |
| [Positive shells](julia/positive_tail_check.jl) | 996 | Strip integrals, mixed kernel and a moving amplitude |
| [Isolated scalar](julia/singleton_check.jl) | 3,738 | Boost independence and support of the scalar in a line model |
| [Odd period](julia/odd_period_check.jl) | 289 | The two historical determinants are 626510 + 868592 i and 121307 + 388561 i |
| [Residue tail](julia/edge_mass_check.jl) | 151 | Ray and quotient tests including 47 shared checks |
| [Exterior recovery](julia/exterior_recovery_check.jl) | 2,936 | Polynomial reproduction, boundary derivatives and character controls |
| [held vertex](julia/held_vertex_check.jl) | 3,153 | Single large spoke and vertex symmetries |
| [comparable vertex](julia/comparable_vertex_check.jl) | 7,992 | Comparable spokes and angular constraints |
| [weak spoke](julia/weak_spoke_check.jl) | 2,538 | Shared vertices and separated scales |
| [intermediate cut](julia/intermediate_cut_check.jl) | 2,884 | Intermediate integer on an annulus |
| [held shell](julia/held_shell_check.jl) | 457 | Moving shell with one small spin |
| [held angles](julia/held_angles_check.jl) | 759 | Angular loss on the held edge |
| [positive matching](julia/positive_matching_check.jl) | 3,856 | Matching equations and null contacts |
| [real edge](julia/real_edge_check.jl) | 504 | Real edge phase and residue |
| [edge displacement](julia/edge_displacement_check.jl) | 588 | Response to an edge displacement |
| [projective pole](julia/projective_pole_check.jl) | 324 | Exact projective connection at a pole |

The 23 local invocations produced 74,844 passing assertions in total. Many are parameter sweeps of the same identity.

The 43 additional tests use 384-bit `BigFloat` arithmetic. At three signed openings near a cell collapse, they compare all ten predicted momentum components with centered differences of the action, check reversal and mixed derivatives, and test the cubic scaling of the action along the chosen path. These controls do not establish global length recovery or the probability in Eq. (10).

These are local identities, examples and algebraic rank tests. They neither evaluate the full spin sum numerically nor validate uniform asymptotic bounds. No precomputed run files are required.

## Typesetting

From the supplement directory with Tectonic 0.15.0, compile the article once. Its LaTeX source includes all ten appendices.

```sh
tectonic --outdir .. latex/curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.tex
```

<details>
<summary>Optional historical derivations and provenance</summary>


The [selected notes](notes/) are verbatim UTF-8 source snapshots with a final .txt extension to preserve the original formulas, relative archive references and historical qualifications. R numbers are stable research identifiers. References inside the snapshots can point to earlier archive studies outside this selection. The table links the relevant included files. The archive is not a self-contained proof of every input to this draft.

| Question | Derivations to inspect |
| --- | --- |
| What complex and character are used? | [R1391](notes/CORE_CHAIN.md.txt), [R1393](notes/VACUUM_FILLING.md.txt), [R1394](notes/LENGTH_SEPARATION.md.txt), [R1395](notes/CRITICAL_FOLD.md.txt) |
| How do the regular solution and folds compete? | [R1396](notes/CURVED_RETURN.md.txt), [R1398](notes/FOLD_COMPETITION.md.txt), [R1399](notes/EXTERIOR_TEST.md.txt) |
| What determines the signed density? | [R1456](notes/EDGE_BOUNDARY.md.txt), [R1489](notes/UNRESTRICTED_RESPONSE.md.txt), [R1491](notes/FIVE_SHAPE_UPDATE.md.txt) |
| Why might the vacuum coefficient survive? | [R1497](notes/NULL_THRESHOLD.md.txt), [R1499](notes/GEOMETRY_REACH.md.txt), [R1534](notes/BOOST_REACH.md.txt). Check independence of the relative phases from the exterior at fixed parent and real rank after lifting the modular calculation. |
| How do the three logarithmic orders arise? | [R1553](notes/STRICT_TRACE.md.txt), [R1558](notes/PLACEMENT_TRACE.md.txt), [R1567](notes/PLANE_TRACE.md.txt), [R1569](notes/EDGE_TRACE.md.txt). Check the signed old comparison at folds and shrinking faces. |
| Which estimates precede the unrestricted limit? | [R1410](notes/FREE_CORE.md.txt), [R1571](notes/EXTERIOR_TAIL.md.txt), [R1572](notes/RELATIVE_TAIL.md.txt), [R1573](notes/PROJECTED_RADIAL.md.txt), [R1574](notes/POSITIVE_TAIL.md.txt). Check translated widths, angular uniformity, projected exceptions and integration order. |
| How are limits combined? | [R1575](notes/UNRESTRICTED_TRACE.md.txt). Check that the same exterior patch works for the compact law, shell estimates and rank assumptions. |

The earlier momentum-selected calculation in R1489 is not itself an estimate in the full exterior norm. Likewise the modified width in R1497 is an intermediate device. The revision derives the cut and feedback for the original preparation in S7. The historical notes retain the qualifications of the earlier calculations.

### Historical arguments by dependency

* Check the parity extension in [R883](notes/LATTICE_SIGNS.md.txt), the algebraic field in [R1424](notes/COUPLED_PERIOD.md.txt), and the signed measure in [R1495](notes/SINGLETON.md.txt) and [R1496](notes/ODD_PERIOD.md.txt).
* For the compact law read [R1427](notes/EDGE_INTERFERENCE.md.txt), [R1428](notes/EDGE_SUM.md.txt), [R1434](notes/COUPLED_ENDPOINT.md.txt), [R1550](notes/ORIENTATION_PAIR.md.txt) and [R1563](notes/PASSIVE_STRIPS.md.txt). The large-radius determinant calculation in [R1473](notes/EDGE_MASS.md.txt) concerns the extracted coefficient only.
* For shell coverage see [R1474](notes/HOMOGENEOUS_SUPPORT.md.txt), [R1475](notes/PROJECTED_REGGE.md.txt) and [R1487](notes/MISSING_CYCLE.md.txt). Compare [R1477](notes/REGULAR_SHELL.md.txt), [R1482](notes/DOUBLE_SHELL.md.txt), [R1483](notes/POSITIVE_SHELL.md.txt) and [R1565](notes/SLIDE_MEASURE.md.txt) for the different stationary charts. The change to the exterior norm uses [R1570](notes/EXTERIOR_RECOVERY.md.txt).

</details>
