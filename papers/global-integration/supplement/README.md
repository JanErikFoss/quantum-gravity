# Reproducing the exterior expansion checks

This supplement accompanies *Curved Regge response and degenerate refinement in Lorentzian EPRL spin foams*. The derivations and Julia sources come from research commit `011d7cd5f4c33bdea5a53adc5ee72401ff0ccf99`, under `Quantum gravity research/experiments/113-bulk-tensors`. This identifier belongs to the separate research repository. No access to it is needed for the nine checks below.

## What the checks cover

Run from this directory with Julia 1.12.3 and its standard libraries. The files here are the local checks and their dependencies. The `--local-only` switch excludes recursive replay of earlier studies in the research archive.

```sh
cd julia
julia --startup-file=no --threads=1 -O1 --check-bounds=yes unrestricted_trace_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes null_threshold_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes geometry_reach_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes boost_reach_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes edge_trace_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes exterior_tail_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes relative_tail_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes projected_radial_check.jl --local-only
julia --startup-file=no --threads=1 -O1 --check-bounds=yes positive_tail_check.jl --local-only
```

| Check | Expected passes | Diagnostic |
| --- | ---: | --- |
| [Exterior trace](julia/unrestricted_trace_check.jl) | 53 | Orientation pairing, normalization and a packet model |
| [Null threshold](julia/null_threshold_check.jl) | 579 + 38 | Endpoint separation and a cancellation example |
| [Geometry](julia/geometry_reach_check.jl) | 69 | Both gauges give 186259 + 915211 i |
| [Boost](julia/boost_reach_check.jl) | 4,072 | Both gauges give 228228 + 541173 i |
| [Compact edge](julia/edge_trace_check.jl) | 11,809 | Polarity recombination, threshold and dyadic gain |
| [High shells](julia/exterior_tail_check.jl) | 13,301 | Displaced centers, signed folds and power counts |
| [Relative collars](julia/relative_tail_check.jl) | 12,625 | Angular strips and displacement bounds |
| [Projected radius](julia/projected_radial_check.jl) | 1,076 | Derivative tests and counterexamples |
| [Positive shells](julia/positive_tail_check.jl) | 996 | Strip integrals, mixed kernel and a moving amplitude |

The nine local suites produced 44,618 passing assertions in total. Many are parameter sweeps of the same identity.

These are local identities, examples and algebraic rank tests. They neither evaluate the full spin sum numerically nor validate uniform asymptotic bounds. No precomputed run files are required.

## Reading the estimates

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

The earlier momentum-selected calculation in R1489 is not itself an estimate in the full exterior norm. Likewise the modified width in R1497 is an intermediate device. The manuscript treats the identification with the original preparation as a separate hypothesis.

## Supporting arguments by dependency

* Check the parity extension in [R883](notes/LATTICE_SIGNS.md.txt), the algebraic field in [R1424](notes/COUPLED_PERIOD.md.txt), and the signed measure in [R1495](notes/SINGLETON.md.txt) and [R1496](notes/ODD_PERIOD.md.txt).
* For the compact law read [R1427](notes/EDGE_INTERFERENCE.md.txt), [R1428](notes/EDGE_SUM.md.txt), [R1434](notes/COUPLED_ENDPOINT.md.txt), [R1550](notes/ORIENTATION_PAIR.md.txt) and [R1563](notes/PASSIVE_STRIPS.md.txt). The large-radius determinant calculation in [R1473](notes/EDGE_MASS.md.txt) concerns the extracted coefficient only.
* For shell coverage see [R1474](notes/HOMOGENEOUS_SUPPORT.md.txt), [R1475](notes/PROJECTED_REGGE.md.txt) and [R1487](notes/MISSING_CYCLE.md.txt). Compare [R1477](notes/REGULAR_SHELL.md.txt), [R1482](notes/DOUBLE_SHELL.md.txt), [R1483](notes/POSITIVE_SHELL.md.txt) and [R1565](notes/SLIDE_MEASURE.md.txt) for the different stationary charts. The change to the exterior norm uses [R1570](notes/EXTERIOR_RECOVERY.md.txt).

## Typesetting

From the supplement directory, run `tectonic --outdir .. latex/curved-regge-response-and-degenerate-refinement-in-lorentzian-eprl-spin-foams.tex` with Tectonic 0.15.0. The diagram uses native LaTeX picture commands.
