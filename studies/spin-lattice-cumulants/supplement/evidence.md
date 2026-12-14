# Charge spacing and fourth cumulants on translation-closed spin rings

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## SPINFOAM_TRANSLATION_CLOSED_CARRIER.md lines 1-31

Source file · output/SPINFOAM_TRANSLATION_CLOSED_CARRIER.md

SHA-256 · 6ac88207aa56188be199c0d6b1f91bc5f02ada26da6306247138f56400af342b

````text
# Translation-closed spin carriers on small rings

The earlier two-profile carrier produced an all-same-momentum fourth derivative because the carrier did not preserve the full ring translation. This check uses integer charts in which a translation by one site is an exact, invertible transformation of the **allowed spin labels**, including their parity and polygon constraints. The initial and final spin labels remain fixed in this four-source test. The middle spin is summed coherently.

## Exact symmetry and a controlled coarse wave chart

On eight sites, the primitive-frequency carrier is the integer antiperiodic lattice `[I₄; −I₄]`. Its four independent real coordinates per face span `m=±1, ±3`. On twelve sites, the four integer seed values propagate by the cyclotomic recurrence `x[t+4]=x[t+2]−x[t]`, giving `m=±1, ±5`. The initial coordinate block is the identity in both charts, so each contains the full integer lattice in that Fourier sector. Translation is implemented by an integer matrix of order eight or twelve. For both rings, an exact test checks that translation permutes all admissibility walls and preserves the parity lattice. This is stronger than averaging the two-profile result over translations after the calculation.

The old continuum-centered pole contours do not reliably recover the two tensor directions on these coarse grids. The replacement reads the stable native transfer pencil, resolves the rank in the two tensor readouts, and checks the eigenvectors directly against the native stencil. This defines a reproducible **coarse, TT-visible source chart**, not a claim that the heavily damped coarse poles are continuum gravitons. The weakly damped and strongly damped branches are not conflated with a continuum extrapolation. Temporal reanchoring of the right source matters in this chart because growth of a damped mode under extrapolation can be large. The targeted calculations anchor each source at its own end of the slab.

The closed ring uses both genuine independently solved momentum signs for the two external sources. Translation rotates the source columns by their `+m` and `−m` characters. The native quadratic precision commutes with the integer translation to numerical precision, while the spin walls and parity are invariant exactly. Four positive-momentum insertions have a nontrivial character and therefore zero connected response on the complete, translation-preserving sum. Two positive and two negative insertions are allowed. The synthetic four-coordinate control has exact cancellation in the first case and a known nonzero result in the second.

## Limits of the primitive-lattice calculation

On the eight-site ring, the unscaled charge lattice was already too large for the exact positivity-box enumeration at the first admissible backgrounds tested. Short energy-sphere pilots also encountered the node limit with a small stride. Such partial sums do not estimate a physical quartet. In the large-spin primitive-lattice calculation a separate Poisson and admissibility-tail method bounds the possible fourth derivative from the holomorphic partition ratio. A small zero-source partition error does not alone bound a fourth derivative, so the source-ball penalty is included explicitly.

An additional test uses an odd charge stride on **every** seed coordinate. This restriction leaves every translation symmetry intact and preserves the mod-two parity constraints. The stride is chosen only from the energy of the shortest nonzero admissible label, not by fitting the fourth derivative. It alters the carrier spacing and is not an estimate for the unrestricted spin sum. It tests whether a momentum-balanced finite-spin term is compatible with exact translation symmetry in the same native quadratic construction. Per-side source normalization can use the energy metric, so comparisons are not dominated by the relative extrapolation of the damped incident poles. It is not a physical probability normalization.

## Resolved translation-preserving fourth response

At `J=100000`, choose the nearest odd stride that puts the first admissible shell at energy 40 in each ring. The eight-site stride is 3887 and its first energy is `40.018`. The twelve-site stride is 2715 and its first energy is `39.979`. With each incident pair anchored at its own cap and energy-normalized, the balanced fourth singular values at the top of the respective energy-104 runs are `1.29503e-10` and `2.46860e-11`. Their entire omitted-moment norm bounds are `3.50e-15` and `2.36e-14`. The same-sign runs give `1.7e-24` and `2.5e-24` before imposing the exact momentum selection rule. The numbers demonstrate nonzero balance-compatible coupling in these coarse, symmetry-preserving **strided** carriers, not a refinement limit. The strided labels move together under spatial translation and are never filtered by which source they couple to.

The physical momentum labels in this calculation remain exact even though the coarse pole frequencies are not close to the continuum. For the two rings, the computed source characters are respectively `e^(±iπ/4)` and `e^(±iπ/6)`, with precision and character residuals near floating-point roundoff. The two branches propagating from the right may be strongly damped. The older reference at the left endpoint would multiply the inferred right source by a large exponential. This is why the locally anchored source metrics, and not the large raw derivatives in that old chart, are used in the recorded comparison.

## Primitive-spacing comparison by Poisson summation

The dense primitive lattice is evaluated differently. For parity basis `B`, precision `A` and source drive `d`, put `C=(BᵀAB)⁻¹`. On the unrestricted parity lattice, Poisson summation replaces the sum by a Gaussian prefactor times a theta function with reciprocal precision `4π² C` and reciprocal source `−2π i C Bᵀ d`. The direct Gaussian prefactor has vanishing connected fourth derivative. All non-Gaussian contributions for unrestricted quadratic weights come from the reciprocal theta function. A one-coordinate complex test agrees with a direct primal fourth-moment computation. On both primitive small rings at `J=100000` the only reciprocal integer vector below energy 92 is zero. A log-domain uniform source-ball estimate is necessary to quantify the beyond-precision reciprocal tail, rather than interpreting floating-point zero as an exact zero.

The true admissible lattice is not unrestricted. A separate bound for the omitted polygon and positivity walls controls the difference of the two log partition functions. This uses the triangle inequality on a common complex source ball and Cauchy differentiation to bound the four-source matrix. It does not assign a sign or amplitude to the wall term. Where that bound is loose, absence of a primitive finite-spin vertex has not been proved. The earlier strided signal and the primitive reciprocal bound are about different spacing regimes and cannot be identified with one another.

At `J=100000`, the balanced unrestricted log bounds are below `−296656` and `−149961` for the eight- and twelve-site rings. Including the walls leaves upper bounds of `2.13e-8` and `3.16e-4` in the energy-normalized source chart. These bounds are too loose to separate the physical primitive sum from the much smaller strided signal at this spin. At `J=200000`, the same primitive-lattice bounds tighten to `3.14e-15` and `3.64e-16`. The deliberately spaced charges at that same `J` yield largest balanced singular values of `1.31252e-10` and `2.43590e-11`, with omitted-moment bounds of `3.55e-15` and `2.32e-14` respectively. The energy-source chart is invariant under a common rescaling of the seed lattice, because the drive scales linearly and the precision quadratically. The separation exceeds 40,000 on both rings at fixed background and source normalization. This is a charge-spacing effect, not an overall normalization difference.
````
