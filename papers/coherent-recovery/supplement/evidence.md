# Coherent recovery across two overlapping Pachner moves

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 55-123

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · 2dd2d4db83d785a0cec044e825ef2dc011752fdff68f5be3a6de13cea0e96037

````text
## 5. Boundary distinguishability through both Pachner moves

Use the uniform spin-half exterior of the rational fixture and split its twelve tetrahedra into six on each wing. The two input rays on the vertex-10 wing are the normalized first derivatives of its coherent-intertwiner product along the flat-compatible and mismatch profiles in section 4. Local overlap phase alignment and projection off the background ray remove the phase-derivative component. Both inputs use the same fixed exterior SU(2) channel basis and have mutual overlap 0.52824. The difference between the geometric directions belongs to the preparation. At spin one-half the two input rays carry shape data and have identical triangle labels.

For each complex, coherently sum allowed internal histories with the same physical doubled-spin cap J and virtual shell S. Contract the input into the boundary tensor to obtain a ray on the vertex-9 wing and normalize each output separately. The trace distance between these output rays is the maximum possible normalized signal difference divided by two for an observable with spectrum in [-1,1]. At each cutoff calibrate the coarse-optimal detector and a diagonal channel-label detector on the coarse pair, then hold those two detector operators in the same exterior basis throughout the moves.

| (J, S) | Best detector, coarse / middle / final | Held coarse-optimal detector, middle / final | Held diagonal detector, middle / final |
|---|---|---|---|
| (2, 1) | .55725 / .65966 / .81388 | .23132 / .12933 | .07815 / .06284 |
| (3, 2) | .55725 / .66188 / .82103 | .22146 / .12208 | .03614 / .07210 |
| (4, 3) | .55710 / .66950 / .82490 | .21431 / .11775 | .03380 / .07488 |

At (4, 3), the original two-dimensional coarse output span retains only .250 and .175 of the two final normalized rays' squared norms. The growth of the optimal signal excludes recovering the pair by a common unitary basis change or overall scalar. The angle between normalized rays is arcsin of their trace distance. By the triangle inequality in that angle, any common unitary leaves at least one coarse-to-final ray at trace distance .1884 or greater. The unnormalized transfer strengths also shift, with a ratio between the two inputs of 1.585 on the coarse complex and 1.076 on the final complex. Such strengths are norms of the regulated amplitudes. Absolute probabilities would require an operationally normalized physical map.

The scale-independent part of the operator learned on the isolated patch still predicts the two normalized outputs on the overlap well. At (4, 3) the frozen coefficients give per-input trace-distance errors .00424 and .00399, with transfer-strength errors of -3.81% and -3.55%. The gain-transport variant gives larger ray errors of .00755 and .00779 and smaller strength errors of -1.80% and -2.16%. These measurements concern two probes in one fixture at finite cutoffs. A continuum refinement comparison would also need a transport prescription for the preparations and their detectors, and control over the cutoff dependence of the physical state inner product.
### Shared area label

Both wings meet at triangle (1,2,6). Choose it using the largest relative area derivative along the mismatch among triangles on the cut. In addition to the original sector use a sector in which that triangle carries spin 3/2. Prepare each tangent ray with equal input amplitude in the two sectors. Within each sector derive the coherent intertwiners from the same exterior shapes as before. Coherently sum histories inside each sector. Consider the full direct-sum pure state, dephasing across the one shared label, and recording that label alone.

| (J, S) | Full contrast, coarse / middle / final | Dephased contrast, coarse / middle / final | Final area-label contrast |
|---|---|---|---|
| (2, 1) | .56374 / .66824 / .86868 | .55944 / .66369 / .84456 | .00295 |
| (3, 2) | .56453 / .67170 / .87608 | .55967 / .66644 / .85197 | .00312 |
| (4, 3) | .56489 / .67965 / .88035 | .55968 / .67423 / .85617 | .00339 |

At (4, 3), the output weight of the raised sector changes from about .006 for either preparation on the coarse complex to .183–.187 on the final complex. The difference of the two weights stays small. The dephased contrast is accessible to observables that act separately within the two spin sectors. The full pure-state distance assumes access to observables that can mix those sectors. The one-label preparation lacks the area correlations and orientation phases of a semiclassical geometric packet.

Halving the central derivative step changes the pair of uniform input rays by 6.3e-9 in Frobenius norm. At (4, 3) the independent radial benchmark changes the final uniform trace distance by 1.03e-9 and the held-detector contrast by 1.91e-9. Recomputing all stages and both sectors with the wider radial rule changes the final dephased distance by less than 9.0e-10 on either geometry.
### Cutoff and geometry controls

Increasing the physical cap from (J,S)=(2,1) to (3,1) changes the final uniform distance by .00041. Increasing the virtual shell to (2,2) changes it by .00742. Both controls retain the opposing trends of the held and optimal detectors. This isolates the two cutoff changes near the smallest run. It gives no tail bounds for larger spins.

On the second rational geometry the same pair of derivatives comes from its own flat background. The optimal uniform distance goes .76878 / .90225 / .98876 across the three stages. The coarse detector gives .76878 / .33791 / .16977. In the two-sector test the final full and dephased contrasts are .99467 and .98385, whereas the area label alone gives .00073. The radial check includes both geometries. The tensor, sector phases and detector calibration still use the conventions of this audit.

### Test of an output-only refinement channel

Trace distance contracts under a deterministic quantum channel. On either geometry a channel receiving only the normalized coarse output would therefore fail to reproduce the normalized final pair. One option is a channel that postselects. Let c and f be the absolute input and target overlaps of the pure coarse and final pairs, with c>f. Choose phases making both overlaps real, and denote their Gram matrices by Gc and Gf. A coherent equal-success filter with success probability p requires Gc - p Gf to be positive semidefinite. The antisymmetric eigenvalue gives p <= (1-c)/(1-f). The bound is attainable for two rays by taking a common failure state. Other choices of the output phases cannot raise it because the modulus of the off-diagonal Gram difference is then at least c-pf. At (4,3) the maximum common success probabilities are .390 on the reference geometry and .424 on the sibling. These are bounds for a proposed map between conditional outputs. The foam itself supplies unnormalized amplitudes and has no physical probability assignment in this calculation. [Chefles and Barnett](https://arxiv.org/abs/quant-ph/9808018)

This combines two literatures into a test for coarse-graining proposals. Carry the physical preparation, the detector and any degrees of freedom needed by the filter to the next cut. Verify their transport on an independent geometry and compare the joint probabilities including failure. The output-only issue is distinct from the construction of consistent boundary Hilbert spaces under coupled bulk and boundary refinement, for which changing boundary resolution and embedding maps matter. [Bruno, Colafranceschi, Mele and Rovelli](https://arxiv.org/abs/2603.16999)
## 6. The rank of the missing boundary information

Test whether a single operation on the coarse output recovers the refined amplitude for a whole linear space of preparations. Denote coarse, intermediate and final boundary matrices by C, M and F. A linear recovery satisfying K C = F on the chosen input space exists precisely when F annihilates the kernel of C. The minimum-norm extension is K = F C^+, where + denotes the Moore–Penrose inverse. When a rank obstruction exists, the error F times the projector onto the kernel of C cannot be reduced by any choice of K. When the factorization exists, scaling K to operator norm one gives a successful Kraus branch. Its worst success probability on the normalized supported inputs is the squared ratio of the smallest supported singular value to the largest. These probabilities describe the proposed filters using the kinematic norm, with no assignment of absolute spin-foam probabilities.

The two-state span admits such a filter for every complex superposition. At (4,3) its worst success probability is .272 on the reference geometry and .282 on the sibling. Independently scaling the two successive filters to norm one gives .987 and .902 of the best direct filter's success probability, respectively, for every input on each span. The separate pair-specific equal-success bounds in section 5 concern the two rays alone and can change their relative amplitudes. Here one common scalar applies to all unnormalized amplitudes, so the relative phases and weights of every superposition are fixed.

Expand the input space to the background and its six local intertwiner tangents. Each exterior right tetrahedron has a two-dimensional spin-half intertwiner space and supplies one independent complex line perpendicular to its background ray. Their one-tetrahedron excitations are orthogonal. The finite-difference Jacobian across all nineteen exterior squared lengths spans those six complex lines on both geometries, with relative component outside the background-plus-tangent space below 1.6e-9. This is the complex span of geometric derivatives of fixed-spin coherent boundary rays.

The exact coarse separator runs through two tetrahedra, each with three spin-half faces and the shared bulk triangle. That triangle can have spin 1/2 or 3/2, giving 2 or 1 intertwiner channels per tetrahedron. The direct sum therefore has dimension at most 2²+1²=5 for any physical or virtual cutoff. At (4,3), the computed map saturates that dimension. Explicit contraction of the two half-foam matrices agrees with the full native tensor within 1.6e-16 relative Frobenius error on the reference and asymmetric controls. Exposing the complete coherent seam before its left contraction still leaves the same two tangent directions invisible.

| Input space, reference (4,3) | Coarse rank | Intermediate rank | Final rank | Final rank on the coarse kernel |
|---|---:|---:|---:|---:|
| Two preparations | 2 | 2 | 2 | 0 |
| Background and shape tangents | 5 | 7 | 7 | 2 |
| Full fixed-spin exterior | 5 | 40 | 64 | 59 |

On the tangent space, the portion of the final map on the coarse kernel has .497 of the Frobenius norm of the entire restricted final map. Its operator norm is .828 of the full restricted operator norm. Create two preparations proportional to u+v and u-v, with u the best transmitted coarse direction and v a dark input visible to F. They are orthogonal and give the same coarse ray and coarse norm. Their final trace distance is .9834. Because the inputs to any subsequent output-only operation are identical, even a heralded operation with nonzero success cannot reproduce both refined rays. Wider radial integration, raising J from 4 to 6, and raising S from 3 to 4 keep the tangent collision above .9832. The sibling embedding changes the geometric preparation span and gives .9836. The two embeddings have the same orientation signs, so their uniform fixed-label tensors are identical in this implementation.

### Recovering the tangent information

Take Z to be an orthonormal basis of the coarse kernel in the preparation span. Pick the retained amplitudes by the leading left singular vectors of M Z, using C and M alone. Keep their amplitudes coherently alongside C. On the tangent space, adding one amplitude leaves one missing rank and adding two closes the kernel obstruction. The resulting filter reproduces the full final tangent map up to one scalar. With equal Frobenius normalization of C and M, its worst filter success on the reference fixture is about 8.2e-5. This exposes a conditioning problem even where coherent recovery exists. On the full input space, all 35 new intermediate directions still miss 24 final directions at (4,3). A minimal register for the tangent sector therefore cannot be taken as a full boundary prescription.

If the coherence between the coarse and auxiliary amplitudes is removed, two normalized tangent inputs have identical full dephased records while their final trace distance is .921 on the reference geometry and .857 on the sibling. The asymmetric exterior changes the spin of an outgoing face from 1/2 to 3/2, changing the native tensors and output dimensions. It retains the ranks 5 and 7 on the tangent space, with a coarse collision of final trace distance .920 and a dephased-register collision of distance .438.

The same two amplitudes give an injective encoding separately on the held sibling tangent space, when the decoding map is allowed to depend on the background. A decoder fitted on one background and frozen gives relative Frobenius errors of 1.706 and 1.856 in the two transfer directions. Even allowing one best-fit complex scalar leaves respective errors of .994 and .991. A common linear decoder over both backgrounds must act on the complex span of both spaces. This joint span has dimension 14. The fixed two-amplitude record has rank seven on it. Nine intermediate amplitudes selected from the joint coarse kernel recover its full final map, and a record with fewer than nine amplitudes cannot do so, because the final map has rank 14. This is a direct warning against assuming that the two missing directions define a universal two-component record.

The construction uses the decorated-network idea of storing interface data and selects amplitudes by an operational test of which directions the coarse map has lost. A complete test would need to identify which tangent combinations belong to a common physical boundary Hilbert space at higher spins, with their norm defined by gluing. In particular the rank result does not identify the two lost directions with the two continuum graviton polarizations. [Dittrich, Mizera and Steinhaus](https://arxiv.org/abs/1409.2407)
## 7. A common reflected completion and increasing the exterior spin

Attach the same reflected cap to both the coarse and final region. For an unreflected boundary matrix A and cap H, the glued amplitude is HA and the induced positive quadratic form on the original output is the adjoint of H times H. The three cap choices are the conjugate transposes of the coarse, intermediate and final native matrices. The intermediate cap is built without the final target. The cap and the initial region have independent internal spin histories. Each common-cap comparison preserves the native exterior basis and uses one cap for both histories. It supplies finite reflected norms. A physical inner product would require a regulator-independent gluing prescription, such as a controlled limit of the appropriate rigging map. [Operator spin-foam gluing](https://arxiv.org/abs/1010.4787) · [Boundary Hilbert spaces and evolution operators](https://arxiv.org/abs/1209.4539)
````

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 124–146

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · e33787dcc3c0386968b078e1551b4a4b87c63a178db434f13b32a97df1ee8f37

````text

| Common cap at spin 1/2, reference (4,3) | Coarse rank | Final rank | Final rank on coarse kernel | Final contrast of a fixed coarse collision |
|---|---:|---:|---:|---:|
| None | 5 | 7 | 2 | .984 |
| Coarse | 5 | 5 | 2 | .048 |
| Intermediate | 5 | 7 | 2 | .746 |
| Final | 5 | 7 | 2 | .938 |

A coarse cap can make the **total** ranks equal by filtering the final outputs, while leaving a detectable response on the two input directions invisible to the coarse operator. It gives two different kernels of the same dimension. At the second embedding the contrasts with coarse, intermediate and final caps are .099, .565 and .940 for a fixed collision prepared on that embedding. The individual collision depends on the phase choice in a degenerate dark subspace. The kernel response and its singular values avoid that ambiguity.

For a separator spin check, sum spin 1/2 and 3/2 on triangle (1,2,9), adjacent to two tetrahedra of the glued interface and to no tetrahedron of the exterior on either end. This is a coherent two-label internal face sum with one factor 2j+1 for the new internal face in the existing weight convention. All other shared labels stay fixed. A comparison retains the return amplitudes in two orthogonal record sectors. For coherent partial gluing the ranks are 5 and 7 with the intermediate and final caps, while the coarse cap has ranks 5 and 5. Both coarse kernel directions remain detectable in every case. Retaining the face label raises the coarse-cap final rank to seven, with a smallest-to-largest final singular value of .00280. Wider radial integration changes the relative norm of the final response on the coarse kernel by less than 3.3e-9 across these tests.

### Repeated gluing and conditioning

For fixed shared labels, compose additional pairs of the intermediate cap and its reflected partner. After the first cap the remaining layers apply HH* to the returned amplitude, with H the conjugate transpose of the intermediate tensor. A common scalar rescales the amplitudes together between layers. At spin 1/2, from one to twelve cap counts, the relative norm of F on the coarse kernel goes from .344 to .104, and its component outside the coarse output range goes from .319 to 2.22e-5. The fixed refined contrast goes from .746 to .051. Both dark directions remain visible by the relative singular-value criterion. Stabilizing a dominant vacuum amplitude under these powers would not establish stabilization of all geometric directions.

At uniform spin 1 the same seven-dimensional preparation span has coarse rank seven. The exact rank-five obstruction was specific to the smaller separator. With three spin-one faces on each separator tetrahedron, the multiplicities of the shared triangle spins 0, 1, 2, 3 are 1, 3, 2, 1. The two-tetrahedron capacity rises from five to fifteen before applying the physical cap. For (2,1), which keeps the first two labels, the hypothetical common-scale recovery filter still has worst probability 1.08e-5 after one intermediate cap and 3.93e-13 after twelve. The numerical rank is seven throughout. These probabilities use the kinematic norm on the returned amplitudes and a unit-norm filter. They do not fix the physical probability of reaching the shared cap.

### Shape-projected gluing at larger boundary spins

At each exterior tetrahedron keep its coherent background ray and the orthogonal complex tangent to the four-valent coherent-intertwiner ray. The local derivative has one complex shape direction at the tested spins. The resulting tensor-product projection is applied directly to the open tetrahedron indices before high-dimensional contraction. Coherent histories and native dimensions are left intact on internal tetrahedra. For the spin-one control this agrees with projecting the full native tensor afterward to 7.3e-16 relative error in all three complexes. For larger spins this reduces a much larger boundary matrix to 64 by 64. The cap is sewn in this same projected space, so its quadratic form is a different norm from the full unprojected cap. [Freidel, Krasnov and Livine on the quantum tetrahedron](https://arxiv.org/abs/0905.3627)

For the area-based sequence, scale the geometric triangle areas of the sibling embedding and take the nearest parity- and polygon-admissible assignments returned by the stencil. The relative errors in the doubled-spin proxy for area are 12.1%, 5.4% and 4.4% at scales 8, 16 and 24. At scale 24 the labels reach spin 7. The uncompressed fixed-label boundary matrix would have 72,900 rows and 94,080 columns in that calculation. They retain the same geometric shape generators. Higher spins make the coarse tangent map injective in these tests, but the coarse map can have an extremely weak direction. For example under the projected final cap the spin-3/2 run has coarse weakest-to-strongest amplitude ratio 9.33e-4 and a theoretical worst filter probability 2.15e-7. At scale 8 and (4,2), a fixed pair has coarse contrast .043 and fine contrast .576, with worst filter probability 1.08e-4. At scale 16 and (6,0), the respective values are .040 and .296, with worst probability 1.36e-4. At scale 24 and (8,0), the fixed contrasts are .013 and .305 and the worst filter probability is 6.75e-7 under the projected final cap. These results concern finite caps and a fixed-spin shape subspace. They do not establish a large-spin scaling law.
````
