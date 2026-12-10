# Fixed width for selected slow labels of the 3+2 cut

For the normalized fixed Lorentzian EPRL split patch, two sublayers of the `3+2` cut now admit fixed normalized width in selected slow directions. Use the partition $A=\{1,2\}$, $B=\{3,4,5\}$. All six cross labels are comparable to the fast scale $k$, all old labels are bounded, and the constants in the cut neighborhood are fixed. Relative and common boosts are unrestricted.

| Selected slow labels | Their allowed scale | Remaining slow labels |
| --- | --- | --- |
| Pair edge $12$ | Up to $c k$ | All three triangle edges of $B$ are $O(k^H)$ for $H<56/225$ |
| Two triangle edges $34,35$ | Both up to $c k$, independently subject to admissibility | $12,45$ are $O(k^H)$ for $H<44/425$ |

Here $c>0$ can be sufficiently small and fixed. The labels up to $ck$ need not obey a power gap from $k$. This includes approaches tending to the exact two-point cut slower than a power in these selected coordinates, and a small fixed-width slab around it. The table is not a claim of independent fixed width for all four slow labels, or of any joint bound when $12$ and a nontrivial triangle edge family both enter the full-width regime.

## Endpoint validity of the local estimates

Use the analytic gains from the [polar slack](SPINFOAM_CUT_POLAR_SLACK_TUBES.md) and [paired triangle](SPINFOAM_CUT_DIAMOND_TRIANGLE_SPARES.md) bounds. The coordinate derivative controlling the slow height at fixed transverse mismatch has error, in units of the slow label,

$$ O(c)+O(k^{(U-p-1)/2}\sqrt{\log k}) $$

when the slow label is at most $c k$, has dyadic rate $U$, and its polar slack has rate $p$. At $U=1$ and a polynomial $p\ge\epsilon>0$ the second term still vanishes, and the first is arbitrarily small with the fixed neighborhood. For floor bins $p\le\epsilon$ use the original height cap and lose at most $\epsilon/2$ in the power. The comparison of slow-to-fast sines using either of the fast legs also extends to rate one. The perturbation from the second fast direction is at most a constant times $c$ times the first slow-to-fast sine plus the fast error $O(k^{-1/2}\sqrt{\log k})$. This is small relative to the resolved sine $k^{(p-U)/2}$ when $p\ge\epsilon$ and $c$ is small. This argument does not assign a spare rotation to an unresolved floor rate. The radial estimates keep the full fixed-spin envelope, as in the earlier proof. [Kamiński](https://arxiv.org/abs/1010.5384)

## Legwise cap rates instead of one global ceiling

The earlier common-ceiling audit gives every fast-pair boost cap the weakest rate $\min(1,2-2H)$ associated with the ceiling of all slow legs. At ceiling one that would discard every cap. Instead use $b_i=\min(1,2-2U_i)$ at the individual slow label of that shared tetrahedron. This bound is weaker than the exact $\min(1,2-U_i-p_i)$ but has only the coordinate break at $1/2$. The bounded and one-short branches and the two triangle spares are unchanged. On the slow-only shared triangle the ray inverse power is at least $\max(h,h/2+\ell)$ for largest and smallest rates $h,\ell$. Use the lower bound $h/2+\ell$ throughout the pair box, and $h$ throughout the spoke box. Both are affine on each ordered cell. Keeping the larger term selectively would require an additional cell split.

At fixed rate order, the minimum spanning tree for the fast differences is affine. Daughter bounds are minima of affine terms, so the upper shell exponent is convex on each chamber split at $U_i=1/2$. Here the parameter domain also has ceilings $H$ and $1$. Its vertices have coordinates in $\{0,H,1/2,1\}$ for $0<H<1/2$. Every actual sequence of admissible slow triangle labels has limiting rates with the largest two equal, since the largest label is at most twice the second largest plus a bounded offset. The audit imposes this closed order equality, not equality of finite dyadic bins. As usual, a negative uniform margin on the closed limiting cells absorbs the approximate bin relations and the small fixed losses. There is no restriction on which fast polar slacks reach a positive rate within these boxes.

## Exact endpoints and what remains

The executable audit gives the worst shell upper estimates

| Box | At $H=0$ | At its ceiling | Nondegenerate endpoint cases checked |
| --- | ---: | ---: | ---: |
| Pair | $-56/25$ | $0$ at $56/225$ | 11,300 |
| Spokes | $-22/25$ | $0$ at $44/425$ | 16,182 |

On the interval from zero to each ceiling, the chamber vertex values are convex in $H$ because coordinates are either fixed or affine in $H$ and the order of distinct grid values is fixed. At zero, coinciding grid values can be identified without changing any bound. Interpolation gives strict negativity below each stated ceiling. Run `julia test_spinfoam_cut_tube_rates.jl` for both endpoint audits and the earlier regressions.

The wider `3+2` sectors still include simultaneous broad motion of the pair edge and the triangle family, as well as three broad triangle edges with a much smaller pair. The `4+1` maximal-rate families are still outside this analysis. In those regions merely replacing the common cap rate by legwise cap rates cannot establish fixed-patch summability. These limitations are on the bound, not evidence of divergence.
