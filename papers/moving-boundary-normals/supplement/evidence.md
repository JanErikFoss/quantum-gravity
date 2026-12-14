# Moving boundary normals and the Regge Hessian difference

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 2799-2836

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · 7b34014e63ea99dd4ccfd7ddf46ac9be9ec1f2e357c64ca90871ce7028259eec

````text
## 66. Moving coherent normals and the independent area correction

### Result and scope

On all eight §65 geometries the fine minus coarse **length-restricted** Hessian now agrees with the on-shell Regge difference to relative Frobenius error below 1.3 × 10⁻⁹. At (0,−1) the fixed-ray error is 670.172 and the moving-ray error is 2.67 × 10⁻¹⁰. Neither individual Hessian equals the Regge Hessian in this convention. Both have a large common exterior contribution. With independent bulk areas the flat test instead gives a complex coefficient multiplying the rank-one Regge difference. This is a local quadratic calculation, before packet averaging, higher fluctuations, orientation sums and integration cycle weights.

### Constructing the microscopic variation

Each exterior tetrahedron supplies four unit normals, one per face. Differentiate their 4 by 4 Gram matrix G directly from the tetrahedral length Gram matrix using high precision centered differences. This uses the geometry without the target Regge Hessian. Let N collect the three-component unit normals obtained from the original spinors after undoing the target-end dual. With L the pseudoinverse of Nᵀ, a solution of the tangent constraint is

    δN = L δG (I − Nᵀ L/2),     NᵀδN + δNᵀN = δG.

The implementation checks both the base and tangent Gram relations. Add an arbitrary infinitesimal rotation ΩN for an independent frame control. Lift each δn to δz = (δn · σ) z/2 in the horizontal tangent of the normalized spinor z. Reverse the normal variation at dual ends. The real and imaginary coefficients along the dual spinor give a 96 by 19 matrix R for 48 exterior face ends. The two triangulations independently reproduce R in matched frames.

Extend the analytic wedge Hessian with those 96 coordinates. The spinors at boundary ends must stay normalized. In the complex transverse coordinate this adds +iγ to each real diagonal at the left end and −iγ at the right, weighted by the face area. The direct first derivatives in horizontal coordinates vanish. Eliminate only the same gauge-reduced microscopic variables as in §65, retaining all spin and exterior ray columns. Call the resulting negative action Hessian E in area and ray units. Pull it back with

    Y = [ B  ]       F = (i/k) Yᵀ E Y + Σ φ_f Hessian(A_f),     k = γ/2.
        [ R₊ ]

Here B is the area Jacobian and R₊ appends a zero column for the fine interior edge. The area map term uses only the first face phases and area second derivatives from §65. We check the phases against the microscopic carriers. No classical second derivative is inserted into E. The reference phase convention is the local horizontal spinor chart on both triangulations. Changes of boundary phase convention must be applied consistently. Subtract the fine interior-edge Schur term before comparing with the coarse form.

### Controls and a larger matrix identity

At the reference point the individual phase offsets have Frobenius norms about 779.52 on each side. A common change of frame changes each form by about 2642.57 and leaves the error of the difference at 2.63 × 10⁻¹⁰. Rotating only one side spoils the comparison. Scaling the normal derivative by 0.5, 0.9 and 0.99 gives errors 167.54, 6.70 and 0.0670. A 1% overshoot gives the same error as a 1% undershoot.

We also kept the 19 exterior length changes x and 96 boundary ray changes y independent. Let Δ be the resulting 115 by 115 fine minus coarse form after interior edge elimination, D the Regge Hessian difference and Q the ray block of Δ. Across the eight tests,

    (x,y)ᵀ Δ (x,y) ≈ xᵀ D x + (y−Rx)ᵀ Q (y−Rx).

The matrix residual divided by ‖D‖F is below 2 × 10⁻⁹. The mixed block in the compatible coordinates is below 1.3 × 10⁻¹⁰ on the same scale. This checks many more directions than the pullback alone. It explains the quadratic sensitivity to misspecifying the ray tangent. It is numerical evidence on the tested geometries, not a general proof.

### Flat test with independent bulk areas

Now allow the one coarse and five fine internal triangle areas to vary independently. In this test the bulk deficits vanish at the center. The Schur complement therefore needs no linear-source shift. There is no finite bulk packet regulator in this comparison. The result for the moving-ray Hessian difference at γ = 0.0003125 is approximately

    (1.000134235 + 0.001587951 i) D.

The part perpendicular to the Regge direction has relative norm below 5 × 10⁻¹⁰. The enlarged mixed block is now substantial (0.493 relative to ‖D‖F), so the preceding block identity does not extend unchanged to this integral.
````
