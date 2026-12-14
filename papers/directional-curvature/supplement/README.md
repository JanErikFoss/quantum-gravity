# Directional curvature · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Numerical checks

| Calculation | Result |
| --- | --- |
| Divide the predicted error by the fitted scalar error for each unique shape and γ | All 16 ratios below one. Maximum 0.631011. Largest error in units of the Regge norm 0.0102284 |
| Divide the off-axis residual magnitude by the independently rebuilt magnitude | 0.0675252 in the selected direction |

Four shapes crossed with four Immirzi parameters yield sixteen correlated comparisons on one triangulation. A subsequent quadratic predictor used the same shapes after inspection and additional training Hessians. Its worst reported error of 0.003110 is exploratory.

[Additional shapes](data/EXTERNAL_SHAPES.txt) · [Off-axis reconstruction](data/CURVED_OFFAXIS.txt)

## Julia sources for curved geometries

- [test_external_shapes.jl](julia/test_external_shapes.jl)
- [test_curved_offaxis.jl](julia/test_curved_offaxis.jl)
- [test_action_transport.jl](julia/test_action_transport.jl)

[Supporting Julia files](support.zip) · [Shared dependencies and environment](../../../shared/README.md)

These files document selected calculations. The research excerpts retain the original commands and filenames where available. Some runs require external packages, saved states or additional inputs.
