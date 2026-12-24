# A. The chordal distance and the measure dS — `Defs`, `Chordal`
Notation: `N(z) = √(1+|z|²)`, `c(z,w) = coh z w = (1 + z w̄)/(N(z)N(w))`, `d(z,w) = |z-w|/(N(z)N(w))`.

**Algebra.** `conj_coh`, `coh_self`: direct (`1 + z z̄ = N(z)²`).
`norm_coh_sq`: `|1+z w̄|² + |z-w|² = (1+|z|²)(1+|w|²)` (expand; both sides are `1+|z|²+|w|²+|z|²|w|²`, the cross terms `±2 Re z w̄` cancel). So `d² ≤ 1` and `|c| ≤ 1`.
`norm_coh_sub_mul`: `(1+z w̄)(1+|u|²) - (1+z ū)(1+u w̄) = |u|² + z w̄ - z ū - u w̄ = (z-u)(w̄-ū)`; divide by `N(z)N(w)N(u)²`. **Equality**, no constant.
`chord_triangle`: `(z-w)(1+|u|²) = (z-u)(1+ū w) - (w-u)(1+ū z)`, so `d(z,w) ≤ d(z,u)|c(w,u)| + d(w,u)|c(z,u)| ≤ d(z,u)+d(u,w)`.
`norm_one_sub_triangle_le`: the previous equality gives `c(x,y)c(y,w) = c(x,w) - e`, `|e| = d(x,y)d(y,w)`. Hence `c(x,y)c(y,w)c(w,x) = |c(x,w)|² - e c(w,x)` and
`|1 - …| ≤ d(x,w)² + d(x,y)d(y,w) ≤ d(x,w)² + d(x,y)(d(x,y)+d(x,w)) ≤ 2(d(x,y)²+d(x,w)²)` (`ab ≤ (a²+b²)/2`).
Continuity: quotients of continuous functions, denominators positive.

**Rotations** (p. 376). `T(z) = (az+b)/(-b̄z+ā)`, `|a|²+|b|²=1`. `T(z)-T(w) = (z-w)/((-b̄z+ā)(-b̄w+ā))` (determinant 1) and `1+|T z|² = (1+|z|²)/|-b̄z+ā|²`; so `chord_mobius`.
`measurePreserving_mobius`: `T` is injective on `U = {-b̄z+ā ≠ 0}` with inverse of the same type (`a ↦ ā`, `b ↦ -b`), the complement of `U` has at most one point (null set), `T'(z) = (-b̄z+ā)^{-2}`, real Jacobian `|T'|² = |-b̄z+ā|^{-4}`. Change of variables (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`) on `U`:
`∫_{T(U)} g dS = ∫_U g(Tz) |T'|² / (π(1+|Tz|²)²) dm = ∫_U g(Tz) dS(z)`. `T(U)` is the complement of at most one point. (In Lean `T` has the value `0` at the pole; irrelevant.) Measurability: rational function.
`exists_mobius_eq_zero`: `a = 1/N(w)`, `b = -w/N(w)`.
`lintegral_comp_chord`: `T` with `T(w)=0`: for a.e. `z`, `d(z,w) = d(Tz, 0)`, and `T` preserves `dS`. This is the argument of the paper.

**Integrals.** `lintegral_comp_chord_sq`: by the invariance take `w=0`; `d(z,0)² = |z|²/(1+|z|²)`. Polar coordinates (`Complex.lintegral_comp_polarCoord_symm` or the formula for radial functions): `∫ φ(r²/(1+r²)) 2r/(1+r²)² dr`, and `t = r²/(1+r²)`, `dt = 2r/(1+r²)² dr` maps `(0,∞)` to `(0,1)`.
`φ=1`: probability. `φ = 1_{t<ρ²}`: `sphereMeasure_chordDisc` (`ρ ≤ 1`). `φ = (1-t)^a`: `1/(a+1)`; `φ = (1-t)^a t`: `1/(a+1) - 1/(a+2)`. For the Bochner integrals: continuous bounded functions, `integral_eq_lintegral_of_nonneg_ae`.
MR3831027 (`BetaEnsembles/Sphere/Stereographic.lean`) has the measure as `planarArea` and the moments, by another way.
