# Estimates for diffusion in the three-dimensional Gaussian Anderson model

**Farzad Jafarihonar** · Åbo Akademi University

This repository contains partial results on [OpenPhysics-Bench Problem 51](https://openrsi.foundation/openrsi-physics/tasks/frontier-anderson-diffusion/). They do not prove long-time diffusion.

## Linear upper bound at every disorder strength

For every fixed $`g > 0`$ and every bounded Lipschitz function $`\phi`$, the [analytical proof](linear-upper-bound.md) gives

```math
\mathbb{E}\sum_{x}|x|^{2}\,|\langle\delta_{x},e^{-iTH}\phi(H)\delta_{0}\rangle|^{2}\le C(g,\phi)\,T
\qquad (T\ge2).
```

The Problem 51 page reports the weaker bound $`CT\exp(B\sqrt{\log 2T})`$. The result gives no lower bound and is consistent with localization. [Resonance.lean](Resonance.lean) and [Endgame.lean](Endgame.lean) check selected deterministic steps. The full theorem is not formalized. The numerical checks run with `node check.js` and `node resonance-check.js`.

## Local spectral mass

On the cubic lattice take $`H=-\mathrm{Adj}+\mathrm{diag}(v)`$ with independent $`v_{x}\sim N(0,g^{2})`$. Let $`\mu_{0}`$ be the spectral measure at the origin. For any interval $`I`$ containing an open subinterval of $`(-6,6)`$, the [analytical proof](spectral-mass.md) gives

```math
\sup_{0 < g\le g_{\ast}}\mathbb{E}[\mu_{0}(I)^{-p}] < \infty
\qquad (0 < p < 1/2,\ 0 < g_{\ast} < \infty).
```

The proof isolates a shortest lattice path, controls a resolvent cofactor by averaging off the path, and uses the first of a sequence of disjoint cubes with small potential. It also gives a small-mass tail bound with an exponentially small prefactor at weak disorder. This controls the random normalization of a smooth energy-filtered packet. Bounds on its motion still require transport estimates.

## Finite estimates and their role

| Note | Result | Scope of the Lean proof |
| --- | --- | --- |
| [Adaptive sampling](sampling.md) | An exact replacement law preserves the physical sample and its unseen tail. A one-site counterexample explains why a rare rejection can still carry substantial spectral mass. | Finite probability identities, comparison of adaptive events and the covariance of a Gaussian split |
| [Graph and row estimates](graph-estimates.md) | A bound on the fourth moment of the harmonic trace and variance estimates for masked resolvent rows | Finite weighted graphs and complex matrices under the stated hypotheses |
| [First step at the band center](first-step.md) | A nested Fourier mode gives $`1/7`$ in modulus and rules out the later $`1/9`$ bound at initialization. A uniform substitute gives $`1/5+O(\epsilon)`$. | The scalar bound and the counterexample once the Fourier inputs are specified |

[TraceFlow.lean](TraceFlow.lean) and [Absorbing.lean](Absorbing.lean) give auxiliary calculations for eliminating variables, summing drift inequalities and charging exceptional events. The [spectral-mass proof](spectral-mass.md) is in ordinary mathematical prose.

## What remains open

A full proof would need to control the stopped stochastic evolution through repeated repairs, maintain the inverse bounds when physical damping is introduced, and pass from finite volumes to the infinite lattice. In particular, a bound on a sum of squared noise coefficients at a fixed state does not guarantee that the required hypotheses hold at every later state. No diffusion coefficient, limiting heat kernel or benchmark score is claimed.

## Checking the Lean files

Use Lean 4.19.0 and Mathlib v4.19.0. With Lean's toolchain manager installed, run the following from the repository root.

```sh
lake update
lake exe cache get
lake build
```

For an individual file, run `lake env lean GraphTrace.lean`. The eleven Lean files are independent. Each includes `#print axioms` for selected conclusions. No external data or benchmark package is needed.

## Context and attribution

This work used AI assistance in developing the mathematical arguments, drafting the notes and implementing the Lean proofs. It draws on the September 2026 [weak-disorder Anderson model manuscript](https://github.com/openai/math/tree/main/preprints/Absolutely-Continuous-Spectrum-for-Weak-Disorder-Anderson-Models-in-Dimensions-at-Least-Three-September-23-2026) and the Gaussian exploration and repair ideas in [Barez and Long](https://hexagonmath.org/2612.00538v1). The investigation also consulted December 2026 work by [Yang and Yin](https://yangf75.github.io/3D-Anderson-delocalization.html), [Gao](https://arxiv.org/abs/2612.44282), [Fu and Wang](https://hexagonmath.org/2612.03607v1) and [Goel](https://hexagonmath.org/2612.03662v1). For earlier Gaussian transport estimates see [Black, Drogin and Hernández](https://arxiv.org/abs/2506.06468).

This is post-freeze research. No claim of source-cutoff eligibility or priority is made.

## Licensing

Copyright © 2026 Farzad Jafarihonar. The mathematical notes and prose are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean and build files are licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
