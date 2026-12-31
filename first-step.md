# The exceptional first step at the band center

Farzad Jafarihonar

A signed Fourier multiplier that contracts by a factor sufficient for later stages can be too large for the same estimate at initialization. The obstruction is explicit on an even cubic grid. This note gives a uniform substitute under a small second-moment hypothesis.

## Free resolvent on the torus

Write $`\langle\cdot\rangle`$ for normalized average on the momentum grid of the even torus of side $`L`$. Set

```math
e(k)=-2\sum_{j=1}^{3}\cos k_{j},\qquad
 r(k)=(e(k)-A-iy)^{-1},\qquad y > 0.
```

Fix $`q > 0`$ with $`\rho=q\langle |r|^{2}\rangle\le1`$. For any grid shift $`\xi`$, let $`r'(k)=r(k+\xi)`$ and put

```math
b=q\langle rr'\rangle,\qquad
 f=q\langle r\overline{r'}\rangle,\qquad
 \epsilon=|q\langle r^{2}\rangle|.
```

The substitution $`k\mapsto-k-\xi`$ interchanges $`r`$ and $`r'`$, so $`f`$ is real. For the translation-invariant inverse $`G`$ with symbol $`r`$, the Fourier multiplier of the matrix with entries $`qG_{ij}^{2}`$ is $`b`$, by convolution and evenness. We study its transformed value $`b/(4-3b)`$. This is the solution at $`x=\log 4`$ of the scalar evolution $`B'=B^{2}-B`$, $`B(0)=b`$.

If $`|b|\le1/3`$, the triangle inequality gives $`|b/(4-3b)|\le1/9`$. At $`A=0`$, take $`\xi=(\pi,\pi,\pi)`$. Then $`r'=-\overline{r}`$. In particular, when $`\rho=1`$, the initial value is $`-1`$ and the endpoint is exactly $`-1/7`$. Thus the $`1/9`$ bound fails at this first step.

## A uniform estimate at the first step

Set $`a=\Re b`$ and $`R=|b|`$. Cauchy–Schwarz gives $`R\le\rho`$. Positivity of the imaginary parts gives $`a\le f`$. For $`X=\Re(e^{i\theta}r)`$ and its translate $`X'`$,

```math
|f+\Re(e^{2i\theta}b)|=2q|\langle XX'\rangle|
 \le 2q\langle X^{2}\rangle \le 1+\epsilon.
```

Maximize over the angle to obtain $`f+R\le1+\epsilon`$. Consequently

```math
R^{2}+\frac{3}{2}a\le(1+\epsilon)^{2}.
```

For $`a\le0`$ this follows from $`R\le1`$. For $`a > 0`$, use $`a\le R\le1+\epsilon-a`$ and $`a\le(1+\epsilon)/2`$. Substituting the upper bound on $`R`$ leaves the nonpositive term $`a(a-1/2-2\epsilon)`$.

Now $`D=|4-3b|^{2}=16-24a+9R^{2}\ge1`$. Rearrangement gives

```math
25R^{2}\le D+32\epsilon+16\epsilon^{2},\qquad
 \left|\frac{b}{4-3b}\right|
 \le\frac{\sqrt{1+32\epsilon+16\epsilon^{2}}}5.
```

In particular the bound is below $`0.21`$ when $`\epsilon\le10^{-3}`$. If the goal is a signed norm below $`1/4`$ before resetting the evolution, this leaves a margin of $`0.04`$ for subsequent perturbations in operator norm.

[CenterEndpoint.lean](CenterEndpoint.lean) checks the scalar inequalities from the bounds on $`a,R,f,\epsilon`$, including the numerical margin and the obstruction at $`b=-1`$. Proving small $`\epsilon`$ uniformly in a chosen scaling regime and controlling random changes before a reset are separate requirements.
