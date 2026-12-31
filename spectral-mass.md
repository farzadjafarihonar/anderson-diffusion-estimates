# Negative moments of local spectral mass for the Gaussian Anderson model

Farzad Jafarihonar

A local estimate for the spectral measure controls the random denominator in a normalized wave packet. Sections 1–4 give the proof. Section 5 separates the unconditional localization of the initial packet from a conditional implication for its later motion. Section 6 compares the full site measures. These arguments are analytical. The Lean files in this repository address other parts of the problem.

## 1. Statement

On $`\ell^{2}(\mathbb{Z}^{3})`$ take $`H=-\mathrm{Adj}+\mathrm{diag}(v)`$ with independent real $`N(0,g^{2})`$ variables. Write $`\mu_{x}`$ for the spectral probability measure of $`\delta_{x}`$. If $`I`$ is a fixed interval containing a nonempty open subinterval of $`(-6,6)`$, then for every finite $`g_{\ast} > 0`$ and $`0 < p < 1/2`$,

```math
\sup_{0 < g\le g_{\ast}} \mathbb{E}[\mu_{0}(I)^{-p}] < \infty. \qquad (1)
```

In fact there are $`m_{\ast},c,C > 0`$ depending on the interval, $`p`$ and $`g_{\ast}`$ such that for $`0 < t < m_{\ast}`$,

```math
\mathbb{P}(\mu_{0}(I) < t)\le C e^{-c/g^{2}}t^{p}. \qquad (2)
```

The same estimates with adjusted constants hold for $`M=\|\phi(H)\delta_{0}\|^{2}`$ whenever $`\phi`$ is bounded Borel and bounded away from zero in modulus on such an interval. This includes every nonzero continuous filter with compact support in the open band. There is no assumption of a density for a sample spectral measure.

We average the ratio of imaginary parts in one site variable, keeping the imaginary part at that site as the weight. A tube around a shortest path and a determinant estimate control the remaining matrix element ratio at every positive imaginary height.

## 2. A ratio estimate at one fixed energy

Fix $`y\ne0`$, $`k=|y|_{1}`$, $`z=E+ih`$ with $`|E|\le 7`$ and $`0 < h\le1`$, and $`G=(H-z)^{-1}`$. All restricted Hamiltonians below are compressions obtained by deleting sites and the edges incident to them. They are self-adjoint on the domain of the restricted real diagonal since hopping is bounded. Constants in this section are uniform in $`h,E`$ and the path, with possible dependence on $`g_{\ast}`$ and the moment exponent.

Put $`\gamma=G_{y0}/G_{yy}`$. We claim that for $`0 < u < 1`$,

```math
\mathbb{E}|\gamma|^{-u}\le [C(1+g^{-1})]^{C(k+1)}. \qquad (3)
```

### 2.1. Exterior determinants

For any deleted-domain resolvent $`R`$ at $`z`$ and a deterministic list $`J`$ of $`j`$ distinct remaining sites,

```math
\mathbb{E} |\det R_{J,J}|^{u} \le (C_{u} g^{-u})^{j}. \qquad (4)
```

Remove the first site $`i`$ and use the resolvent block inverse. The determinant equals $`R_{ii}`$ times the corresponding minor on the shorter list of the resolvent **with $`i`$ deleted**. The second factor no longer involves $`v_{i}`$. Conditional on all other sites, $`R_{ii}=1/(v_{i}-\zeta)`$ with $`\mathrm{Im}\zeta > 0`$. The inverse-power integral is bounded by $`C_{u} g^{-u}`$, by scaling to a standard Gaussian and integrating the singularity of $`|t|^{-u}`$ over $`[-1,1]`$. Iterate. Only the minors and removed blocks are finite.

Take $`S=R_{\Gamma,\Gamma}`$ on a set of $`l`$ exterior sites. Every minor of $`S`$, including a nonprincipal one, has modulus at most $`|\det(1-iS)|`$. Indeed

```math
(1-iS)^{\ast}(1-iS)=1+S^{\ast}S+2\mathrm{Im} S\succeq 1+S^{\ast}S .
```

Determinant monotonicity on positive matrices and Cauchy–Binet applied to the vertical concatenation of the identity and $`S`$ give the assertion. Expanding $`\det(1-iS)`$ in principal minors, using subadditivity of the $`u`$-th power and (4), gives

```math
\mathbb{E}|\det(1-iS)|^{u}\le (1+C_{u} g^{-u})^{l}. \qquad (5)
```

This step is for a compression of the exterior resolvent itself. The self-energy need not have the same single-site elimination property.

### 2.2. The tube and its distinguished coefficient

Fix a shortest nearest-neighbor path $`P`$ from $`0`$ to $`y`$. Take $`B`$ to be the path together with all its nearest neighbors, and take $`\Gamma`$ to be the exterior neighbors of $`B`$. Both cardinalities are at most $`C(k+1)`$. Write $`X=H_{B,\Gamma}`$, let $`S`$ be the preceding compression for the resolvent of $`H_{B^{c}}`$, and form

```math
K=H_{B}-z-X S X^{\ast} .
```

Thus $`G_{B,B}=K^{-1}`$. The matrix $`X`$ vanishes on the path rows. The path has no chord since it is shortest. For $`D=B\setminus\{y\}`$, Cramer's rule gives

```math
|\gamma|=|Q|/|\det K_{D,D}|,\qquad
 Q=\det K_{B\setminus\{0\},\,B\setminus\{y\}} .
```

In particular $`\gamma`$ is independent of $`v_{y}`$. Strict sign of the imaginary part guarantees invertibility of $`K`$ and $`K_{D,D}`$.

The numerator is multiaffine in the variables on $`B\setminus P`$. The coefficient of the product of **all** these variables has absolute value one, independently of the exterior and of every variable on the path. Deleting their rows and columns leaves the nearest-neighbor tridiagonal chain with the first row and last column removed. In path order this is triangular with diagonal entries $`-1`$. No residual self-energy occurs there.

The denominator satisfies the following bound.

```math
|\det K_{D,D}|\le C^{|B|+|\Gamma|} |\det(1-iS)|
                      \prod_{j\in D}(1+|v_{j}|). \qquad (6)
```

Put $`A=(H_{B}-z)_{D,D}`$, $`Y=X_{D,\Gamma}`$. Factor $`A-YSY^{\ast}`$ as $`[A,-Y]\mathrm{diag}(1,S)\binom{1}{Y^{\ast}}`$. Twice applying Cauchy–Binet gives at most $`4^{|D|+|\Gamma|}`$ terms. In each term the middle minor is zero or, up to sign, a minor of $`S`$, including the empty minor. The two outside minors are bounded by Hadamard, using row norms on the left and column norms on the right, with at most six hopping entries per site. This proves (6).

### 2.3. Averaging the numerator

For a single $`v\sim N(0,g^{2})`$ and complex $`a\ne0,b`$,

```math
\mathbb{E} (1+|v|)^{u} |a v+b|^{-u}\le C_{u,g_{\ast}} g^{-u}|a|^{-u}. \qquad (7)
```

After writing $`v=gZ`$, replace the shifted modulus by the absolute difference from the real part of its root. The standard Gaussian density times $`(1+g_{\ast}|Z|)^{u}`$ is bounded and integrable. Splitting at distance one proves the uniform estimate.

Condition on the exterior and path values. Use (7) on each off-path variable in turn, replacing $`Q`$ by its coefficient in that variable. At every step the remaining top coefficient is a nonzero constant, so a vanishing intermediate coefficient occurs on a Lebesgue null set of the remaining off-path variables. Equivalently one can take the bound as infinite when that coefficient vanishes and apply Tonelli. The final coefficient has modulus one. Path weights from (6) have bounded $`u`$-th moments. Together with (5) for the independent exterior this proves (3). In particular $`Q\ne0`$ almost surely at each fixed $`z`$.

## 3. Weighted single-site spectral averaging

Fix $`0 < q < 1/2`$. Let $`A_{j}=\mathrm{Im}G_{jj} > 0`$. Conditional on all sites other than $`y`$, put $`G_{yy}=(v_{y}-a-i b)^{-1}`$, with $`a`$ real, $`b > 0`$. Real hopping and potentials imply $`G^{t}=G`$. Thus the off-diagonal entry of the positive matrix $`\mathrm{Im}G`$ equals the scalar imaginary part of $`G_{y0}`$. Its two-site minor gives

```math
A_{0} A_{y} \ge (\mathrm{Im}G_{y0})^{2}.
```

Write $`v_{y}-a=b\tan\theta`$, $`-\pi/2 < \theta < \pi/2`$. Since $`G_{y0}=\gamma G_{yy}`$,

```math
A_{y}\,dv_{y}=d\theta,\qquad
 A_{0}/A_{y} \ge (\mathrm{Re}\gamma+\mathrm{Im}\gamma\tan\theta)^{2} .
```

The ratio $`\gamma`$ is fixed during this integration. With $`\alpha=\arg\gamma`$, Gaussian density bounded by $`C/g`$, and (3), we get

```math
\begin{aligned}
 \mathbb{E}_{v_{y}}\frac{A_{y}^{1+q}}{A_{0}^{q}}
 &\le \frac{C}{g}|\gamma|^{-2q}
     \int_{-\pi/2}^{\pi/2}
        \frac{|\cos\theta|^{2q}}{|\cos(\theta-\alpha)|^{2q}}\,d\theta
 \le \frac{C_{q}}{g}|\gamma|^{-2q},\\
 \mathbb{E}\frac{A_{y}^{1+q}}{A_{0}^{q}}
 &\le [C_{q}(1+g^{-1})]^{C_{q}(k+1)} . \qquad (8)
\end{aligned}
```

Integrability uses $`2q < 1`$. No lower bound on $`b`$ beyond strict positivity is used. We never condition on a site chosen after examining the disorder.

Choose a continuous bump $`0\le f\le1`$ supported in an open subinterval of $`I\cap(-6,6)`$, positive on an open interval. Let $`m_{j}=\int f\,d\mu_{j}`$. For $`m_{j}(h)=\int A_{j}(E+ih) f(E)\,dE/\pi`$, Hölder gives

```math
\frac{m_{y}(h)^{1+q}}{m_{0}(h)^{q}}\le
 \int \frac{A_{y}^{1+q}}{A_{0}^{q}}\,f(E)\,\frac{dE}{\pi}.
```

By the spectral theorem and the Poisson approximate identity, $`m_{j}(h)\to m_{j}`$ for every sample. Tonelli and Fatou yield

```math
\mathbb{E}\frac{m_{y}^{1+q}}{m_{0}^{q}}
 \le [C_{q}(1+g^{-1})]^{C_{q}(k+1)}. \qquad (9)
```

Assign the ratio $`+\infty`$ when $`m_{0}=0 < m_{y}`$ and zero when both vanish. This proof works in the presence of point spectrum.

## 4. Finding a nearby site with definite mass

There exist an integer $`L`$, $`\delta > 0`$ and $`b_{0} > 0`$ such that $`m_{y}\ge b_{0}`$ whenever $`|v_{j}|\le\delta`$ in the cube of radius $`L`$ about $`y`$, independently of the exterior. Indeed the free mass is positive by the Fourier symbol. Otherwise translate to the origin and use potentials bounded by $`1/n`$ on cubes of radius $`n`$ whose masses are at most half the free value. The Hamiltonians converge to the free operator on finitely supported vectors. For fixed nonreal $`z`$ apply the resolvent bound to vectors of the form $`(H_{\mathrm{free}}-z)u`$ for such $`u`$, which form a dense set. This gives strong resolvent convergence, hence convergence against $`f\in C_{c}`$, a contradiction.

Use centers in $`(2L+1)\mathbb{Z}^{3}`$, with disjoint cubes, and call such a cube good when its potentials obey this bound. Its failure probability is at most $`\exp(-c/g^{2})`$ uniformly for $`0 < g\le g_{\ast}`$. Use the finite Gaussian union bound for small $`g`$ and compactness plus positive success probability for the remaining range. Order the centers $`y_{0}=0,y_{1},\ldots`$ by nondecreasing distance with deterministic ties. Then $`|y_{j}|_{1}\le C(j+1)^{1/3}`$. The first good index $`J`$ is finite almost surely and $`\mathbb{P}(J=j)\le e^{-cj/g^{2}}`$ for $`j\ge1`$.

Fix $`0 < p < q < 1/2`$. On $`J=0`$ the mass at zero is at least $`b_{0}`$. For $`j\ge1`$, (9) is an unconditional estimate at the deterministic center $`y_{j}`$. Applying Hölder to this estimate and the event $`J=j`$ gives

```math
\mathbb{E}[\mathbf{1}_{\{J=j\}}m_{0}^{-p}]
 \le b_{0}^{-(1+q)p/q}
 [C_{q}(1+g^{-1})]^{C_{q}(j+1)^{1/3}}
 e^{-cj(1-p/q)/g^{2}}.
```

The sum over $`j\ge1`$ is at most $`C'e^{-c'/g^{2}}`$. For sufficiently small $`g`$ the positive logarithm is absorbed by half the negative exponent simultaneously for every $`j\ge1`$. On a compact range away from zero the exponential in $`j`$ controls the sublinear positive term uniformly. This also proves positivity of $`m_{0}`$ almost surely. As $`m_{0}\le\mu_{0}(I)`$, (1) follows. For $`t < b_{0}`$ the event $`\mu_{0}(I) < t`$ forces $`J\ne0`$, so Markov on the latter event gives (2).

## 5. All smooth filters and a finite regularity test

Take a fixed nonzero $`\phi\in C_{c}^{\infty}((-6,6))`$ and $`\Psi=\phi(H)\delta_{0}/\sqrt M`$. Then for every $`m > 0`$,

```math
\sup_{0 < g\le g_{\ast}}\mathbb{E}\sum_{y}(1+|y|)^{m}|\Psi_{y}|^{2} < \infty . \qquad (10)
```

This part is independent of every transport input. In fact for a nonzero $`\phi\in H^{D}(\mathbb{R})`$ compactly supported in $`(-6,6)`$ with $`D > 1/2`$, the expected squared tail beyond $`R\ge1`$ is at most $`C_{q} R^{-q(2D-1)}`$ for every $`0 < q < 1/2`$. We use the continuous representative. Indeed Cauchy–Schwarz bounds the $`L^{1}`$ tail of its Fourier transform beyond $`c R`$ by $`C R^{1/2-D}`$. In the interaction picture the nearest-neighbor term has norm at most six. Starting at the origin the $`n`$-th term has range at most $`n`$ and norm at most $`(6|t|)^{n}/n!`$. The sum past $`R`$ is exponentially small for $`|t|\le R/(24e)`$. Fourier inversion against the unitary group thus bounds the unnormalized squared spatial tail by $`C R^{1-2D}`$ for every sample. The normalized tail is bounded by

```math
\min(1,C R^{1-2D}/M)\le C^{q} R^{-q(2D-1)} M^{-q}.
```

Apply (1). Dyadic summation gives (10) for $`m < q(2D-1)`$, hence for every $`m`$ in the smooth case. 

### Conditional transport implication

Write $`U_{T}=e^{-iTH}`$ and let $`X`$ denote position. For a fixed smooth, compactly supported cutoff $`\chi`$ equal to one on the support of $`\phi`$, suppose the unnormalized columns obey

```math
\mathbb{E} \sum_{x} |x-y|^{P} |(U_{T}\chi(H))_{xy}|^{2}\le C\ell^{P},\qquad
 \ell=\sqrt{T/g^{2}},\qquad 2 < P\le3,
```

uniformly on the stated time and coupling range with $`\ell\ge1`$. This is an assumption on unnormalized columns. Neither independence of $`\Psi`$ and this operator nor any conditional version of that estimate is required.

For $`2\le r < P`$, take $`0 < \beta < (P-r)/3`$ and put $`R_{k}=2^{\beta k}`$. Split the input at $`R_{k}`$ when estimating the output shell $`2^{k}\ell<|x|\le2^{k+1}\ell`$. The far input costs at most $`C 2^{-\beta k q(2D-1)}`$ in expected squared norm by (10)'s tail proof and the uniform operator bound. For the near input, pointwise Cauchy–Schwarz using the unit norm gives at most the sum of the squared column tails over the $`O(R_{k}^{3})`$ possible sites. For large $`k`$, the output is at distance at least $`2^{k-1}\ell`$ from each such site. The expected near cost is at most $`C 2^{(3\beta-P)k}`$. The finite remaining shells use only unitarity, as $`U_{T}\chi(H)\Psi=U_{T}\Psi`$. Multiplying by $`2^{kr}`$ and summing proves

```math
\mathbb{E}\||X|^{r/2} U_{T}\Psi\|^{2}\le C_{r}\ell^{r}
```

whenever $`\beta q(2D-1) > r`$. It suffices that $`D > 3r/(P-r)+1/2`$. For smooth filters all $`2\le r < P`$ are available. If an annulus carries a positive expected mass for the unnormalized filtered packet, the corresponding normalized lower bound follows from $`M\le\|\phi\|_{\infty}^{2}`$. For shorter times, (10) and the bounded commutators $`[H,X_{j}]`$ give a second moment of order at most $`1+T^{2}`$ by Duhamel’s formula.

The extra moment of the evolved columns and the annulus lower bound are separate hypotheses. The inverse moment estimate alone gives no large-time diffusion bound.

## 6. A local comparison of the full spectral measures

There is a useful standalone form of (8). Fix $`g > 0`$ and two sites $`0,y`$. Almost surely their spectral measures are mutually absolutely continuous **relative to one another**, including any singular parts. On each bounded energy window $`J`$ and for each $`0 < q < 1/2`$,

```math
\mathbb{E}\int_{J} \left(\frac{d\mu_{y}}{d\mu_{0}}\right)^{1+q}\,d\mu_{0} < \infty .
```

For $`|E|\le K`$ the only change in (3)–(8) is the constant in (6). Integrate (8) on a bounded open interval $`O`$ containing $`J`$. Put $`B_{j}=A_{j}/\pi`$ so that $`B_{j}(E,h)\,dE`$ converges weakly to $`\mu_{j}`$. For any nonnegative $`u\in C_{c}(O)`$,

```math
(1+q)\int u B_{y}\,dE -q\int u^{(1+q)/q} B_{0}\,dE
 \le\int_{O} B_{y}^{1+q} B_{0}^{-q}\,dE .
```

Take the lower limit in $`h`$ along a deterministic sequence, then the supremum over $`u`$. By Hölder duality this supremum is the claimed integral on $`O`$, with value infinite if there is nonzero singular mass relative to $`\mu_{0}`$. Indeed one can first optimize over bounded nonnegative measurable functions, truncating the maximizer $`(d\mu_{y}/d\mu_{0})^{q}`$ and assigning arbitrary constants on a singular support. Such tests are approximable at each truncation by uniformly bounded continuous compactly supported functions in $`L^{1}(\mu_{0}+\mu_{y})`$ on $`O`$ by regularity. A countable dense family suffices for measurability. Fatou and the integrated bound prove the assertion. Exchange the sites and exhaust the energy axis by a countable family of intervals. This relative comparison does not imply absolute continuity with respect to Lebesgue measure.
