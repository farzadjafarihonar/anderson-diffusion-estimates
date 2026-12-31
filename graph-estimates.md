# Fourth moments on a boundary graph and variance bounds for resolvent rows

Two finite estimates arise when one eliminates unobserved channels and varies a random diagonal potential. The first controls the spatial fourth moment after harmonic extension. The second controls the sum of squares of the coefficients multiplying the independent noise increments. The results have distinct hypotheses. All sums below are finite, and all edge sums use **ordered pairs**.

## 1. Fourth moments under harmonic extension

Fix a boundary in a finite vertex set. For weights $`C_{ij}\ge 0`$, real fields and $`\Delta x=x_{i}-x_{j}`$, put

```math
D_{C}(x,y)=\sum_{ij}C_{ij}\Delta x\Delta y,\qquad
P_{C}(v,x)=\sum_{ij}C_{ij}(v_{i}+v_{j})(\Delta x)^{2},\qquad
V_{C}(x)=\sum_{ij}C_{ij}(\Delta x)^{4}.
```

Write $`D,P`$ for the forms with weights $`C`$. A field $`H`$ is harmonic if $`D(v,H)=0`$ whenever $`v`$ vanishes on the boundary. Suppose every datum $`x`$ admits a harmonic extension $`H_{x}`$ agreeing with $`x`$ on the boundary and satisfying $`D_{T}(z,x)=D(z,H_{x})`$ for all $`z`$. If

```math
2P(v,f)\le D(v,v)+B
```

for every zero-boundary $`v`$, then [GraphTrace.lean](GraphTrace.lean) proves

```math
V_{T}(f)\le 8V_{C}(f)+9600B.
```

One can take $`B=D(w,w)`$ whenever $`D(v,w)=P(v,f)`$ on zero-boundary tests, by expanding $`D(v-w,v-w)\ge0`$. For scattering weights $`C_{ij}=a_{i} a_{j}|G(r_{i},r_{j})|^{2}`$ with $`a_{i}\ge0`$, the theorem `scatteringFourth` constructs the trace identity from harmonic extensions $`h_{j}`$ of the boundary restrictions of the coordinate indicators. It uses $`T_{ij}=-D(h_{i},h_{j})/2`$. The site map $`r`$ may repeat sites.

**Proof.** Set $`H=H_{f}`$ and $`u=f-H`$. Testing harmonicity with $`u^{3}`$ gives $`P(u^{2},u)\le3P(u^{2},f)`$ by the edge inequality `cubeEdge`. Both $`D(u^{2},u^{2})`$ and $`V_{C}(u)`$ are at most $`2P(u^{2},u)`$. Taking $`v=6u^{2}`$ in the hypothesis gives $`P(u^{2},f)\le6B`$, so both quantities are at most $`36B`$.

For a zero-boundary $`v`$ put $`g=|v|`$. Testing with $`gu`$ and applying the edge inequality `prodEdge` gives

```math
8P(g,u)\le 8P(g,f)+D(g,g)+256P(u^{2},f)+128D(u^{2},u^{2}).
```

Use $`P(v,H)\le2P(g,f)+2P(g,u)`$, the hypothesis at $`8g`$, and $`D(g,g)\le D(v,v)`$. This yields $`2P(v,H)\le D(v,v)+3104B`$. For $`Z=H_{f^{2}}`$ and $`v=Z-H^{2}`$, harmonicity of $`Z`$ and the test $`vH`$ against $`H`$ give $`D(v,v)=P(v,H)`$. Thus $`D(v,v)\le3104B`$.

Finally $`V_{C}(x)=4D(x^{3},x)-3D(x^{2},x^{2})`$. The trace identity and harmonicity give $`V_{T}(f)=V_{C}(H)+3D(v,v)`$. Since $`V_{C}(H)\le8V_{C}(f)+8V_{C}(u)`$, the coefficient of $`B`$ is $`8\cdot36+3\cdot3104=9600`$.

## 2. A weighted row estimate

Let $`V`$ be a rectangular complex matrix and $`K`$ a square matrix on its row indices. Assume $`b_{\ell}\ge c > 0`$ and the **entrywise** bound

```math
|(V\mathrm{diag}(b)V^{\ast})_{ij}|\le |K_{ij}|.
```

For real $`a`$ and complex $`z`$, [RowHS.lean](RowHS.lean) proves

```math
c\sum_{i} a_{i}^{2} |(Vz)_{i}|^{2}
\le \left(\sum_{ij}a_{i}^{2} |K_{ij}|^{2} a_{j}^{2}\right)^{1/2}\|z\|_{2}^{2}.
```

Indeed $`cVV^{\ast}\preceq V\mathrm{diag}(b)V^{\ast}`$. Conjugate by $`\mathrm{diag}(a)`$ and bound the operator norm of the resulting Gram matrix by its Hilbert–Schmidt norm. The entrywise hypothesis is essential to this step of the argument. Semidefinite order alone does not imply entrywise domination.

If $`a_{i}\ge0`$, $`\sum_{i} a_{i}^{4}\le H`$, $`\max_{i}\sum_{j}|K_{ij}|^{4}\le H`$ and $`\|Vz\|_{2}^{2}\le S\|z\|_{2}^{2}`$, then for any $`t > 0`$,

```math
ct\sum_{i} a_{i}^{2}|(Vz)_{i}|^{2}\le(ct^{3}S+H)\|z\|_{2}^{2}.
```

Indeed, for $`w_{i}=a_{i}\mathbf{1}_{a_{i} > t}`$, we have $`t^{2}\sum_{i} w_{i}^{2}\le H`$ and $`\sum_{j}|K_{ij}|^{2} w_{j}^{2}\le H`$ by Cauchy–Schwarz. Apply the row estimate to $`w`$ and use the norm bound on the remaining entries.

## 3. Masked noise and the relative variance

Take $`K=K^{\top}`$, $`V=K`$, $`d > 0`$, $`0\le p_{i}\le P`$, $`b_{i}=dp_{i}\ge c > 0`$, and keep the entrywise Gram hypothesis. For a real symmetric mask $`|\chi_{ij}|\le1`$ and real $`f`$, define

```math
A_{k,ij}=-2d\sqrt d\,\Re(\overline{K_{ij}}K_{ik}K_{kj}),\qquad
U_{ik}=\sum_{j} p_{i} p_{j}\chi_{ij} A_{k,ij}\Delta f,\qquad
E=d\sum_{ij}p_{i}p_{j}|K_{ij}|^{2}(\Delta f)^{2}.
```

Suppose $`\sum_{j,k}|K_{ij}K_{jk}K_{ik}|^{2}\le R^{2}`$ for every $`i`$, $`\sum_{i}|K_{ik}|^{2}\le A`$ for every $`k`$, and $`\|K\|^{2}_{\mathrm{op}}\le S`$. For any map $`W`$ on real vectors satisfying $`\|Wy\|_{2}^{2}\le\alpha\|y\|_{2}^{2}+\beta\|y\|_{1}^{2}`$ whenever $`\sum_{i} y_{i}=0`$, with $`R,A,S,\alpha,\beta\ge0`$, `relative_bracket` gives

```math
c\sum_{k}\|W U_{\cdot k}\|_{2}^{2}\le4d^{2}P^{2}(\alpha R+c\beta A S)E.
```

For fixed $`i`$ let $`z_{j}=\chi_{ij}p_{j}\Delta f\,\overline{K_{ij}}`$. Then $`U_{ik}=-2d\sqrt d\,p_{i}\Re(K_{ik}(Kz)_{k})`$. Apply the weighted row bound with $`a_{k}=|K_{ik}|`$ and sum over $`i`$ for the $`\alpha`$ term. For the $`\beta`$ term, apply Cauchy–Schwarz in $`i`$ using the column bound, then sum over $`k`$ using the operator bound. Symmetry gives $`\sum_{i} U_{ik}=0`$, which permits the test by $`W`$.

## 4. A single intensity row

Let $`F_{ij}=d|K_{ij}|^{2}`$, $`y=F_{i\cdot}`$, $`A_{k}=(A_{k,ij})_{j}`$, and $`r=y-\lambda p`$ with $`\lambda=\langle p,y\rangle/\|p\|_{2}^{2}`$. Assume $`p\ne0`$, $`\rho_{j}\le1+m`$ and, for all real $`x`$ and $`z\perp p`$,

```math
2\langle x,z\rangle\le\sum_{j}\rho_{j}x_{j}^{2}-\langle x,Fx\rangle+(1+\delta)\|z\|_{2}^{2}+C(z).
```

Setting $`x=y`$ and $`z=r`$ gives $`\langle y,Fy\rangle\le B`$ with

```math
B=(m+\delta)\|y\|_{2}^{2}+(1-\delta)\lambda^{2}\|p\|_{2}^{2}+C(r).
```

Since $`\sum_{k} A_{k,ij}^{2}\le4y_{j}(Fy)_{j}`$, summation and Cauchy–Schwarz give, for any real correction vector $`J`$,

```math
\begin{aligned}
2\langle y,Fy-y+J\rangle+\sum_{k}\|A_{k}\|_{2}^{2}
&\le -2\|y\|_{2}^{2}+6B+2\langle y,J\rangle,\\
\sum_{k}(2\langle y,A_{k}\rangle)^{2}&\le16\|y\|_{2}^{2}B.
\end{aligned}
```

These are the two inequalities of `gaussian_row_bounds` in [SweepRows.lean](SweepRows.lean). A negative drift requires sufficiently small $`B`$ and a separate bound on the correction term.

## What remains for diffusion

The estimates control instantaneous sums of squares and a drift expression. A stochastic application must still supply the Gram and inverse bounds along the evolution, identify the driving increments, and control stopping and reset errors. The relative variance estimate in Section 3 cannot supply the projected inequality in Section 4. These finite results leave the infinite-volume transport claim open.
