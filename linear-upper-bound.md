# A linear upper bound for the mean-square displacement in the 3D Gaussian Anderson model

Farzad Jafarihonar

At every fixed strength of independent Gaussian site disorder, the annealed mean-square displacement on the cubic lattice grows at most linearly in time. The bound is consistent with localization, so it does not prove diffusion. The proof has not been refereed, and only a few of its steps are formalized in Lean.

Sections 2–5 give the proof except for one weighted small-ball estimate, which is stated in Section 4 and proved in Section 6. Section 7 passes to real time and to the infinite lattice. Section 8 describes the computer checks.

## 1. Statement

On $`\ell^{2}(\mathbb{Z}^{3})`$ let $`H=-\mathrm{Adj}+\mathrm{diag}(v)`$ with independent $`v_{x}\sim N(0,g^{2})`$.

**Theorem.** Fix $`g > 0`$ and a bounded Lipschitz function $`\phi:\mathbb{R}\to\mathbb{C}`$. There is $`C=C(g,\phi) < \infty`$ such that for all $`T\ge2`$

```math
\mathbb{E}\sum_{x}|x|^{2}\,|\langle\delta_{x},e^{-iTH}\phi(H)\delta_{0}\rangle|^{2}\le C\,T. \qquad (1)
```

The same bound holds for the average of the left side over $`[0,T]`$.

The case $`\phi=1`$ is included. The packet is not normalized. The constant is not explicit and may diverge as $`g\downarrow0`$.

**Finite volume.** Let $`\Lambda`$ be a finite induced subgraph of the cubic lattice with $`N`$ sites, with real symmetric nearest-neighbor hopping of modulus at most one, zero hopping diagonal and the same site potentials. Let $`f`$ be a real diagonal matrix that varies by at most one along edges. The main step is

```math
N^{-1}\,\mathbb{E}\,\|[f,e^{-iTH}]\|_{HS}^{2}\le C_{g}T,\qquad T\ge2, \qquad (2)
```

with $`C_{g}`$ independent of $`\Lambda`$, $`N`$, $`f`$ and $`T`$. Constants $`C_{g},c_{g}`$ below may change from line to line and have this uniformity. The letter $`\rho`$ denotes the law $`N(0,g^{2})`$ and its density.

## 2. The jump operator and the deformed density

Choose a smooth, even, compactly supported $`w\ge0`$, equal to one near zero, with

```math
\int(1-w(u))\,\frac{du}{u^{2}}=0 .
```

(Take an ordinary cutoff and add a positive bump away from zero. Thus $`w > 1`$ somewhere.) For $`\mathrm{Im}\,z > 0`$ and $`R\ge1`$ put

```math
J_{R}(z)=\mathrm{PV}\!\int\frac{h}{1+hz}\,w(h/R)\,\frac{dh}{\pi h^{2}},\qquad L_{R}(z)=1-iJ_{R}(z).
```

Then

```math
|L_{R}(z)|\le C\min(1,|Rz|^{-3}). \qquad (3)
```

Indeed for $`w=1`$ the integral is $`-i`$. Writing $`\zeta=Rz`$, $`L_{R}`$ is therefore a constant of modulus $`1/\pi`$ times $`\int(1-w(u))\,[u(1+u\zeta)]^{-1}du`$. For large $`|\zeta|`$ expand on the support of $`1-w`$. The first coefficient vanishes by the choice of $`w`$, the second by parity, and the rest is $`O(|\zeta|^{-3})`$. For bounded $`|\zeta|`$ use $`J_{R}=-\pi^{-1}\int w(u)(u+1/\zeta)^{-1}du`$ and subtract the value of $`w`$ at the real part of the pole on a unit interval centered there. This is uniform for nearly real poles.

Define $`A_{R}b(v)=\mathrm{PV}\int[b(v+h)-b(v)]\,w(h/R)\,dh/(\pi h^{2})`$. Let $`0\le\chi\le1`$ be a smooth cutoff, one on $`[-1,1]`$ and zero off $`[-2,2]`$, and $`\chi_{R}(v)=\chi(v/R)`$. For small $`s > 0`$ set

```math
R_{s}=a_{g}\sqrt{\log(1/s)},\qquad p_{s}=\rho-\int_{0}^{s}A_{R_{r}}(\chi_{R_{r}}\rho)\,dr .
```

The function $`A_{R}(\chi_{R}\rho)`$ has integral zero, is bounded by $`C_{g}`$ and is supported in $`|v|\le b_{0}R`$ for a fixed $`b_{0}`$. If $`b_{0}^{2}a_{g}^{2}\le g^{2}`$, then $`\rho\ge c_{g}r^{1/2}`$ on that support at $`R=R_{r}`$. Hence

```math
|p_{s}/\rho-1|\le C_{g}\sqrt{s}. \qquad (4)
```

Choose $`s_{0}\le1/4`$ so that $`R_{s}\ge1`$ and $`\rho/2\le p_{s}\le2\rho`$ on $`(0,s_{0}]`$. The $`p_{s}`$ are probability densities.

## 3. Interpolation

Fix $`0 < \eta\le1/2`$ and put $`D=\eta+s\le1`$. For real $`E`$ let

```math
G=(H-E-iD)^{-1},\quad S=1+2iDG,\quad U_{x}=\sqrt{D}\,Ge_{x},\quad F_{x}=f-f_{x},
```

```math
Q=\tfrac12\sum_{ij}|S_{ij}|^{2}(f_{i}-f_{j})^{2}=2D^{2}\|[f,G]\|_{HS}^{2},\quad
M_{x}=\|F_{x}U_{x}\|^{2},\quad B_{x}=U_{x}^{T}F_{x}S^{*}F_{x}U_{x}.
```

The superscript $`T`$ is the transpose without conjugation, and $`G=G^{T}`$. The matrix $`S`$ is unitary, so $`|B_{x}|\le M_{x}`$, and $`\sum_{x}M_{x}=Q/(2D)`$. Let $`q(s,E)`$ be the expectation of $`Q`$ when all sites have law $`p_{s}`$.

*Damping.* Vary the absorption at the single site $`x`$. Since $`F_{x}e_{x}=0`$, the exterior square roots of the absorption do not contribute, and the remaining derivative of $`S`$ is $`-2U_{x}U_{x}^{T}`$. The contribution to $`\partial_{D}Q`$ is $`4\,\mathrm{Re}\,B_{x}`$.

*Jumps.* Replacing $`v_{x}`$ by $`v_{x}+h`$ changes $`S`$ by $`-2ihU_{x}U_{x}^{T}/(1+hG_{xx})`$, so

```math
\Delta Q=4\,\mathrm{Re}\frac{ihB_{x}}{1+hG_{xx}}-4\left|\frac{h}{1+hG_{xx}}\right|^{2}(U_{x}^{*}F_{x}U_{x})^{2}.
```

Move $`A_{R}`$ from the density to $`Q`$ by symmetry. The square then enters $`\partial_{s}q`$ with a favorable sign and can be dropped. With $`R=R_{s}`$,

```math
\partial_{s}q\ge4\sum_{x}\mathrm{Re}\,\mathbb{E}_{\ne x}\!\int\big[(p_{s}-\chi_{R}\rho)B_{x}+\chi_{R}\rho\,L_{R}(G_{xx})B_{x}\big]dv_{x}. \qquad (5)
```

Here the other sites have law $`p_{s}`$. For fixed $`N,\eta,f`$ all derivatives are bounded, which justifies the differentiation and symmetric truncation of the jumps.

Let $`B`$ be the set of neighbors of $`x`$, $`|B|\le6`$, and

```math
W_{x}=M_{x}+\sum_{y\in B}\|F_{x}U_{y}\|^{2},\qquad \sum_{x}W_{x}\le C\Big(\sum_{x}M_{x}+\sum_{x}\|U_{x}\|^{2}\Big). \qquad (6)
```

Row $`x`$ of the resolvent equation and $`F_{x}e_{x}=0`$ give

```math
M_{x}\le C(1+|v_{x}-E|)^{-2}W_{x}. \qquad (7)
```

(When $`|v_{x}-E|\le1`$ this is trivial.)

**Proposition 1.** For each $`E_{0}`$ there is $`s_{0}`$ such that for $`|E|\le E_{0}`$ and $`0 < s\le s_{0}`$, each summand of (5) is at least $`-C_{g}R_{s}^{-2-1/500}\,\mathbb{E}_{p_{s}}W_{x}`$.

## 4. Proof of Proposition 1

### 4.1. The real tail

Split $`p_{s}-\chi_{R}\rho=(p_{s}-\rho)+(1-\chi_{R})\rho`$. The first part costs $`C_{g}\sqrt{s}\,\mathbb{E}M_{x}`$ by (4).

For the second part fix all sites except $`x`$ and write $`v=v_{x}`$. Then $`G=G^{0}+aa^{T}/(v-p)`$, where $`G^{0}`$ is the resolvent with $`x`$ deleted, padded by zeros, $`a_{x}=1`$ and $`\mathrm{Im}\,p > 0`$. With $`m=D\|F_{x}a\|^{2}`$ one has $`M_{x}=m/|v-p|^{2}`$ and

```math
B_{x}=\frac{A}{(v-p)^{2}}-\frac{2iD^{2}(a^{*}F_{x}a)^{2}}{|v-p|^{2}(v-p)},\qquad |A|\le m .
```

The bound on $`A`$ is unitarity of $`1+2iDG^{0}`$ on the remaining sites. The real part of the second term is $`2D^{2}(a^{*}F_{x}a)^{2}\,\mathrm{Im}\,p/|v-p|^{4}\ge0`$, so it can be dropped. For $`b=(1-\chi_{R})\rho`$, integration by parts followed by subtraction of $`b'(\mathrm{Re}\,p)`$ on a unit interval gives

```math
\Big|\int\frac{b(v)}{(v-p)^{2}}dv\Big|\le\frac{C_{g}e^{-c_{g}R^{2}}}{(1+|p|)^{2}} .
```

For large $`|p|`$ use $`p^{2}/(v-p)^{2}=v^{2}/(v-p)^{2}-2v/(v-p)+1`$ and the same bounds for $`vb`$ and $`v^{2}b`$. Since $`\int\rho(v)|v-p|^{-2}dv\ge c_{g}(1+|p|)^{-2}`$, the second part is at least $`-C_{g}e^{-c_{g}R^{2}}\mathbb{E}_{\rho}M_{x}`$.

### 4.2. The multiplier term at large $`v_{x}`$

By (3), $`|L_{R}(1/(v-p))|\,|v-p|^{-2}\le C(1+|v-p|)^{-2}\le C(1+|v|)^{2}(1+|p|)^{-2}`$. Integrating over $`|v|>\sqrt{R}`$ against $`\rho`$ gives a cost of at most $`C_{g}e^{-c_{g}R}\,\mathbb{E}_{\rho}M_{x}`$.

### 4.3. Contour deformation at $`|v_{x}|\le\sqrt{R}`$

Replace the laws of the at most six neighbors by $`\rho`$, at relative cost $`C_{g}\sqrt{s}`$. Let $`\mathbb{E}_{B}`$ be the resulting neighbor average with everything else fixed. Put $`\tau=(1+|v_{x}-E|)^{-1}`$ and shift every $`v_{y}`$, $`y\in B`$, to $`v_{y}-it`$ with $`0\le t\le\tau`$. With $`\Pi_{B}`$ the projection on $`B`$,

```math
G_{t}=(H-E-iD-it\Pi_{B})^{-1},\quad S_{t}=1+2iDG_{t},\quad U_{j}(t)=\sqrt{D}\,G_{t}e_{j},\quad z=(G_{t})_{xx}.
```

Here $`1-S_{t}^{*}S_{t}=4Dt\,G_{t}^{*}\Pi_{B}G_{t}\ge0`$, so $`S_{t}`$ is a contraction. The Ward identity reads

```math
\mathrm{Im}\,z=\|U_{x}(t)\|^{2}+t\sum_{y\in B}|(G_{t})_{yx}|^{2}. \qquad (8)
```

If $`|z| < \tau/2`$, row $`x`$ forces $`|\sum_{y}H_{xy}(G_{t})_{yx}|\ge1/2`$, and (8) gives $`\mathrm{Im}\,z\ge ct`$. Otherwise $`|z|\ge t/2`$. So $`|z|\ge ct`$ in all cases, for an absolute $`c > 0`$.

Let $`I(t)`$ be the neighbor integral of $`L_{R}(z)\,U_{x}(t)^{T}F_{x}S_{t}^{*}F_{x}U_{x}(t)`$ against $`\prod\rho(v_{y}-it)`$, whose modulus is at most $`e^{3/g^{2}}\prod\rho(v_{y})`$. Every factor except $`S_{t}^{*}`$ is holomorphic in the shifted variables. Differentiating and integrating by parts along $`\sum_{y}\partial_{v_{y}}`$ leaves

```math
I'(t)=-4\int L_{R}(z)\sum_{y\in B}\big(U_{y}(t)^{*}F_{x}U_{x}(t)\big)^{2}\prod\rho(v_{y}-it)\,dv_{y}.
```

By (8), $`|U_{y}^{*}F_{x}U_{x}|^{2}\le\|F_{x}U_{y}\|^{2}\,\mathrm{Im}\,z`$. With $`W(t)=\sum_{y\in B}\|F_{x}U_{y}(t)\|^{2}`$,

```math
|I'(t)|\le C_{g}\,\mathbb{E}_{B}\big[|L_{R}(z)|\,\mathrm{Im}\,z\;W(t)\big]. \qquad (9)
```

*Shifted columns.* For Hilbert-space vectors $`a,b`$, $`\mathrm{Im}\,p > 0`$ and $`0\le t\le1`$,

```math
\int\Big\|a+\frac{b}{v-it-p}\Big\|^{2}\rho(v)dv\le C_{g}\int\Big\|a+\frac{b}{v-p}\Big\|^{2}\rho(v)dv. \qquad (10)
```

The new numerator is $`a(v-p)+b-ita`$. The first two terms are controlled by the original integrand. The last costs $`2\|a\|^{2}\int t^{2}|v-it-p|^{-2}\rho\,dv\le C_{g}\|a\|^{2}(1+|p|)^{-2}`$, and the original integral over $`[-1,1]`$ is at least $`c_{g}\|a\|^{2}(1+|p|)^{-2}`$. Applying (10) to the neighbors one at a time gives $`\mathbb{E}_{B}W(t)\le C_{g}\mathbb{E}_{B}W_{x}`$, and likewise for the column $`U_{x}(t)`$.

*Terminal value.* At $`t=\tau`$, (7) holds for the shifted vectors, and (3) with $`|z|\ge c\tau`$ gives

```math
|I(\tau)|\le C_{g}\tau^{2}(R\tau)^{-3}\,\mathbb{E}_{B}W_{x}\le C_{g}R^{-5/2}\,\mathbb{E}_{B}W_{x},
```

because $`\tau\ge c\,R^{-1/2}`$ for $`|E|\le E_{0}`$ and $`|v_{x}|\le\sqrt{R}`$.

*The derivative.* Put $`r=R^{-1/500}`$. By (3),

```math
|L_{R}(z)|\,\mathrm{Im}\,z\le C\min\big(r^{500},\;r^{1500}|z|^{-2}\big)\le C\min\big(r^{500},\;r^{1500}t^{-2}\big). \qquad (11)
```

Used alone, (11) gives $`\int_{0}^{\tau}|I'|\le C_{g}R^{-2}\mathbb{E}_{B}W_{x}`$, which leads to a power of $`\log T`$ in (1). The gain comes from the following estimate, proved in Section 6.

**Proposition 2 (weighted small-ball estimate).** Let $`r`$ be small depending on $`g`$, let $`r^{501}\le t\le r^{499}`$ and $`|v_{x}-E-iD|\le3r^{-250}`$. Then

```math
\mathbb{E}_{B}\big[\mathbf{1}_{\{|z|\le r^{498}\}}W(t)\big]\le C_{g}\,r^{3}\,\mathbb{E}_{B}W(t). \qquad (12)
```

The integral of $`|I'|/\mathbb{E}_{B}W_{x}`$ is then bounded, up to $`C_{g}`$, as follows.

| Range | Bound |
| --- | --- |
| $`0\le t\le r^{501}`$ | $`r^{501}\cdot r^{500}=r^{1001}`$ |
| $`r^{501}\le t\le r^{499}`$, $`\lvert z\rvert\le r^{498}`$ | $`r^{499}\cdot r^{500}\cdot r^{3}=r^{1002}`$ |
| $`r^{501}\le t\le r^{499}`$, $`\lvert z\rvert>r^{498}`$ | $`r^{499}\cdot r^{1500-996}=r^{1003}`$ |
| $`r^{499}\le t\le\tau`$ | $`r^{1500}/r^{499}=r^{1001}`$ |

Thus $`|I(0)|\le C_{g}r^{1001}\,\mathbb{E}_{B}W_{x}=C_{g}R^{-2-1/500}\,\mathbb{E}_{B}W_{x}`$. All other errors are smaller for small $`s`$. Returning from $`\rho`$ to $`p_{s}`$ at $`x`$ and its neighbors in these nonnegative bounds only uses $`\rho\le2p_{s}`$. This proves Proposition 1 given Proposition 2. $`\square`$

## 5. A bound uniform in the damping

### 5.1. High energies

Take the Gaussian law, damping $`\eta`$ and $`\alpha=3/4`$. Let $`A_{m}`$ be the supremum of $`\mathbb{E}|G_{ij}|^{\alpha}`$ over all induced finite subgraphs and pairs at graph distance at least $`m`$. It is finite since $`\|G\|\le1/\eta`$. On $`|v_{i}|\le|E|/2`$ use row $`i`$. On the complement use $`G_{ij}=G_{ii}(\delta_{ij}-\sum_{k}H_{ik}G^{(i)}_{kj})`$, where site $`i`$ is deleted, and the fact that the conditional $`\alpha`$-moment of $`G_{ii}`$ restricted to this event is at most $`C_{g}e^{-c_{g}E^{2}}`$. Hence

```math
A_{0}\le C_{g}|E|^{-\alpha}(1+6A_{0}),\qquad A_{m}\le6C_{g}|E|^{-\alpha}A_{m-1}\quad(m\ge1).
```

Choose $`E_{0}`$ so that $`6C_{g}|E|^{-\alpha}\le1/2`$ for $`|E|\ge E_{0}`$. Then $`A_{m}\le C_{g}|E|^{-\alpha}(6C_{g}|E|^{-\alpha})^{m}`$. The diagonal does not contribute to $`Q`$, $`\eta^{2}|G_{ij}|^{2}\le\eta^{\alpha}|G_{ij}|^{\alpha}`$, and there are at most $`(2m+1)^{3}`$ sites at graph distance $`m`$. Therefore

```math
N^{-1}\int_{|E|>E_{0}}\mathbb{E}\,Q\,dE\le C_{g}\eta^{\alpha}\int_{|E|>E_{0}}|E|^{-2\alpha}dE\le C_{g}. \qquad (13)
```

### 5.2. Compact energies

Shrink $`s_{0}`$ so that Proposition 1 applies for $`|E|\le E_{0}`$. By (5) and (6), with $`\epsilon(s)=C_{g}[\log(1/s)]^{-1-1/1000}`$,

```math
\partial_{s}q\ge-\epsilon(s)\Big(\frac{q}{\eta+s}+\mathbb{E}_{p_{s}}\sum_{x}\|U_{x}\|^{2}\Big).
```

For every matrix, $`\int\sum_{x}\|U_{x}\|^{2}dE=\pi N`$. Put $`Y(s)=N^{-1}\int_{-E_{0}}^{E_{0}}q(s,E)dE`$. Since $`\eta+s\le1`$,

```math
\partial_{s}\log(1+Y)\ge-\frac{\pi\,\epsilon(s)}{\eta+s}\ge-\frac{\pi\,\epsilon(s)}{s}.
```

The right side is integrable at zero, because

```math
\int_{0}^{s_{0}}\frac{ds}{s\,[\log(1/s)]^{1+1/1000}}=1000\,[\log(1/s_{0})]^{-1/1000}.
```

At $`s_{0}`$, $`[f,G]=-G[f,H]G`$, $`\|[f,H]\|\le6`$ and $`\|G\|\le1/D`$ give $`Y(s_{0})\le C/s_{0}`$. For fixed $`N,\eta`$ the function $`Y`$ is continuous at zero. Integrating back to zero bounds $`Y(0)`$ uniformly in $`N`$, $`f`$ and $`\eta`$. Together with (13),

```math
\sup_{0<\eta\le1/2}\frac1N\int_{\mathbb{R}}\mathbb{E}\Big[2\eta^{2}\big\|[f,(H-E-i\eta)^{-1}]\big\|_{HS}^{2}\Big]dE\le C_{g}. \qquad (14)
```

## 6. Proof of Proposition 2

Fix $`v_{x}`$ and all sites off $`B`$. In this section $`G`$ means $`G_{t}`$, with absorption $`P=D+t\Pi_{B}`$. Write

```math
Y_{j}=\mathcal{C}Ge_{j},\qquad W=\sum_{j\in B}\|Y_{j}\|^{2},\qquad \mathcal{C}=\sqrt{D}\,F_{x}.
```

We only use that $`\mathcal{C}`$ is linear and does not depend on $`v_{B}`$. A very short interval of one potential can carry almost all of a squared-pole integral, so (12) does not follow from a bound on the probability of the event.

### 6.1. Preliminary facts

Suppose $`|z|\le r^{498}`$. By the Ward identity,

```math
\sum_{j\in B}|G_{jx}|^{2}\le\mathrm{Im}\,z/t\le r^{-3}. \qquad (15)
```

Row $`x`$ gives a $`k\in B`$ with $`|G_{xk}|\ge1/12`$, since $`|(v_{x}-E-iD)z|\le3r^{248}`$. If $`B`$ is empty then $`W=0`$. Changing $`v_{k}`$ by $`h`$ gives

```math
G'_{ij}=G_{ij}-\frac{hG_{ik}G_{kj}}{1+hG_{kk}},\qquad z'-z=-hG_{xk}G'_{xk}. \qquad (16)
```

*Slices.* On a $`v_{k}`$-line, a set where $`|z|\le b`$ and $`|G_{xk}|\ge1/12`$ has diameter at most $`288\,b`$. The same holds after deleting sites other than $`x,k`$.

*Affine numerators.* If $`|hG_{kk}|\le1/2`$ for $`|h|\le l`$, every column after the change is affine in $`h`$ divided by $`1+hG_{kk}`$, and

```math
\int_{-l}^{l}\|a+hb\|^{2}dh=2l\|a\|^{2}+\tfrac23l^{3}\|b\|^{2}. \qquad (17)
```

*Large potentials.* We may restrict to $`|v_{j}|\le r^{-25}`$ for $`j\in B`$. In one variable each column is $`(av+b)/(v-p)`$ with $`\mathrm{Im}\,p\ge t`$. Its weighted integral is at least $`c_{g}(\|a\|^{2}+\|b\|^{2})(1+|p|)^{-2}`$, while $`(1+|p|)/|v-p|\le1+(1+|v|)/t`$ for real $`v`$. The discarded part is at most $`C_{g}t^{-2}e^{-c_{g}r^{-50}}`$ of the whole. On the retained region, changing coordinates by $`O(r^{50})`$ changes the Gaussian density by a bounded factor.

Let $`T_{B}=\max_{i,j\in B}|G_{ij}|`$.

### 6.2. Case I: $`T_{B}\le r^{-490}`$

Choose $`k`$ as above and fix the other variables. The event has length at most $`288\,r^{498}`$ on the $`v_{k}`$-line. At each of its points take $`l=r^{495}`$. Then $`|hG_{kk}|\le r^{5}`$, and (17) shows that the full line integral of $`W`$ is at least $`c_{g}\,l`$ times the density-weighted value of $`W`$ at the point. The event therefore costs at most $`C_{g}r^{498-495}=C_{g}r^{3}`$ of the full integral. Sum over $`k`$.

### 6.3. Selecting resonant sites when $`T_{B}>r^{-490}`$

Put $`L=r^{-375}`$. Among subsets $`J\subset B`$ maximize $`|\det G_{JJ}|/L^{|J|}`$, with value one for the empty set and a fixed rule for ties. The maximizer is not empty. Otherwise the one- and two-site minors give $`T_{B}\le\sqrt2L`$.

Let $`K=G_{JJ}`$ and let $`G^{0}`$ be the resolvent with $`J`$ deleted, padded by zeros. Block inversion gives

```math
G=G^{0}+\mathcal{A}K\mathcal{A}^{T},\qquad K^{-1}=\mathrm{diag}(v_{J})-Z, \qquad (18)
```

where $`G^{0},\mathcal{A},Z`$ do not depend on $`v_{J}`$ and $`\mathcal{A}`$ is the identity on $`J`$. Maximality gives

```math
\max_{i,j\in J}|(K^{-1})_{ij}|\le\sqrt2/L,\qquad \max_{k\in B\setminus J,\,i\in J}|\mathcal{A}_{ki}|\le\sqrt2,\qquad |G^{0}_{kk}|\le L\ \ (k\in B\setminus J). \qquad (19)
```

The first bound follows by removing one or two indices and using complementary minors with symmetry. The third follows by adding $`k`$. For the second, replacing $`i`$ by $`k`$ changes the determinant by the factor $`\mathcal{A}_{ki}^{2}+G^{0}_{kk}(K^{-1})_{ii}`$, which has modulus at most one. The bounds on $`\mathcal{A}`$ and $`G^{0}`$ persist for all $`v_{J}`$.

With $`U=\mathcal{C}\mathcal{A}`$ and $`V=(\mathcal{C}G^{0}e_{k})_{k\in B\setminus J}`$, in Hilbert–Schmidt norms,

```math
W=\|UK\|^{2}+\|V+UK\mathcal{A}_{B\setminus J}^{T}\|^{2}\asymp\|UK\|^{2}+\|V\|^{2}. \qquad (20)
```

Also $`\|K\|_{op}\le1/t\le r^{-501}`$, because $`\mathrm{Im}K\ge tK^{*}K`$.

### 6.4. Case II: $`m=|J|\ge2`$

Fix all variables except $`v_{J}`$ and a point $`v_{J}^{*}`$ of the event for this $`J`$. By (19) the event lies in a box of side $`C/L`$ about $`v_{J}^{*}`$. By (20) its integral is at most

```math
C_{g}\,\rho_{J}(v_{J}^{*})\,L^{-m}\big(\|V\|^{2}+r^{-1002}\|U\|^{2}\big).
```

For a lower bound on the full integral, a cube of side $`r^{50}`$ gives $`c_{g}\rho_{J}(v_{J}^{*})r^{50m}\|V\|^{2}`$. For $`U`$, let $`i`$ index a column of largest norm. Move $`v_{i}`$ by at most $`1/L`$ and the other $`m-1`$ coordinates up by between $`r^{50}`$ and $`2r^{50}`$. The complementary block of $`K^{-1}`$ then has inverse of norm $`O(r^{-50})`$, and its coupling to $`i`$ is $`O(1/L)`$. Schur elimination for $`w=Ke_{i}`$ gives $`|w_{i}|\ge cL`$ and $`\|w_{J\setminus i}\|\le Cr^{325}|w_{i}|`$, so $`\|Uw\|\ge cL\|U\|`$. This box contributes at least

```math
c_{g}\,\rho_{J}(v_{J}^{*})\,L\,r^{50(m-1)}\|U\|^{2}.
```

Comparing coefficients, the event costs at most a constant times $`r^{325m}`$ for the $`V`$ part and

```math
r^{375m-1002+375-50(m-1)}=r^{325m-577}\le r^{73}
```

for the $`U`$ part. The maximizing set need not stay the same on the comparison boxes.

### 6.5. Case III: $`J=\{y\}`$

Write $`a=\mathcal{A}e_{y}`$, $`a_{y}=1`$, $`K=(v_{y}-p)^{-1}`$ and $`\beta=\mathrm{Im}\,p`$. Maximality gives $`|G_{ii}|\le|K|`$ and $`|G_{ij}|^{2}\le2|K|^{2}`$, hence $`|K|\ge r^{-490}/\sqrt2`$, that is

```math
|v_{y}-p|\le\sqrt2\,r^{490},\qquad \beta\le\sqrt2\,r^{490}. \qquad (21)
```

*Size of the event.* By (15) and (18), $`|G^{0}_{xx}|=|z-G_{xy}^{2}/K|\le Cr^{486}`$. Row $`x`$ of the deleted system then gives $`k\in B\setminus\{y\}`$ with $`|G^{0}_{xk}|\ge1/12`$, or the event is empty. Fix $`y,k`$ and the other variables. Since $`G^{0}`$ does not involve $`v_{y}`$, the slice bound for the deleted system confines $`v_{k}`$ to a set of diameter $`O(r^{486})`$. For each $`v_{k}`$, (21) confines $`v_{y}`$ to length $`O(r^{490})`$. The event has area $`O(r^{976})`$ in the $`(v_{y},v_{k})`$-plane.

*Moving $`v_{k}`$ and recentering the pole.* Change $`v_{k}`$ by $`|h|\le l=r^{435}`$. Then

```math
a_{h}=a-\frac{h\,a_{k}\,G^{0}e_{k}}{1+hG^{0}_{kk}},\qquad
p_{h}=p-\frac{h\,a_{k}^{2}}{1+hG^{0}_{kk}},\qquad
\mathrm{Im}\,p_{h}=\|P^{1/2}a_{h}\|^{2}.
```

The last identity is the Ward identity of the deleted system. By (19) the denominators are within $`r^{60}`$ of one. The triangle inequality gives

```math
\sqrt{\mathrm{Im}\,p_{h}}\le\sqrt{\beta}+Cl\sqrt{\mathrm{Im}\,G^{0}_{kk}}\le Cr^{245}+Cr^{435-375/2}\le Cr^{245}. \qquad (22)
```

So the pole stays within $`O(r^{490})`$ of the real axis while its real part may move by $`O(r^{435})`$. Bounding $`\mathrm{Im}\,p_{h}`$ by the full displacement $`|p_{h}-p|`$ would not be sufficient.

Comparing the minor of $`\{y,j,k\}`$ with that of $`\{y\}`$ shows that the $`\{j,k\}`$ minor of $`G^{0}`$ is at most $`L^{2}`$. With the third bound in (19) this gives $`|G^{0}_{jk}|\le\sqrt2L`$ for distinct $`j,k\in B\setminus\{y\}`$, so the entries of $`a_{h}`$ on $`B`$ stay bounded and (20) holds with uniform constants for all these $`h`$ and all $`v_{y}'`$.

*Lower bound for the plane integral.* Put $`U_{h}=\mathcal{C}a_{h}`$ and $`V_{h}=(\mathcal{C}G^{0}_{h}e_{j})_{j\in B\setminus\{y\}}`$. On $`|v_{y}'-\mathrm{Re}\,p_{h}|\le r^{490}`$, (22) gives $`|v_{y}'-p_{h}|\le Cr^{490}`$. Integrate first over this interval, then over $`h`$ by (17). The full plane integral is at least

```math
c_{g}\,\rho(v_{y},v_{k})\,r^{435}\big[r^{490}\|V\|^{2}+r^{-490}\|U\|^{2}\big].
```

At the reference point $`W\le C(\|V\|^{2}+r^{-1002}\|U\|^{2})`$. The plane integral therefore dominates

```math
c_{g}\min\big(r^{435+490},\;r^{435-490+1002}\big)\rho W=c_{g}\,r^{947}\rho W .
```

Integrating over an area $`O(r^{976})`$ costs at most $`C_{g}r^{29}`$ of the full integral.

The cases cost $`r^{3}`$, $`r^{73}`$ and $`r^{29}`$. Summing the finitely many choices of $`k`$, $`y`$ and $`J`$ proves (12). $`\square`$

## 7. Real time and the infinite lattice

Let $`a(t)=N^{-1}\mathbb{E}\|[f,e^{-itH}]\|_{HS}^{2}`$. Half-line Plancherel turns (14) into

```math
4\pi\eta^{2}\int_{0}^{\infty}e^{-2\eta t}a(t)\,dt\le C_{g}.
```

With $`\eta=1/T`$ this gives $`\int_{0}^{T}a(t)dt\le C_{g}T^{2}`$. The product rule and unitarity give $`a(T)\le2a(t)+2a(T-t)`$. Integrating over $`0\le t\le T`$,

```math
T\,a(T)\le4\int_{0}^{T}a(t)\,dt\le C_{g}T^{2},
```

which is (2).

*Filter.* In an eigenbasis of $`H`$, $`\|[f,\phi(H)]\|_{HS}\le\mathrm{Lip}(\phi)\,\|[f,H]\|_{HS}\le\mathrm{Lip}(\phi)\sqrt{6N}`$. The product rule extends (2) to $`e^{-iTH}\phi(H)`$ with a constant depending on $`\phi`$.

*Infinite volume.* Exhaust $`\mathbb{Z}^{3}`$ by cubes with constant hopping $`-1`$ and take $`f`$ to be a coordinate. For a source whose distance to the boundary tends to infinity, translate it to the origin. The cube operators, extended by the diagonal outside, converge in the strong resolvent sense, so the expected squared matrix elements at each fixed displacement converge to those on $`\mathbb{Z}^{3}`$. Average over sources, keep finitely many displacements, let the cube grow so that the boundary fraction vanishes, and then let the set of displacements grow by monotone convergence. Summing over the three coordinates gives (1). Times below two contribute a bounded amount to the average over $`[0,T]`$. $`\square`$

## 8. Computer checks and scope

**Lean.** [Resonance.lean](Resonance.lean) proves the rank-one slice bound of Section 6.1, two scalar minor bounds behind (19), the paired numerator inequality, a normed-space form of (22) and the power count in the middle range of Section 4.3. [Endgame.lean](Endgame.lean) proves the scalar comparison of Section 5.2, taking the differential inequality as a hypothesis. The propositions, the contour argument, the probability estimates and the theorem are **not** formalized.

**Numerical checks.** [check.js](check.js) tests the algebraic identities of Sections 2–5 in floating point (298 checks). [resonance-check.js](resonance-check.js) tests the identities and inequalities of Section 6 in exact rational arithmetic on small star graphs that reach all three cases (492 checks). These are finite tests and prove no uniform estimate.

**Limits.** The theorem gives no lower bound and no diffusion coefficient. It does not cover filters with jumps or division by the random mass of the packet. The constant is not uniform as $`g\downarrow0`$.

## 9. Relation to earlier work

The unitary matrix $`S`$, the quantity $`Q`$, the single-site expansion with its negative square and the idea of closing a contour are adapted from the matrix section of OpenAI's September 2026 preprint on [pure-point spectrum in two dimensions](https://github.com/openai/math/tree/main/preprints/Pure-Point-Spectrum-for-the-Two-Dimensional-Anderson-Model-at-Every-Positive-Disorder-September-23-2026), which treats uniform disorder. The density correction with a moment-corrected jump cutoff, the joint deformation of the neighbors, the signed tail and Proposition 2 were introduced for the present proof. The spectral theorems of that preprint are not used.

The page of [Problem 51](https://openrsi.foundation/openrsi-physics/tasks/frontier-anderson-diffusion/) reports a Lean proof of the weaker upper bound $`CT\exp(B\sqrt{\log 2T})`$ for a time-averaged, filtered version. [Black, Drogin and Hernández](https://arxiv.org/abs/2506.06468) treat Gaussian disorder up to times that are a power of the inverse disorder strength. No claim of priority is made.
