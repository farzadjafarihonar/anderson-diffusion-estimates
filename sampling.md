# Adaptive Gaussian sampling and the first loss of a site

Farzad Jafarihonar

Suppose a calculation on a finite lattice exposes a Gaussian potential in stages. A proposal that violates a local bound is replaced for numerical purposes. The original observation still belongs to the physical sample. We give an exact transition that preserves this distinction and identify the information needed to bound the spectral mass of sites removed from the calculation.

## 1. Two ways to get a false proof with a single Gaussian

Let $`V`$ be standard normal and $`A_{h}(v)=h/(v^{2}+h^{2})`$, the imaginary diagonal of the one-site physical resolvent at energy zero.

**Looking at the endpoint before charging a loss.** Declare the site lost precisely if $`|V|\le h`$. This has probability $`O(h)`$. Yet

```math
\mathbb{E}[1_{\mathrm{lost}}A_{h}(V)]
 = \int_{-1}^{1}\frac{\varphi(hx)}{1+x^{2}}\,dx
 \longrightarrow \frac{\pi}{2}\varphi(0) > 0,
```

where $`\varphi`$ is the standard normal density. No constant independent of $`h`$ can bound the left side by the probability of loss. Selecting a rare event using the complete site value and then applying a single-site spectral average can therefore destroy the argument. In fact if the loss threshold is $`h^{1/2}`$ the limit is the entire mass $`\pi\varphi(0)`$.

**Reusing a success event across branches.** Let two branches share a centered unit residual $`R`$. In one branch the entrance history is trivial. On the other branch query the endpoint and record success $`R\ge0`$. In the first branch $`R`$ has mean zero at entrance but mean $`\sqrt{2/\pi}`$ given the other branch's outcome. Even the elementary centered step fails under this larger filtration. The analogous bias persists if the other branch rejects only values exceeding an arbitrarily high fixed threshold. A bound on the probability of failure alone cannot be used to set this bias to zero.

## 2. A finite coupling kernel with no random retry horizon

Partition the sites into blocks, called tiles. A coupled site uses its physical increments for the calculation. A pending site uses auxiliary increments instead. At a tile let $`r`$ be the record just before assigning the tile. The first draw $`X`$ contains one next physical increment for each coupled site, auxiliary increments for pending sites, and the independent bridge auxiliaries. Let $`\mu_{r}`$ denote its product proposal law. Let $`Y`$ collect all still-hidden physical variables **except** those included in $`X`$. This includes the next residual at every coupled site of this tile. The input invariant is

```math
\mathcal{L}(X,Y\mid r)=\mu_{r}\otimes\nu_{r} .
```

Here $`\nu_{r}`$ is the product over the remaining indices, of their original laws. Choosing a mesh or a tile using the record only changes the indexing and the auxiliary dimension. It does not disclose $`Y`$.

Suppose each constraint involves at most $`D`$ tiles, each tile enters at most $`D`$ constraints, and under the independent proposal law each initial failure probability is at most $`\varepsilon`$. Assume $`0 < \varepsilon < 1`$ and $`D\varepsilon^{1/(D+1)} < 1`$. For a given constraint with $`j`$ assigned variables, let $`s_{r}`$ be the probability of its failure integrated over fresh proposals for its unassigned variables. The permitted bound is $`\varepsilon b^{-j}`$ with $`b=\varepsilon^{1/(D+1)}`$ and a common incidence and arity bound $`D`$. The proposed next score $`s_{r,x}`$ is defined by the same integration with the new variable fixed. Thus $`\int s_{r,x}\,d\mu_{r}(x)=s_{r}`$, even though previously accepted values do not have their original product law. This identity is just product integration with all previous values held fixed. The score violation probability is at most $`b`$ by Markov. Let $`A_{r}`$ be the set satisfying all incident next bounds and $`a_{r}=\mu_{r}(A_{r})`$. Then $`a_{r}\ge1-Db > 0`$. At the last variable each score is a zero-one value at most $`b < 1`$. These scores use no future physical value.

Draw $`X`$ once. Record it, including on failure. If $`X\in A_{r}`$ use it. Otherwise mark the previously coupled sites in the tile pending and take **one auxiliary draw** from

```math
K_{r}(dx')=1_{A_{r}}(x')\,\mu_{r}(dx')/a_{r} .
```

This is a probability kernel because the tests are Borel and the denominator is positive. One can define the enlarged space directly by integration against this kernel. No algorithm to evaluate the integrals is asserted. For $`X'`$ the accepted tile, the exact transition at fixed record is

```math
\mu_{r}(dx)\nu_{r}(dy)
 \left[1_{A_{r}}(x)\delta_{x}(dx')+
       1_{A_{r}^{c}}(x)K_{r}(dx')\right]. \qquad (1)
```

This has the following three properties.

1. Integrate out $`X'`$ and the physical law is unchanged, including every rejected value.
2. Integrate out $`X`$ and the law of $`X'`$ is $`a_{r}K_{r}+(1-a_{r})K_{r}=K_{r}`$. This is precisely the accepted proposal law after independent retries. A rejected first proposal still counts as a birth.
3. For any bounded test of the **new** record and bounded test of $`Y`$, integration in (1) factors the $`Y`$ integral. Thus the product-law invariant holds after updating the record with $`X,X'`$ and the decision. There is no conditioning of a retained coupled endpoint on an already inspected future piece.

All claims hold on each stratum with fixed labels and dimension. There are finitely many label sets and countably many possible finite mesh sizes. Measurability of $`\mu_{r}(A_{r})`$ follows by integration of a Borel function over the fixed Gaussian variables on each stratum. If the two decisions have equal numerical values one must still retain the original branch flag.

**Scope.** The original retry loop is legitimate provided every attempted draw and failure label is retained or properly marginalized. Equation (1) proves the same relevant marginals without counting retries or disclosing unused variables. Acceptance may bias the increments that have just been used. Treating accepted increments as fresh independent Gaussians for any subsequent stochastic integral would be false. The stochastic estimates for the sweep have to be computed under the unconditioned local proposal law, before (1). Any test on the accepted values must be justified separately.

## 3. A bound on the spectral mass of a removed site

Let $`H`$ be a finite self-adjoint hopping matrix plus the real random diagonal. Fix $`E`$ and $`h > 0`$ and write $`G=(H-E-ih)^{-1}`$. Charge a site at the first time its numerical and physical histories separate. For a rejected tile this is just after reading the rejected increment and before reading any of the residual variance. For a site chosen for full inspection during a repair this is the moment of selection, before reading its value. Reversing the numerical change afterward does not restore unobserved randomness.

For a charged site with remaining standard deviation $`\sigma`$, condition at the indicated time, then fix the other unseen variables. With $`v`$ the site value the physical diagonal is $`(v-a-ib)^{-1}`$ for fixed real $`a`$ and $`b > 0`$. The Gaussian conditional density is bounded by $`1/(\sqrt{2\pi}\sigma)`$ independently of the observed center. Thus for every nonnegative weight $`W`$ known at that time,

```math
\mathbb{E}[W\,\mathrm{Im}G_{xx}]
 \le \sqrt{\pi/2}\,\mathbb{E}[W/\sigma]. \qquad (2)
```

This follows by integrating the Poisson kernel over the entire line. A random selected index is handled by summing deterministic index events. Inserting a future success indicator **only on the left** gives a valid inequality by positivity. Incorporating that indicator into the conditioning does not.

For example, if $`L_{j}`$ is the random set of first losses at stage $`j`$ and the remaining variance at each charge is at least $`t_{j} > 0`$, summing over the disjoint charge events gives

```math
\mathbb{E}\sum_{x\in\bigcup_{j}L_{j}}\mathrm{Im}G_{xx}
 \le \sqrt{\pi/2}\sum_{j} t_{j}^{-1/2}\mathbb{E}|L_{j}|.
```

The estimate is uniform in $`h`$. A small right side at weak disorder need not vanish as $`h`$ decreases at a fixed disorder strength.

## 4. Branches after a common observation

When a comparison requires only a shared initial record and the correct marginal law on each branch, draw independent copies of the unseen coordinates conditional on that record. For a pathwise comparison on the same completed sample, this replacement is unavailable. Even with correct marginal laws, keep the conditioning in each calculation explicit.

Let $`S_{b}`$ be branch $`b`$'s entrance success, $`\mathcal{F}_{b}`$ its record and $`J_{b}`$ a nonnegative entrance energy. An estimate of the form

```math
\left|\mathbb{E}[Z_{b}\mid\mathcal{F}_{b}]-1_{S_{b}}J_{b}\right|\le
 \epsilon_{b} 1_{S_{b}}J_{b} + R_{b}
```

can be multiplied by bounded $`\mathcal{F}_{b}`$-measurable tests before integration. A later joint success indicator generally fails this requirement. In comparing two entrance energies, first integrate their separate conditional bounds. Then compare the entrance quantities deterministically on the retained intersection and charge the complement by a deterministic cap times its **unconditional** probability. The cap and probability must be for the same torus and cover the number of tests being used.

At the start of a stage with no further replacements one can preassign the true endpoint $`R`$ in the physical array, but $`R`$ itself is absent from the exposed filtration. For deterministic step variances $`v_{j}`$ summing to $`q`$, let $`Y_{j}`$ be independent centered normals with these variances, independent of $`R\sim N(0,q)`$ given the entrance record. Reveal only

```math
X_{j}=Y_{j}+\frac{v_{j}}{q}\left(R-\sum_{k}Y_{k}\right)
```

in order. Their covariance is $`\delta_{ij}v_{j}`$ and their sum is $`R`$. Conditional on the entrance record they are jointly Gaussian and independent. Revealing the individual $`Y_{j}`$ as well would disclose the bridge correction at the first positive step and invalidate the later innovation calculation. This is a different filtration from the one used before the local proposal decisions.

## 5. Which Gaussian increments are fresh?

Fix the record at the start of the stage. Take an arbitrary deterministic partition of the remaining variance $`q`$ into lengths $`v_{i}`$. For a test vector $`u`$ write $`c_{u}=q^{-1}\sum_{i} v_{i} u_{i}`$. For the increments in §4 the exact pathwise identity is

```math
\sum_{i} u_{i} X_{i} = c_{u} R+\sum_{i}(u_{i}-c_{u})Y_{i}.
```

For any two tests $`u,w`$ their conditional covariance is therefore

```math
q c_{u} c_{w} +\sum_{i} v_{i}(u_{i}-c_{u})(w_{i}-c_{w})
 =\sum_{i} v_{i} u_{i} w_{i}.
```

All entries come from a jointly Gaussian vector conditionally on the entrance. Thus increments on disjoint intervals are independent, including the remaining tail after any deterministic partition time. The all-ones test sums to the true endpoint. The same computation applies to equally spaced increments within a tile proposal.

For the continuous variance clock, fix a deterministic time $`s`$. Linear combinations of increments after $`s`$ are independent of every finite collection of combined path observations through $`s`$, by taking a common refinement. Rational observations together with $`s`$ generate that past by continuity. Independence extends to the generated sigma-field by the monotone class theorem. Completion changes no conditional integrals. To include the right-continuous past, start subsequent increments at $`s+1/n`$ for large $`n`$ and pass to the limit in bounded continuous tests. This gives Brownian drivers with respect to the joint past of all **combined** paths and the entrance record. No conditioning on survival to the end of the interval is involved. At a first contact, stopping the adapted integrals suffices. The construction needs no assertion that a Gaussian law survives after conditioning on a future successful contact test.

As a negative control, keep a common $`R`$ across two branches whose auxiliary arrays are independent of each other and of $`R`$. Given the prefix, two tests on possibly different partitions now have cross covariance $`q c_{u} c'_{w}`$. For intervals of positive lengths $`a,b`$ this equals $`ab/q > 0`$. For instance the conditional mean of the first interval given the second interval's value $`z`$ is $`(a/q)z`$. Consequently a shared endpoint does not justify a joint filtration containing the other branch's progress. Separate records for separate marginal estimates are sufficient. The product continuation in §4 also makes the cross covariance zero. This last construction only applies where the comparison needs common **observations** and correct marginal laws. It would not give a pathwise comparison on the same completed physical sample.

## 6. Formal scope

[RejectionKernel.lean](RejectionKernel.lean) checks (1) for finite laws, including the two marginals, preservation of the hidden tail and the transfer of a weighted bound given a per-record averaging inequality. [BridgeNoise.lean](BridgeNoise.lean) checks the finite covariance identities and the shared-endpoint obstruction. Gaussian integration and the path filtration are treated in the text.

[BirthSlots.lean](BirthSlots.lean) supplies a way to bound counts of exceptional events. Index possible rejections by a fixed finite list. At each step suppose the conditional probability of marking the index is bounded above by a deterministic probability for that index. For any increasing function of the marked set, backwards induction replaces each conditional probability by its upper bound. The resulting independent experiment dominates the adaptive one. Products of increasing indicators depending on disjoint sets of indices then factor in the independent experiment. A union bound over alternative lists gives the estimate in `witness_bound`. The construction of disjoint witnesses and the one-step conditional probability bounds for a specific model remain separate tasks.
