# Global optimality for prediction-based objectives

[Correctness.lean](Correctness.lean) contains the main theorems for the unpruned
search. This guide uses the notation of [`hodt.tex`](../../../../papers/ohdt/hodt.tex)
and [Theorems 6 and 7](../../../../papers/ohdt/hodt.pdf#page=18). Lean names omit
the namespace `Odt`. The [notation table](../../../notation.md) maps each definition
to the paper.

| Objective and split family | Existence and global optimality | Given `odt … = some t` |
| --- | --- | --- |
| 0–1 loss, affine | `odt_correct` | `odt_correct_of_some` |
| Arbitrary $F$, affine | `odt_predictive_correct` | `odt_predictive_correct_of_some` |
| Arbitrary $F$, shared $\phi$ | `odt_hypersurface_correct` | `odt_hypersurface_correct_of_some` |
| Arbitrary $F$, polynomials of degree $1$ through $r$ | `odt_polynomial_correct` | `odt_polynomial_correct_of_some` |

Steps 1–3 establish search coverage. Step 4 identifies the value of each candidate.
Step 5 combines them to prove affine optimality. Steps 6–7 transfer that result
to feature maps and polynomials.

| Folder | What it proves |
| --- | --- |
| [Geometry](Geometry/) | How to choose and perturb data-defined hyperplanes |
| [Representation](Representation/) | How to preserve training predictions with exactly $K$ splits |
| [Search](Search/) | Which candidates are generated and how the two minima combine |
| [Scoring](Scoring/) | Natural-valued scores and the rank encoding |
| [predictive-losses](predictive-losses/) | Shared labels, simultaneous routing, exact $S_F$, and global comparison |
| [Poly-hypersurfaces](Poly-hypersurfaces/) | Feature substitution, monomial count, and polynomial equivalence |

## Statement

Let $\mathit{xs}=((x_i,y_i))_{i=1}^{N}$, with $x_i\in\mathbb R^D$, $y_i\in\mathcal Y$
and $[N]=\{1,\ldots,N\}$. Assume affine general position, $2\le D<N$, $0\le K<N$
and $\delta>0$. The paper takes $m=|\mathcal Y|\ge 2$. A finite nonempty label set
suffices here.

Write $\mathcal S_{\mathrm{size}}(K,\mathit{xs})$ for the rooted, ordered full binary
trees with exactly $K$ internal nodes and $K+1$ labeled leaves. Each split tests
$f(x)=a^\top x+b$ with $a\ne 0$. A sample goes to the positive child when $f(x)\ge 0$.
A split counts even when one child receives no samples.

Let $P(T)=(T(x_1),\ldots,T(x_N))$. By
[`predictionBased_iff`](predictive-losses/Objective.lean),
$P(T)=P(T')\Rightarrow E(T)=E(T')$ for all $T,T'$ is equivalent to
the existence of a factor $F$ with $E=F\circ P$. Given the invariance hypothesis,
`odt_correct_of_predictionBased` supplies such an $F$ and a solution.
For any fixed
$$
F:\mathcal Y^N\to\mathbb R,\qquad E(T)=F\bigl(T(x_1),\ldots,T(x_N)\bigr),
$$
and any fixed orientations of the data-defined hyperplanes, the discrete search in
$\mathit{odt}_F(K,\mathit{xs},\delta)$ returns a candidate $\hat T_{\mathrm{out}}$.
It has an admissible realization $T_{\mathrm{out}}=T_{\tilde f,c}$ satisfying
$$
\boxed{
T_{\mathrm{out}}\in\mathcal S_{\mathrm{size}}(K,\mathit{xs}),\qquad
E(T_{\mathrm{out}})=\min_{T\in\mathcal S_{\mathrm{size}}(K,\mathit{xs})} E(T).
}
$$

[`odt_predictive_correct`](Correctness.lean) proves this statement using
[`odtSpec`](../Spec/OdtSpec.lean). The expression `F ∘ predictions xs` is $E$.
Lean allows any linearly ordered value type in place of $\mathbb R$.
All sample weights, group memberships and true labels may be fixed in $F$.
For example, $F(p)=\mathbf 1[p_1\ne p_2]$ couples two samples.
[`odt_correct`](Correctness.lean) specializes the result to
$E_{01}(T)=\sum_{i=1}^N\mathbf 1[T(x_i)\ne y_i]$ and permits any nonempty
label type with decidable equality.
The comparison in step 5 also holds against **every tree with at most $K$ splits**.

### Correctness of the returned candidate

Fix $\hat T$ and use the score $S_F$ from step 4. Under the same geometric
assumptions, [`odt_predictive_correct_of_some`](Correctness.lean) states
$$
\begin{aligned}
&\operatorname{odt}(\boldsymbol A,S_F,K)=\operatorname{some}(\hat T)\\
&\quad\Longrightarrow\quad
\exists T,\quad \operatorname{Realizes}(\hat T,T)
\ \land\ \operatorname{odtSpec}(K,E,T).
\end{aligned}
$$
Here $\operatorname{odt}$ denotes Lean's discrete search, with
$S_F$ implemented by `predictiveScore F xs H`. The relation
$\operatorname{Realizes}(\hat T,T)$ uses the fixed data, oriented rules and
tolerance $\delta$. Thus the *particular* candidate returned by the search
has a realization minimizing $E$ among all size-$K$ affine trees.
For $E_{01}$, [`odt_correct_of_some`](Correctness.lean) uses
$S$ implemented by `score (predictionLoss01 xs) xs H`.

The existential theorem [`odt_correct`](Correctness.lean) gives a candidate
$\hat U$, its realization $T$, and the equation
$\operatorname{odt}(\boldsymbol A,S,K)=\operatorname{some}(\hat U)$.
Comparing the two return equations gives $\hat U=\hat T$ by `Option.eq_some_unique`.
Substitution keeps the same $T$ and its optimality proof. This uses determinism
of the return value and allows several minimizers.

## 1. From affine tests to data-defined rules

[`GeneralPosition`](Geometry/Basic.lean) uses affine interpolation on every set of at most
$D+1$ samples, with unique coefficients on $D+1$ samples. For each defining set
$I_j$ of $D$ samples, [`exists_planes`](Geometry/Basic.lean) supplies a choice of oriented
rule $f_j$ and [`Defines.exact`](Geometry/Basic.lean) gives
$$
f_j(x_i)=0\quad\Longleftrightarrow\quad x_i\in I_j.
$$
Lean represents $I_j$ by its sample indices. The corresponding hyperplanes form
$\mathcal H_D$. For $i\ne j$, $A_{ij}$ is $+1$ or $-1$ when $I_j$ lies in the
corresponding closed half-space of $f_i$, and $0$ when it straddles the plane.
Set $A_{ii}=0$. A candidate $\hat T$ is compatible with $\boldsymbol A$ if the
branch from each ancestor $i$ toward each descendant $j$ has sign $A_{ij}$.

**Distinctness follows from compatibility.** A repeated rule on one path would
require $A_{ii}=\pm1$. Repetitions in opposite subtrees would require both signs
at their lowest common ancestor. [`Compatible.nodup`](Search/Enumeration.lean) proves this
for any matrix with zero diagonal. [`Witness.distinct`](Representation/Witness.lean) applies it to
the geometric matrix.

## 2. Representation with a split budget

For a candidate $\hat T$, let $R_i(\hat T)\subseteq\mathcal L(\hat T)$ be the leaves
reachable by following strict signs and allowing either branch at a tie. Write
$\mathcal F(\hat T)=\{c:\mathcal L(\hat T)\to\mathcal Y\}$.
[`Fits`](../Spec/predictive-losses/Realization.lean) expresses reachability of predictions
$p$ on an index set $S$ using a single shared leaf labeling. On the full sample,
[`fits_iff_reachable`](predictive-losses/Leaves.lean) identifies this predicate
with the existence of $c$ and $\boldsymbol\ell$ below.

[`representation_le`](Representation/Completeness.lean) states that for every affine tree $T$
with at most $K$ splits there is a compatible $\hat T$ with exactly $K$ distinct
rules such that
$$
\exists c\in\mathcal F(\hat T),\quad
\exists\boldsymbol\ell\in\prod_{i=1}^N R_i(\hat T),\quad
\forall i\in[N],\quad c(\ell_i)=T(x_i).
$$
The candidate is chosen independently of $\delta$.
[`representation`](Representation/Completeness.lean) is the exact-size case.

The induction in [`representation_on`](Representation/Completeness.lean) works on any $S$ with
$D<|S|$ and local budget $k<|S|$. It keeps every defining set inside $S$.
It suffices that the source subtree has at most $k$ splits **or** $k+1=|S|$.

- For $|S|\ge D+2$ and $k>0$, [`split_task` and `allocate`](Representation/Partition.lean) find two
  nonempty groups $P,Q$ and divide the remaining $k-1$ splits between them.
  [`tight_pair`](Geometry/Pivot.lean), [`full_boundary` and `large_split`](Geometry/Boundary.lean)
  give a weak separator with $D$ defining points meeting both groups. Each group of
  size at least two retains a point off the plane. [`WeakSplit.reorient`](Geometry/Boundary.lean)
  and [`join_witness`](Representation/Witness.lean) allow the children to be exchanged to respect
  the fixed orientation.
- For a group $S_v$ of at most $D+1$ samples, [`label_bound`](Representation/Partition.lean)
  and the budget condition give at most $k+1$ distinct predictions. A zero budget
  needs only one leaf. Otherwise [`chain_within` and `chain`](Representation/Chain.lean) extend
  $S_v$ to a set $B$ of $D+1$ samples and use rules $B\setminus\{z_j\}$.
  At a child of $u$, choose $B\subseteq S_v\cup I_u$. Every rule contains a
  chosen point of $S_v\setminus I_u$, so the parent rule cannot recur.

## 3. Enumeration and the two minima

Up to list order, the [combination generator](../Combinations/NestedCombs.lean) gives
$$
\mathit{nestedCombs}(K,D,\mathit{xs})=\mathcal C_K
=\binom{\mathcal H_D}{K},\qquad
|\mathcal C_K|=\binom{\binom ND}{K}.
$$
The solver calls [`genDTs`](../Tree/GenDTs.lean). The empty configuration gives
one leaf. For a nonempty configuration, [`genDTs_eq`](Search/Generation.lean)
proves the paper's recursive equation with the fixed training data suppressed
$$
\mathit{genDTs}(\mathit{rs})=
\operatorname{concat}\left[
\mathit{updates}_{\boldsymbol A}(r,\mathit{rs}\setminus r)
\mid (r,\mathit{rs}\setminus r)\leftarrow\mathit{candidates}(\mathit{rs})
\right].
$$
Each block inserts $r$ **last** into all trees generated from the remaining
rules and drops failed insertions. Leaves carry `Unit` until scoring.

[`mem_genDTs_iff_perm` and `mem_genDTs`](Search/Generation.lean) identify
membership with successful insertion along some permutation, for any rule list.
The key step splits an order into a prefix and its final rule.
[`genDTs_perm_of_mem_nestedCombs`](Search/Enumeration.lean) also proves that
`genDTs` and `genDTsPerm` give the same multiplicity for each tree in every
enumerated configuration. Their list orders can differ. The first tied tree
may therefore change, while the minimum score is preserved.

For each $\mathit{rs}\in\mathcal C_K$, every compatible candidate using precisely
those rules once occurs in $\mathit{genDTs}(\mathit{rs})$, the paper's abbreviation
for $\mathit{genDTs}_{\mathrm{vec}}(\mathit{xs},\mathit{rs})$.
[`insert_preorder`, `configuration_complete` and `enumeration`](Search/Enumeration.lean)
prove this by inserting the root, then the positive subtree, then the negative
subtree. Thus [`Witness.generated`](Representation/Witness.lean) puts the candidate from step 2
in the search.

Apply step 2 to a constant leaf. This gives a generated size-$K$ candidate even
when $K=0$. [`Generated.exists_odt`](Search/Decomposition.lean) therefore guarantees a
result. [`odt_generated` and `decomposition`](Search/Decomposition.lean) show that the
result is generated and minimizes the score across configurations. For the
objective in step 4 this gives
$$
S_F(\hat T_{\mathrm{out}})=
\min_{\mathit{rs}\in\mathcal C_K}
\min_{\hat T\in\mathit{genDTs}(\mathit{rs})} S_F(\hat T).
$$
The inner minimum is the choice made by $\mathit{sodt}_{\mathrm{vec},F}$.
Skipping empty configurations implements $\min\varnothing=+\infty$.

## 4. Exact candidate evaluation

Fix $\hat T$. At each $v\in\mathcal V(\hat T)$, [`perturb`](Geometry/Perturbation.lean)
realizes any prescribed signs on $B_v=\{i:f_v(x_i)=0\}$ while preserving every
strict training sign. The perturbed split has nonzero normal, no training ties and
$\|(\tilde a_v,\tilde b_v)-(a_v,b_v)\|_2<\delta$. These conditions define the
admissible tuples $\tilde f\in\mathcal A_\delta(\hat T)$.

[`simultaneous_realization`](predictive-losses/Routing.lean) applies this perturbation
at each node. For any fixed $c$ and $\boldsymbol\ell\in\prod_i R_i(\hat T)$, it
produces one admissible tree routing every $x_i$ to the prescribed $\ell_i$.
[`Routes`](../Spec/predictive-losses/Routing.lean) distinguishes leaves with
equal labels and preserves the labels of unused leaves.

[`realization` and `Realizes.fits`](Representation/Realization.lean) give
`fits_iff_realizes`. A vector $p$ is feasible exactly when some admissible
realization predicts $p$. Thus [`predictiveScore_leaves` and
`predictiveScore_exact`](predictive-losses/Objective.lean) prove equations
(21) and (22) of Theorem 6
$$
\begin{aligned}
S_F(\hat T)
&=\min_{c\in\mathcal F(\hat T)}
  \min_{\boldsymbol\ell\in\prod_{i=1}^N R_i(\hat T)}
  F\bigl(c(\ell_1),\ldots,c(\ell_N)\bigr)\\
&=\min_{\substack{\tilde f\in\mathcal A_\delta(\hat T)\\c\in\mathcal F(\hat T)}}
  E(T_{\tilde f,c}).
\end{aligned}
$$
Both statements use `IsLeast`, which proves attainment and the lower bound
against every feasible choice. [`predictiveScore`](../Spec/predictive-losses/Objective.lean)
minimizes $F$ directly over feasible prediction vectors. The vector set is
finite because $\mathcal Y$ is finite and nonempty because a constant labeling works.

### Two reductions for fixed leaf labels

[`predictiveScore_separable`](predictive-losses/Separable.lean) takes any
coordinatewise nondecreasing aggregate $G$ and attained samplewise minima.
For fixed $c$, the individual choices can all be made at once. Applying $G$
preserves the resulting lower bound. This gives both corollaries in the paper.

1. **Additive objectives.** For $F(p)=\sum_i L_i(y_i,p_i)$,
   `predictiveScore_additive` proves equation (24)
   $$
   S_F(\hat T)=\min_c\sum_{i=1}^N\min_{\ell\in R_i(\hat T)} L_i(y_i,c(\ell)).
   $$
2. **Monotone functions of errors.** For
   $F(p)=G((\mathbf 1[p_i\ne y_i])_i)$, `predictiveScore_error_indicators` proves
   $$
   S_F(\hat T)=\min_c G((e_i(c))_i),\qquad
   e_i(c)=\mathbf 1[\forall\ell\in R_i(\hat T),\ c(\ell)\ne y_i].
   $$
   Lean uses propositions ordered by implication for the two error values.

Taking the sum of errors recovers the 0–1 score
$$
S(\hat T)=\min_{c\in\mathcal F(\hat T)}
  \sum_{i=1}^N\mathbf 1[\forall\ell\in R_i(\hat T),\ c(\ell)\ne y_i].
$$

### Relation to natural-valued scores

[`score_exact`](Scoring/Score.lean) also covers natural costs on infinite
nonempty label types. On finite label types [`predictiveScore_nat`](predictive-losses/Objective.lean)
proves agreement with `score`. The older rank encoding remains available.
[`rankCost_le_iff`](Scoring/Score.lean) proves
$$
\begin{gathered}
\operatorname{rankCost}_F(p)=|\{q\in\mathcal Y^N:F(q)<F(p)\}|,\\
\operatorname{rankCost}_F(p)\le\operatorname{rankCost}_F(q)
\iff F(p)\le F(q).
\end{gathered}
$$
`score (rankCost F)` stores the minimum rank, while `predictiveScore F` stores
the value of $S_F$ in the original units of $F$.
[`rankCost_eq_score_iff`](Scoring/Score.lean) proves
that an admissible realization attains the minimum rank exactly when it minimizes
$E$ among realizations of that candidate. This preserves all ties.

## 5. Why the output is globally optimal

Take any competitor $T$ with at most $K$ splits. Steps 2 and 3 give a generated
candidate $\hat T$ that admits its training predictions. Realize the selected
candidate at its minimum score. [`optimal_of_score_bound`](predictive-losses/Comparison.lean)
combines attainment and the two inequalities
$$
\underbrace{E(T_{\mathrm{out}})=S_F(\hat T_{\mathrm{out}})}_{\text{attainment}}
\ \le\ \underbrace{S_F(\hat T)}_{\text{generated competitor}}
\ \le\ E(T).
$$
The first inequality is the two-minimum result. The second uses the predictions
of $T$ as a feasible choice in the score of $\hat T$.
[`Generated.size_eq`](Search/Enumeration.lean) and [`Realizes.size_eq`](Representation/Realization.lean)
give exactly $K$ output splits. This argument works for any minimizing candidate
and any score-attaining realization, without first assuming an optimal $T^\ast$.

[`optimal_of_predictive_pair`](Correctness.lean) gives an optimal realization
respecting **any** minimizing candidate and minimizing pair $(c,\boldsymbol\ell)$.
[`global_of_exact_score`](predictive-losses/Comparison.lean) applies the comparison
to the actual [`odt`](../Solver/Odt.lean) result. Instantiating it with
`predictiveScore_spec` gives `odt_predictive_correct` for equation (23).
Instantiating it with `score_spec` gives [`global_optimality`](Scoring/Optimality.lean)
for natural costs and any nonempty label type.
[`global_ordered` and `global_real`](Scoring/Optimality.lean) transfer it through the rank
equivalence. Independently, combining steps 2–4 gives
[`representation_realized`](Representation/Completeness.lean). For each size-$K$ source $T$, the
same generated $\hat T$ admits, for every $\delta>0$, a size-$K$ realization $T'$
with $T'(x_i)=T(x_i)$ for all $i$.

## 6. Hypersurfaces from a shared feature map

[Theorem 7](../../../../papers/ohdt/hodt.pdf#page=20) comes from the paper's
`subsections/hypersurfaces2.tex`. Fix $\phi:\mathcal X\to\mathbb R^d$ and write
$z_i=\phi(x_i)$, $\mathit{zs}=((z_i,y_i))_{i=1}^N$.
The class $\mathcal S_{\mathrm{size}}^\phi(K,\mathit{xs})$ admits every test
$a^\top\phi(x)+b\ge0$ with $a\ne0$. Its Lean specification uses
[`testSpec (FeatureSplit φ)`](../Spec/polynomial-hypersurfaces/Features.lean).
For instance, [Examples.lean](../../../Examples.lean) verifies that
$\phi(x)=(x_1,x_1x_2)$ turns $x_1x_2\ge t$ into $z_2\ge t$.

1. [`uses_featureSplit_iff`](Poly-hypersurfaces/Lifting.lean) proves that every
   tree in this family has the form $U\circ\phi$ for an affine tree $U$.
   `size_pullback` preserves its size and `testPredict_pullback` gives
   $(U\circ\phi)(x)=U(\phi(x))$ on **every** input, including ties.
2. `attainable_predictions_iff` gives equation (25), by membership of each vector
   $p\in\mathcal Y^N$ in the two sets
   $$
   \begin{aligned}
   &\{(T(x_i))_i:T\in\mathcal S_{\mathrm{size}}^\phi(K,\mathit{xs})\}\\
   &\quad=\{(U(z_i))_i:U\in\mathcal S_{\mathrm{size}}(K,\mathit{zs})\}.
   \end{aligned}
   $$
3. Assume $2\le d<N$, $K<N$, $\delta>0$ and affine general position of
   **the transformed inputs** $z_i$. Apply step 5 to $\mathit{zs}$, with
   $E_\phi(U)=F((U(z_i))_i)$. The defining sets contain $d$ inputs and
   $\delta$ controls perturbations of the feature-space coefficients.
   [`optimal_pullback`](Poly-hypersurfaces/Lifting.lean) transfers optimality.
   Thus [`odt_hypersurface_correct`](Correctness.lean) gives an admissible
   $U^\ast$ realizing the selected candidate such that
   $$
   E(U^\ast\circ\phi)
   =\min_{T\in\mathcal S_{\mathrm{size}}^\phi(K,\mathit{xs})}E(T).
   $$

## 7. Polynomial hypersurfaces

For $x\in\mathbb R^D$, use the lift
$$
\phi_r(x)=(x^\alpha)_{1\le|\alpha|\le r},\qquad
d=\binom{D+r}{r}-1.
$$
[`mem_monomialIndices` and `polyDim_eq`](Poly-hypersurfaces/Monomials.lean)
prove the index set and dimension formula. The coordinates use one fixed order.
For $D=r=2$, the five monomials are $x_1,x_2,x_1^2,x_1x_2,x_2^2$.

[`polynomial_split_iff`](Poly-hypersurfaces/Polynomial.lean) proves equality of
the two families of score functions on all inputs. A polynomial of total degree
between $1$ and $r$ has a nonzero vector of nonconstant coefficients, and its
constant coefficient supplies $b$. Conversely, $a\ne0$ makes the polynomial
with those coefficients nonconstant. Substituting this equivalence in step 6
gives [`odt_polynomial_correct`](Correctness.lean) under the same lifted
dimension and general-position assumptions. The conclusion ranges over all
size-$K$ trees with nonconstant polynomial splits of degree at most $r$.

**Scope.** Lean's `odt` selects the first tied candidate. The mathematical score
is noncomputable and the proof establishes existence of a realizing tree.
Representation may change a competitor's topology. Realization preserves the
selected candidate's topology, and feature substitution preserves the realized
tree's topology. Numerical implementation and pruning are outside these proofs.
