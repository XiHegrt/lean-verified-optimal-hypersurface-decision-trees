# HODT Mathematical Notation and Lean Names

The notation follows the [paper](../papers/ohdt/hodt.tex), including its extensions to prediction-based objectives and polynomial splits. The tables omit the `Odt` namespace. Whenever a definition is added, update these tables as well; see the [development rules](../../Agent.md).

## Data, rules, and trees

| Paper notation | Lean | Meaning |
|---|---|---|
| $N,D,K$ | `n d k : ℕ` | Number of samples, feature dimension, and number of internal nodes. The paper assumes $2 \le D < N$ and $0 \le K < N$. |
| $i \in [N]$ | `i : Fin n` | The paper's sample $i$ has Lean index $i-1$. |
| $x_i \in \mathbb R^D$ | `x : Fin d → ℝ` | Feature vector of one sample. |
| $\mathcal Y,y_i,m$ | `Y : Type`, `y : Y`, `Fintype.card Y` | Class type, label, and number of classes. Counting requires `[Fintype Y]`; the paper assumes $m\ge2$. |
| $\mathit{xs}$ | `xs : Dataset n d Y` | Training dataset, represented as `Fin n → (Fin d → ℝ) × Y`. |
| $I_j, h_j \in \mathcal H_D$ | `r : DataRule n d` | A rule represented by a set $I_j$ of exactly $d$ distinct indices. Its geometric interpretation depends on fixed data and affine general position. |
| $f(x)=a^\top x+b$ | `r : AffineRule d` | A general affine test, with `r.a`, `r.b`, and the nonzero proof `r.nonzero`. |
| $A_{ij}$ | `A : Ancestry n d`, `A ri rj : Direction` | $+1,-1,0$ correspond to `.positive`, `.negative`, and `.incompatible`. |
| $\mathrm{DL},\mathrm{DN}$ | `Tree.leaf y`, `Tree.node pos r neg` | The generic type is `Tree R Y`; the positive subtree comes first and the negative subtree second. |
| $\hat T$ | `DataTree n d Unit` | An unlabeled candidate tree, with leaves `.leaf ()`. |
| $(\hat T,c)$ | `DataTree n d Y` | A candidate tree with labeled leaves. |
| $T,T',T_{\tilde f,c}$ | `AffineTree d Y` | General affine trees and perturbed trees share a type; their perturbation relation is proved separately. |

A `DataRule` is an unoriented set. The ancestry relation $\boldsymbol A$ and sample signs are computed after orientations are fixed. A candidate tree permits either branch at a boundary, while a general affine tree takes the positive branch when $f(x)=0$. The tree type encodes only structure and labels; node count, rule distinctness, and routing properties are proved separately.

## Original problem specification

| Paper notation | Lean | Meaning |
|---|---|---|
| $K$ | `Tree.size t` | Number of internal nodes, including splits with an empty training branch. |
| $f(x), T(x)$ | `AffineRule.eval r x`, `predict x t` | Affine value and tree prediction. |
| $(T(x_1),\ldots,T(x_N))$ | `predictions xs T` | Prediction vector of $T$ on the training set; the objective is `F ∘ predictions xs`. |
| $E_{01}(T)$ | `loss01 xs t` | Number of misclassified samples. |
| $F(p)=\sum_{i=1}^N\mathbf 1[p_i\ne y_i]$ | `predictionLoss01 xs p` | Misclassification count for a prediction vector, used to score candidates. Applying it to `predictions xs T` gives `loss01 xs T`. |
| $T \in \arg\min_{U \in \mathcal S_{\mathrm{size}}(K,\mathit{xs})} E(U)$ | `odtSpec k objective t` | A minimizer among affine trees with exactly $k$ internal nodes; ties are allowed. |

In the [specification](function-def/Odt/Spec/OdtSpec.lean), `objective` already incorporates the fixed training data. The 0–1 loss specification is `odtSpec k (loss01 xs) t`. General position and size bounds are used in the algorithm's correctness proof.

## Algorithm

| Paper notation | Lean | Meaning |
|---|---|---|
| $\mathit{kcombs}_K$ | `kcombs k xs` | Enumerates combinations while preserving input order. |
| Auxiliary conversion | `toRule` | Converts an enumerated list of indices into a defining-point set of exactly $d$ elements for `genSplits`. |
| $\mathcal H_D$ | `genSplits n d` | Enumerates all defining-point sets. |
| $\mathit{nestedCombs}_{K,D}(\mathit{xs})=\mathcal C_K$ | `nestedCombs n d k` | Enumerates configurations, each represented by `rs : List (DataRule n d)`. |
| $\mathit{update}_{\boldsymbol A}$ | `update A r t` | Inserts a rule, returning `none` on failure. |
| $\mathit{candidates}(\mathit{rs})$ | `candidates rs` | Pairs each possible last rule $r$ with $\mathit{rs}\setminus r$, preserving list order. |
| $\mathit{updates}_{\boldsymbol A}(r,\mathit{rs},\mathit{xs})$ | `updates A r (genDTs A rs)` | Inserts $r$ into each smaller candidate. `filterMap` implements $\mathit{catMaybes}$ after insertion. |
| Auxiliary recursion | `genDTsAux A k rs` | Implements the recursion on the remaining length $k$. Each recursive call removes one rule. |
| $\mathit{genDTs}_{\mathrm{vec}}(\mathit{xs},\mathit{rs})$ | `genDTs A rs` | Starts with $k=\mathrm{length}(\mathit{rs})$. Concatenates results grouped by the last insertion. Leaves carry `Unit` during generation. |
| Auxiliary enumeration by insertion order | `genDTsPerm A rs` | Tries all permutations with `insertAll`. `genDTs_perm` proves matching multiplicities for configurations with distinct rules. |
| Insertion order | `insertAll A order` | Inserts rules in order starting from a single leaf; returns `none` if any insertion fails. |
| $S(\hat T)$ | `score cost xs H t` | Minimum natural-number cost of a reachable prediction vector; the nonempty class type may be infinite. Use `cost := predictionLoss01 xs` for 0–1 scoring. |
| $\mathit{sodt}_{\mathrm{vec},F}$ | `sodt A score rs` | Selects a minimum-score candidate in one configuration. `score : DataTree n d Unit → β` supports any linearly ordered `β`. |
| Discrete search in $\mathit{odt}_F$ | `odt A score k` | Selects a minimum among configuration results and returns `Option (DataTree n d Unit)`, choosing the first on ties. The paper's full solver also realizes the selected candidate as an affine tree; affine realization is supplied by an existence theorem in Lean. |

## Arbitrary prediction-based objectives

The [definitions](function-def/Odt/Spec/predictive-losses/) and [supporting lemmas](function-def/Odt/Proof/predictive-losses/) correspond to the paper's exact candidate evaluation theorem and its corollaries. With training data fixed, write $P(T)=(T(x_i))_{i=1}^N$. The objective value type `β` may be $\mathbb R$.

| Paper notation | Lean | Meaning |
|---|---|---|
| $P(T)=P(T')\Rightarrow E(T)=E(T')$ | `PredictionBased P E` | Equal prediction vectors imply equal objective values. `predictionBased_iff` gives the equivalent form $E=F\circ P$ when the codomain is nonempty. |
| $F:\mathcal Y^N\to\mathbb R$ | `F : (Fin n → Y) → β` | May use fixed labels, weights, and group memberships; additivity and monotonicity are not required. |
| $\mathcal L(\hat T)$ | `Leaf t` | Type of leaf positions; positions in the two subtrees are disjoint. |
| $\ell\in R_i(\hat T)$ | `Reachable xs H t i a` | `a` is a reachable leaf for sample $i$. Either branch is permitted when the original split value is zero. |
| $c:\mathcal L(\hat T)\to\mathcal Y,\ \boldsymbol\ell\in\prod_i R_i(\hat T)$ | `c : Leaf t → Y`, `l : Fin n → Leaf t`, `∀ i, Reachable xs H t i (l i)` | All samples share one leaf labeling; the prediction vector is `fun i ↦ c (l i)`. |
| $T_{\tilde f,c}$ routes according to $\boldsymbol\ell$ | `Routes xs t T c L` | `T` labels all leaves according to `c`, and `L i a` requires sample $i$ to reach leaf `a`. Set `L := fun i a ↦ l i = a` to specify a complete routing. |
| $S_F(\hat T)=\min_c\min_{\boldsymbol\ell\in\prod_iR_i(\hat T)} F((c(\ell_i))_i)$ | `predictiveScore F xs H t` | The finite minimum in the paper's general score, for a finite nonempty class type. `predictiveScore_exact` proves the realization identity while preserving the original objective values. |

`predictiveScore_additive` gives the additive-objective formula. For the 0–1 loss corollary, $e_i(c)=\mathbf1[\forall\ell\in R_i(\hat T),\ c(\ell)\ne y_i]$ is represented in `predictiveScore_error_indicators` by a proposition: false corresponds to 0 and true to 1, ordered by implication.

## Shared feature maps and polynomial hypersurfaces

The [definitions](function-def/Odt/Spec/polynomial-hypersurfaces/) and [supporting lemmas](function-def/Odt/Proof/Poly-hypersurfaces/) formalize the shared-feature-map and polynomial-split extension. The map $\phi:\mathcal X\to\mathbb R^d$ is shared by all nodes. General position and $2\le d<N$ apply to the transformed inputs; $\delta$ measures changes to affine coefficients in feature space.

| Paper notation | Lean | Meaning |
|---|---|---|
| $((\phi(x_i),y_i))_{i=1}^N$ | `liftDataset φ xs` | Transforms only the inputs, retaining labels and sample order. |
| Tree $T$ on $\mathcal X$ | `TestTree X Y` | Internal nodes store functions $f:\mathcal X\to\mathbb R$; leaves store labels. |
| $f(x)=a^\top\phi(x)+b,\ a\ne0$ | `FeatureSplit φ f` | An affine rule with nonzero normal gives the same score on every input. |
| All node tests of $T$ belong to a given family | `Tree.Uses P T` | Requires `P f` for every internal node function `f`; leaves are unrestricted. |
| $U\circ\phi$ | `pullback φ U` | Substitutes $\phi(x)$ at every node, preserving ordered tree structure and leaf labels. |
| $T(x)$ | `testPredict x T` | Takes the positive branch when $f(x)\ge0$, including equality. |
| $(T(x_i))_{i=1}^N$ | `testPredictions xs T` | Predictions on the original inputs. Predictions in feature space are `predictions (liftDataset φ xs) U`. |
| $T\in\arg\min_{V\in\mathcal S_{\mathrm{size}}^\phi(K,\mathit{xs})}E(V)$ | `testSpec (FeatureSplit φ) k E T` | `testSpec P k E T` requires rules in `P`, exactly $K$ internal nodes, and minimality among trees of the same size and rule family. |
| $\{\alpha\in\mathbb N^D:1\le\lvert\alpha\rvert\le r\}$ | `monomialIndices D r` | Multi-indices of all nonconstant monomials; the intercept supplies the constant term. |
| $d=\binom{D+r}{r}-1$ | `polyDim D r` | Feature dimension; `polyDim_eq` proves the counting formula. |
| $j\mapsto\alpha_j$ | `monomialIndex D r` | Auxiliary bijection fixing a common coordinate order for monomials and coefficient vectors. |
| $\phi_r(x)_j=x^{\alpha_j}=\prod_i x_i^{(\alpha_j)_i}$ | `polynomialFeatures D r x j` | Constructs the $j$th polynomial feature from the original $D$-dimensional input. |
| $f(x)=p(x),\ 1\le\deg p\le r$ | `PolynomialSplit r f` | A real polynomial with total degree in the stated range. `polynomial_split_iff` proves equivalence to `FeatureSplit (polynomialFeatures D r) f`. |

## Examples

| Purpose | Lean | Meaning |
|---|---|---|
| Test failed insertion | `blocked` | Test matrix in which every pair of rules is incompatible. |
| Test successful insertion | `allowed` | Test matrix that always permits insertion along the positive branch. |

## Correctness proofs

| Paper notation | Lean | Meaning |
|---|---|---|
| Ancestor-first permutation | `Tree.preorder t` | Rule sequence in root, positive-subtree, negative-subtree order. |
| Compatible with $\boldsymbol A$ | `Compatible A t` | Every descendant's branch agrees with the ancestry matrix. |
| Candidate search space | `Generated A k t` | At least one enumerated configuration generates `t`. |
| $(a,b)$ | `Coeff d`, `AffineRule.coeff` | Coefficient pair; the normal vector may be zero for auxiliary interpolation functions. |
| $f(x_i)$ | `valAt xs f i` | Affine value of a coefficient pair at sample $i$. |
| Affine general position | `GeneralPosition xs` | Arbitrary affine interpolation is possible on at most $d+1$ samples, with unique coefficients on $d+1$ points. |
| $f_I$ | `H : Planes n d`, `Defines xs H` | Each defining-point set is assigned an oriented affine rule that vanishes at its defining points. |
| $\delta$-admissible perturbation | `Admissible xs δ f g` | The squared coefficient change is less than $\delta^2$, strict signs are preserved, and no sample lies on the new boundary. |
| Reachable prediction vector | `Fits xs H p t S` | Samples in `S` can obtain predictions `p` along permitted branches, with a shared label for samples reaching the same leaf. |
| $T_{\tilde f,c}$ | `Realizes xs H δ t u` | Affine tree `u` has the same shape as candidate `t`, with admissible perturbations at each node. |
| Weak separation | `WeakSplit xs P Q f` | $f$ is nonnegative on $P$ and nonpositive on $Q$. |
| Defining-point selection condition | `Room P I` | $I$ intersects $P$, and if $P$ contains at least two samples, some sample of $P$ lies outside $I$. |
| $\boldsymbol A$ | `ancestry xs H` | Computes the ancestry matrix from oriented hyperplanes, with incompatible diagonal entries. |
| Witness for the representation theorem | `Witness xs H p S k t` | Tree `t` attains predictions `p` on `S`, is compatible with the ancestry matrix, and has $k$ internal nodes. Rule distinctness follows from compatibility and $A_{ii}=0$ (`Witness.distinct`). |
| Order-preserving encoding of $F$ | `rankCost F p` | Number of prediction vectors strictly better than $p$; applies to finite class types and any linearly ordered codomain, including the reals. |

The main theorems are in [Correctness.lean](function-def/Odt/Proof/Correctness.lean); their proof dependencies are in [statements.md](function-def/Odt/Proof/statements.md).
