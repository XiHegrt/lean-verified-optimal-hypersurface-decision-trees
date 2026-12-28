import Odt.Proof.Scoring.Optimality
import Odt.Proof.«predictive-losses».Separable
import Odt.Proof.«Poly-hypersurfaces».Lifting
import Odt.Proof.«Poly-hypersurfaces».Polynomial

/-!
# Correctness of `odt` for 0–1 loss

Use `odt_correct` to obtain a candidate and an optimal realization.
Use `odt_correct_of_some` when the returned candidate is already known.
-/

namespace Odt

variable {n d k : ℕ} {Y : Type} {xs : Dataset n d Y} {H : Planes n d} {δ : ℝ} [Nonempty Y]

theorem odt_correct [DecidableEq Y] (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n)
    (hk : k < n) (defn : Defines xs H) (hδ : 0 < δ) :
    ∃ t T, odt (ancestry xs H) (score (predictionLoss01 xs) xs H) k = some t ∧
      Realizes xs H δ t T ∧ odtSpec k (loss01 xs) T := by
  obtain ⟨t, T, ht, hr, _, hs⟩ := global_optimality gp hd hn hk defn hδ (predictionLoss01 xs)
  exact ⟨t, T, ht, hr, hs⟩

/-- The candidate returned by the 0–1 solver admits a globally optimal realization. -/
theorem odt_correct_of_some [DecidableEq Y] (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n)
    (hk : k < n) (defn : Defines xs H) (hδ : 0 < δ) {t : DataTree n d Unit}
    (ht : odt (ancestry xs H) (score (predictionLoss01 xs) xs H) k = some t) :
    ∃ T, Realizes xs H δ t T ∧ odtSpec k (loss01 xs) T := by
  obtain ⟨u, T, hu, hr, hs⟩ := odt_correct gp hd hn hk defn hδ
  obtain rfl := Option.eq_some_unique hu ht
  exact ⟨T, hr, hs⟩

/-!
# Arbitrary prediction-based objectives

Use `odt_predictive_correct` for a function of the prediction vector, or
`odt_correct_of_predictionBased` when the objective is given on trees.
-/

variable {β : Type} [LinearOrder β] [Fintype Y]

section Predictive

variable (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n) (hk : k < n)
  (defn : Defines xs H) (hδ : 0 < δ)
include gp hd hn hk defn hδ

/-- Theorem 6 allows any minimizing candidate and any pair attaining its leaf score. -/
theorem optimal_of_predictive_pair (F : (Fin n → Y) → β) {t : DataTree n d Unit}
    (gen : Generated (ancestry xs H) k t)
    (best : ∀ u, Generated (ancestry xs H) k u →
      predictiveScore F xs H t ≤ predictiveScore F xs H u)
    (c : Leaf t → Y) (l : Fin n → Leaf t) (hl : ∀ i, Reachable xs H t i (l i))
    (he : F (fun i ↦ c (l i)) = predictiveScore F xs H t) :
    ∃ T, Realizes xs H δ t T ∧ Routes xs t T c (fun i a ↦ l i = a) ∧
      odtSpec k (F ∘ predictions xs) T := by
  obtain ⟨T, hr, routes, hp⟩ := simultaneous_realization gp defn hδ c l hl
  obtain ⟨size, lower⟩ := optimal_of_score_bound gp hd hn hk defn (F := F)
    (s := predictiveScore F xs H) (fun h ↦ (predictiveScore_spec F xs H _).2 ⟨_, h, rfl⟩)
    gen best hr ((congrArg F hp).trans he)
  exact ⟨T, hr, routes, size, fun V hV ↦ lower V hV.le⟩

/-- The unpruned search minimizes an arbitrary function of the training predictions. -/
theorem odt_predictive_correct (F : (Fin n → Y) → β) :
    ∃ t T, odt (ancestry xs H) (predictiveScore F xs H) k = some t ∧
      Realizes xs H δ t T ∧ odtSpec k (F ∘ predictions xs) T := by
  obtain ⟨t, T, ht, hr, _, hs⟩ :=
    global_of_exact_score gp hd hn hk defn hδ (predictiveScore_spec F xs H)
  exact ⟨t, T, ht, hr, hs⟩

/-- Correctness for the particular candidate returned using the predictive score. -/
theorem odt_predictive_correct_of_some (F : (Fin n → Y) → β) {t : DataTree n d Unit}
    (ht : odt (ancestry xs H) (predictiveScore F xs H) k = some t) :
    ∃ T, Realizes xs H δ t T ∧ odtSpec k (F ∘ predictions xs) T := by
  obtain ⟨u, T, hu, hr, hs⟩ := odt_predictive_correct gp hd hn hk defn hδ F
  obtain rfl := Option.eq_some_unique hu ht
  exact ⟨T, hr, hs⟩

/-- A tree objective invariant under agreement on the sample supplies its own factor F. -/
theorem odt_correct_of_predictionBased {E : AffineTree d Y → β}
    (hE : PredictionBased (predictions xs) E) :
    ∃ F, E = F ∘ predictions xs ∧ ∃ t T, odt (ancestry xs H) (predictiveScore F xs H) k = some t ∧
      Realizes xs H δ t T ∧ odtSpec k E T := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  haveI : Nonempty β := ⟨E (.leaf y)⟩
  obtain ⟨F, rfl⟩ := (predictionBased_iff _ _).mp hE
  exact ⟨F, rfl, odt_predictive_correct gp hd hn hk defn hδ F⟩

end Predictive

/-!
# Hypersurface and polynomial tests

The search returns a candidate in feature space. The specification compares its
pullback with all size-k trees in the specified family on the original inputs.
-/

section Hypersurfaces

variable {X : Type} {φ : X → Fin d → ℝ} {data : Fin n → X × Y}
  (gp : GeneralPosition (liftDataset φ data)) (hd : 2 ≤ d) (hn : d < n) (hk : k < n)
  (defn : Defines (liftDataset φ data) H) (hδ : 0 < δ) (F : (Fin n → Y) → β)
include gp hd hn hk defn hδ

/-- Theorem 7. All nodes use the same lift and general position is required in feature space. -/
theorem odt_hypersurface_correct :
    let zs := liftDataset φ data
    ∃ t U, odt (ancestry zs H) (predictiveScore F zs H) k = some t ∧
      Realizes zs H δ t U ∧
      testSpec (FeatureSplit φ) k (F ∘ testPredictions data) (pullback φ U) := by
  obtain ⟨t, U, ht, hr, hs⟩ := odt_predictive_correct gp hd hn hk defn hδ F
  exact ⟨t, U, ht, hr, optimal_pullback (fun _ ↦ Iff.rfl) hs⟩

theorem odt_hypersurface_correct_of_some {t : DataTree n d Unit}
    (ht : let zs := liftDataset φ data
          odt (ancestry zs H) (predictiveScore F zs H) k = some t) :
    ∃ U, Realizes (liftDataset φ data) H δ t U ∧
      testSpec (FeatureSplit φ) k (F ∘ testPredictions data) (pullback φ U) := by
  obtain ⟨U, hr, hs⟩ := odt_predictive_correct_of_some gp hd hn hk defn hδ F ht
  exact ⟨U, hr, optimal_pullback (fun _ ↦ Iff.rfl) hs⟩

end Hypersurfaces

section Polynomials

variable {D r : ℕ} {data : Dataset n D Y} {planes : Planes n (polyDim D r)}
  (gp : GeneralPosition (liftDataset (polynomialFeatures D r) data)) (hd : 2 ≤ polyDim D r)
  (hn : polyDim D r < n) (hk : k < n)
  (defn : Defines (liftDataset (polynomialFeatures D r) data) planes)
  (hδ : 0 < δ) (F : (Fin n → Y) → β)
include gp hd hn hk defn hδ

/-- Global optimality among all nonconstant polynomial tests of total degree at most r. -/
theorem odt_polynomial_correct :
    let φ := polynomialFeatures D r
    let zs := liftDataset φ data
    ∃ t U, odt (ancestry zs planes) (predictiveScore F zs planes) k = some t ∧
      Realizes zs planes δ t U ∧
      testSpec (PolynomialSplit r) k (F ∘ testPredictions data) (pullback φ U) := by
  obtain ⟨t, U, ht, hr, hs⟩ := odt_predictive_correct gp hd hn hk defn hδ F
  exact ⟨t, U, ht, hr, optimal_pullback (polynomial_split_iff r) hs⟩

theorem odt_polynomial_correct_of_some {t : DataTree n (polyDim D r) Unit}
    (ht : let zs := liftDataset (polynomialFeatures D r) data
          odt (ancestry zs planes) (predictiveScore F zs planes) k = some t) :
    ∃ U, Realizes (liftDataset (polynomialFeatures D r) data) planes δ t U ∧
      testSpec (PolynomialSplit r) k (F ∘ testPredictions data)
        (pullback (polynomialFeatures D r) U) := by
  obtain ⟨U, hr, hs⟩ := odt_predictive_correct_of_some gp hd hn hk defn hδ F ht
  exact ⟨U, hr, optimal_pullback (polynomial_split_iff r) hs⟩

end Polynomials

end Odt
