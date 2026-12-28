import Odt.Spec.«polynomial-hypersurfaces».Features

namespace Odt

variable {n d k : ℕ} {X Y : Type} {φ : X → Fin d → ℝ} {xs : Fin n → X × Y}

/-- Every test with the shared lift is an affine test in feature space, and conversely. -/
theorem uses_featureSplit_iff (φ : X → Fin d → ℝ) (T : TestTree X Y) :
    T.Uses (FeatureSplit φ) ↔ ∃ U, pullback φ U = T := by
  induction T with
  | leaf y =>
    exact ⟨fun _ ↦ ⟨.leaf y, rfl⟩, fun _ ↦ trivial⟩
  | node l f r hl hr =>
    rw [Tree.Uses, hl, hr]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
      exact ⟨.node u a v, by rw [pullback, funext ha]⟩
    · rintro ⟨U, h⟩
      cases U with
      | leaf => contradiction
      | node u a v =>
        cases h
        exact ⟨⟨a, fun _ ↦ rfl⟩, ⟨u, rfl⟩, ⟨v, rfl⟩⟩

@[simp] theorem size_pullback (φ : X → Fin d → ℝ) (U : AffineTree d Y) :
    (pullback φ U).size = U.size := by
  induction U <;> simp_all [pullback, Tree.size]

@[simp] theorem testPredict_pullback (φ : X → Fin d → ℝ) (x : X) (U : AffineTree d Y) :
    testPredict x (pullback φ U) = predict (φ x) U := by
  induction U <;> simp_all [pullback, testPredict, predict]

@[simp] theorem testPredictions_pullback (φ : X → Fin d → ℝ) (xs : Fin n → X × Y)
    (U : AffineTree d Y) :
    testPredictions xs (pullback φ U) = predictions (liftDataset φ xs) U :=
  funext fun i ↦ testPredict_pullback φ (xs i).1 U

/-- Equation (25) of the paper, stated by membership of each prediction vector. -/
theorem attainable_predictions_iff (φ : X → Fin d → ℝ) (xs : Fin n → X × Y) (k : ℕ)
    (p : Fin n → Y) :
    (∃ T, T.Uses (FeatureSplit φ) ∧ T.size = k ∧ testPredictions xs T = p) ↔
    (∃ U, U.size = k ∧ predictions (liftDataset φ xs) U = p) := by
  constructor
  · rintro ⟨T, h, hs, hp⟩
    obtain ⟨U, rfl⟩ := (uses_featureSplit_iff φ T).mp h
    exact ⟨U, by simpa using hs, by simpa using hp⟩
  · rintro ⟨U, hs, hp⟩
    exact ⟨pullback φ U, (uses_featureSplit_iff φ _).mpr ⟨U, rfl⟩,
      by simpa using hs, by simpa using hp⟩

/-- Transfer an affine optimum to any family giving exactly the scores in the shared features. -/
theorem optimal_pullback {β : Type} [Preorder β] {P : (X → ℝ) → Prop}
    (family : ∀ f, P f ↔ FeatureSplit φ f) {U : AffineTree d Y} {F : (Fin n → Y) → β}
    (hs : odtSpec k (F ∘ predictions (liftDataset φ xs)) U) :
    testSpec P k (F ∘ testPredictions xs) (pullback φ U) := by
  rw [show P = FeatureSplit φ from funext fun f ↦ propext (family f)]
  refine ⟨(uses_featureSplit_iff φ _).mpr ⟨U, rfl⟩, (size_pullback φ U).trans hs.1,
    fun T hT hk ↦ ?_⟩
  obtain ⟨V, hV, eq⟩ := (attainable_predictions_iff φ xs k _).mp ⟨T, hT, hk, rfl⟩
  simpa only [Function.comp_apply, testPredictions_pullback, eq] using hs.2 V hV

end Odt
