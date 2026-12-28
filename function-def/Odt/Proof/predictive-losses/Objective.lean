import Odt.Spec.«predictive-losses».Objective
import Odt.Proof.«predictive-losses».Leaves

namespace Odt
open Finset

variable {n d : ℕ} {Y β : Type}

/-- The invariance and factorization formulations of a prediction-based objective agree. -/
theorem predictionBased_iff {T : Type} [Nonempty β] (P : T → Fin n → Y) (E : T → β) :
    PredictionBased P E ↔ ∃ F, E = F ∘ P := by
  rw [← Function.factorsThrough_iff]
  exact ⟨fun h _ _ e ↦ h (congrFun e), fun h _ _ e ↦ h (funext e)⟩

variable [Fintype Y] [Nonempty Y] [LinearOrder β] (F : (Fin n → Y) → β)
  (xs : Dataset n d Y) (H : Planes n d) (t : DataTree n d Unit)

/-- The score is attained and bounds the cost of every feasible prediction vector. -/
theorem predictiveScore_spec :
    IsLeast (F '' {p | Fits xs H p t univ}) (predictiveScore F xs H t) := by
  classical
  unfold predictiveScore
  convert Finset.isLeast_min' _ _ using 1
  ext s
  simp

/-- The double minimum over leaf labelings and independent choices of reachable leaves. -/
theorem predictiveScore_leaves :
    IsLeast {s | ∃ (c : Leaf t → Y) (l : Fin n → Leaf t),
      (∀ i, Reachable xs H t i (l i)) ∧ F (fun i ↦ c (l i)) = s} (predictiveScore F xs H t) := by
  obtain ⟨⟨p, hp, he⟩, lower⟩ := predictiveScore_spec F xs H t
  obtain ⟨c, l, hl, rfl⟩ := fits_iff_reachable.mp hp
  refine ⟨⟨c, l, hl, he⟩, ?_⟩
  rintro _ ⟨a, m, hm, rfl⟩
  exact lower ⟨_, fits_iff_reachable.mpr ⟨a, m, hm, rfl⟩, rfl⟩

/-- On finite label types the natural-valued and ordered scores agree exactly. -/
theorem predictiveScore_nat (cost : (Fin n → Y) → ℕ) :
    predictiveScore cost xs H t = score cost xs H t :=
  (predictiveScore_spec cost xs H t).unique (score_spec cost xs H t)

variable {xs H} {δ : ℝ}

/-- Exact candidate evaluation in the original units of F, including all ties. -/
theorem predictiveScore_exact (gp : GeneralPosition xs) (defn : Defines xs H) (hδ : 0 < δ)
    (F : (Fin n → Y) → β) (t : DataTree n d Unit) :
    IsLeast ((F ∘ predictions xs) '' {T | Realizes xs H δ t T}) (predictiveScore F xs H t) := by
  obtain ⟨⟨p, hp, he⟩, lower⟩ := predictiveScore_spec F xs H t
  obtain ⟨T, hr, rfl⟩ := (fits_iff_realizes gp defn hδ).mp hp
  refine ⟨⟨T, hr, he⟩, ?_⟩
  rintro _ ⟨U, hu, rfl⟩
  exact lower ⟨predictions xs U, (fits_iff_realizes gp defn hδ).mpr ⟨U, hu, rfl⟩, rfl⟩

end Odt
