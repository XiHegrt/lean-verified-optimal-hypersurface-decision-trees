import Odt.Proof.«predictive-losses».Objective
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace Odt

variable {n d : ℕ} {Y β : Type} [Fintype Y] [Nonempty Y] [LinearOrder β]
  (xs : Dataset n d Y) (H : Planes n d) (t : DataTree n d Unit)

/-- For a fixed labeling, independent samplewise minima optimize any monotone aggregate. -/
theorem predictiveScore_separable {α : Type} [Preorder α]
    (L : Fin n → Y → α) (G : (Fin n → α) → β) (hG : Monotone G)
    (m : (Leaf t → Y) → Fin n → α)
    (hm : ∀ c i, IsLeast {s | ∃ a, Reachable xs H t i a ∧ L i (c a) = s} (m c i)) :
    IsLeast (Set.range fun c ↦ G (m c))
      (predictiveScore (fun p ↦ G (fun i ↦ L i (p i))) xs H t) := by
  have h := predictiveScore_leaves (fun p ↦ G (fun i ↦ L i (p i))) xs H t
  have lower (c : Leaf t → Y) :
      predictiveScore (fun p ↦ G (fun i ↦ L i (p i))) xs H t ≤ G (m c) := by
    choose l hl he using fun i ↦ (hm c i).1
    exact h.2 ⟨c, l, hl, congrArg G (funext he)⟩
  constructor
  · obtain ⟨c, l, hl, he⟩ := h.1
    refine ⟨c, le_antisymm (le_trans (hG ?_) he.le) (lower c)⟩
    exact fun i ↦ (hm c i).2 ⟨l i, hl i, rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact lower c

/-- Additive objectives reduce to the sum of each sample's minimum reachable loss. -/
theorem predictiveScore_additive {γ : Type} [ConditionallyCompleteLinearOrder γ]
    [AddCommMonoid γ] [AddLeftMono γ] (L : Fin n → Y → Y → γ) :
    IsLeast (Set.range fun c : Leaf t → Y ↦
      ∑ i, sInf {s | ∃ a, Reachable xs H t i a ∧ L i (xs i).2 (c a) = s})
      (predictiveScore (fun p ↦ ∑ i, L i (xs i).2 (p i)) xs H t) := by
  refine predictiveScore_separable xs H t (fun i ↦ L i (xs i).2)
    (fun e ↦ ∑ i, e i) (fun _ _ h ↦ Finset.sum_le_sum fun i _ ↦ h i) _ ?_
  intro c i
  let S := {s | ∃ a, Reachable xs H t i a ∧ L i (xs i).2 (c a) = s}
  have hf : S.Finite := (Set.finite_range (L i (xs i).2)).subset (by
    rintro _ ⟨a, _, rfl⟩
    exact ⟨c a, rfl⟩)
  obtain ⟨a, ha⟩ := exists_reachable xs H t i
  have hn : S.Nonempty := ⟨_, a, ha, rfl⟩
  exact ⟨hn.csInf_mem hf, fun _ h ↦ csInf_le hf.bddBelow h⟩

/-- In the implication order on error indicators, an unavoidable error is the minimum. -/
theorem predictiveScore_error_indicators (G : (Fin n → Prop) → β) (hG : Monotone G) :
    IsLeast (Set.range fun c : Leaf t → Y ↦
      G (fun i ↦ ∀ a, Reachable xs H t i a → c a ≠ (xs i).2))
      (predictiveScore (fun p ↦ G (fun i ↦ p i ≠ (xs i).2)) xs H t) := by
  refine predictiveScore_separable xs H t
    (fun i y ↦ y ≠ (xs i).2) G hG _ ?_
  intro c i
  constructor
  · by_cases h : ∃ a, Reachable xs H t i a ∧ c a = (xs i).2
    · obtain ⟨a, ha, he⟩ := h
      exact ⟨a, ha, propext ⟨fun hn ↦ (hn he).elim, fun h ↦ h a ha⟩⟩
    · obtain ⟨a, ha⟩ := exists_reachable xs H t i
      exact ⟨a, ha, propext ⟨fun _ b hb e ↦ h ⟨b, hb, e⟩, fun h ↦ h a ha⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ h
    exact h a ha

end Odt
