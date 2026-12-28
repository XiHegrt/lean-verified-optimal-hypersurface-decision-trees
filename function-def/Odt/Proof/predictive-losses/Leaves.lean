import Odt.Spec.«predictive-losses».Leaves
import Odt.Spec.«predictive-losses».Realization

namespace Odt
open Finset

variable {n d : ℕ} {Y : Type} {xs : Dataset n d Y} {H : Planes n d}
  {p : Fin n → Y} {t : DataTree n d Unit}

theorem exists_reachable (xs : Dataset n d Y) (H : Planes n d) (t : DataTree n d Unit)
    (i : Fin n) : ∃ l, Reachable xs H t i l := by
  induction t with
  | leaf => exact ⟨(), trivial⟩
  | node u r v hu hv =>
    rcases le_total 0 (valAt xs (H r).coeff i) with h | h
    · obtain ⟨l, hl⟩ := hu
      exact ⟨Sum.inl l, h, hl⟩
    · obtain ⟨l, hl⟩ := hv
      exact ⟨Sum.inr l, h, hl⟩

theorem fits_iff_labeling (S : Finset (Fin n)) :
    Fits xs H p t S ↔ ∃ c : Leaf t → Y, ∀ i ∈ S, ∃ l, Reachable xs H t i l ∧ c l = p i := by
  classical
  induction t generalizing S with
  | leaf =>
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨fun _ ↦ y, fun i hi ↦ ⟨(), trivial, (hy i hi).symm⟩⟩
    · rintro ⟨c, hc⟩
      refine ⟨c (), fun i hi ↦ ?_⟩
      obtain ⟨⟨⟩, _, he⟩ := hc i hi
      exact he.symm
  | node u r v hu hv =>
    constructor
    · rintro ⟨P, Q, cover, hp, hq, left, right⟩
      obtain ⟨a, ha⟩ := (hu P).mp left
      obtain ⟨b, hb⟩ := (hv Q).mp right
      refine ⟨Sum.elim a b, fun i hi ↦ ?_⟩
      rcases cover i hi with h | h
      · obtain ⟨l, hl, he⟩ := ha i h
        exact ⟨Sum.inl l, ⟨hp i h, hl⟩, he⟩
      · obtain ⟨l, hl, he⟩ := hb i h
        exact ⟨Sum.inr l, ⟨hq i h, hl⟩, he⟩
    · rintro ⟨c, hc⟩
      let P := S.filter fun i ↦ 0 ≤ valAt xs (H r).coeff i ∧
        ∃ a, Reachable xs H u i a ∧ c (Sum.inl a) = p i
      let Q := S.filter fun i ↦ valAt xs (H r).coeff i ≤ 0 ∧
        ∃ b, Reachable xs H v i b ∧ c (Sum.inr b) = p i
      refine ⟨P, Q, fun i hi ↦ ?_, fun _ h ↦ (mem_filter.mp h).2.1,
        fun _ h ↦ (mem_filter.mp h).2.1,
        (hu P).mpr ⟨fun a ↦ c (Sum.inl a), fun _ h ↦ (mem_filter.mp h).2.2⟩,
        (hv Q).mpr ⟨fun b ↦ c (Sum.inr b), fun _ h ↦ (mem_filter.mp h).2.2⟩⟩
      obtain ⟨a | b, hl, he⟩ := hc i hi
      · exact .inl (mem_filter.mpr ⟨hi, hl.1, a, hl.2, he⟩)
      · exact .inr (mem_filter.mpr ⟨hi, hl.1, b, hl.2, he⟩)

/-- Each training sample chooses one reachable leaf under a single shared labeling. -/
theorem fits_iff_reachable :
    Fits xs H p t univ ↔ ∃ (c : Leaf t → Y) (l : Fin n → Leaf t),
      (∀ i, Reachable xs H t i (l i)) ∧ (fun i ↦ c (l i)) = p := by
  rw [fits_iff_labeling]
  constructor
  · rintro ⟨c, hc⟩
    choose l hl he using fun i ↦ hc i (mem_univ i)
    exact ⟨c, l, hl, funext he⟩
  · rintro ⟨c, l, hl, rfl⟩
    exact ⟨c, fun i _ ↦ ⟨l i, hl i, rfl⟩⟩

end Odt
