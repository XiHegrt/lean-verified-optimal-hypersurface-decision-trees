import Odt.Proof.Representation.Realization
import Mathlib.Data.Fintype.Pi

namespace Odt
open Finset

variable {n d : ℕ} {Y : Type} {xs : Dataset n d Y} {H : Planes n d} {δ : ℝ}

theorem fits_constant (y : Y) (t : DataTree n d Unit) (S : Finset (Fin n)) :
    Fits xs H (fun _ ↦ y) t S := by
  refine (fits_iff_labeling S).mpr ⟨fun _ ↦ y, fun i _ ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_reachable xs H t i
  exact ⟨a, ha, rfl⟩

variable [Nonempty Y] (cost : (Fin n → Y) → ℕ)

private theorem attainable (xs : Dataset n d Y) (H : Planes n d) (t : DataTree n d Unit) :
    ∃ s, ∃ p, Fits xs H p t Finset.univ ∧ cost p = s := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨_, _, fits_constant y t _, rfl⟩

/-- Minimum cost of a reachable prediction vector. -/
noncomputable def score (xs : Dataset n d Y) (H : Planes n d) (t : DataTree n d Unit) : ℕ := by
  classical
  exact Nat.find (attainable cost xs H t)

theorem score_spec (xs : Dataset n d Y) (H : Planes n d) (t : DataTree n d Unit) :
    IsLeast (cost '' {p | Fits xs H p t univ}) (score cost xs H t) := by
  classical
  exact ⟨Nat.find_spec (attainable cost xs H t),
    fun _ h ↦ Nat.find_min' (attainable cost xs H t) h⟩

theorem score_le {p : Fin n → Y} {t : DataTree n d Unit}
    (h : Fits xs H p t Finset.univ) : score cost xs H t ≤ cost p :=
  (score_spec cost xs H t).2 ⟨p, h, rfl⟩

theorem realize_score (gp : GeneralPosition xs) (hd : Defines xs H) (hδ : 0 < δ)
    (t : DataTree n d Unit) :
    ∃ u, Realizes xs H δ t u ∧ cost (predictions xs u) = score cost xs H t := by
  obtain ⟨p, hp, he⟩ := (score_spec cost xs H t).1
  obtain ⟨u, hu, rfl⟩ := (fits_iff_realizes gp hd hδ).mp hp
  exact ⟨u, hu, he⟩

theorem score_exact (gp : GeneralPosition xs) (defn : Defines xs H) (hδ : 0 < δ)
    (F : (Fin n → Y) → ℕ) (t : DataTree n d Unit) :
    (∃ T, Realizes xs H δ t T ∧ F (predictions xs T) = score F xs H t) ∧
    ∀ U, Realizes xs H δ t U → score F xs H t ≤ F (predictions xs U) :=
  ⟨realize_score F gp defn hδ t, fun _ h ↦ score_le F (h.fits fun _ _ ↦ rfl)⟩

/-- The 0–1 loss of a prediction vector, used to score candidates before realization. -/
abbrev predictionLoss01 [DecidableEq Y] (xs : Dataset n d Y) (p : Fin n → Y) : ℕ :=
  ∑ i, if p i = (xs i).2 then 0 else 1

variable {β : Type} [LinearOrder β]

/-- Encode a real-valued objective by counting strictly better prediction vectors. -/
noncomputable def rankCost [Fintype Y] (F : (Fin n → Y) → β) (p : Fin n → Y) : ℕ :=
  (univ.filter fun q ↦ F q < F p).card

omit [Nonempty Y] in
theorem rankCost_le_iff [Fintype Y] (F : (Fin n → Y) → β) (p q : Fin n → Y) :
    rankCost F p ≤ rankCost F q ↔ F p ≤ F q := by
  have mono {p q} (h : F p ≤ F q) :
      (univ.filter fun x ↦ F x < F p) ⊆ (univ.filter fun x ↦ F x < F q) :=
    monotone_filter_right _ fun _ _ hx ↦ hx.trans_le h
  refine ⟨fun h ↦ le_of_not_gt fun lt ↦ h.not_gt ?_, fun h ↦ card_le_card (mono h)⟩
  exact card_lt_card ((ssubset_iff_of_subset (mono lt.le)).mpr ⟨q, by simp [lt], by simp⟩)

/-- A realization attains the encoded score exactly when it minimizes the original objective. -/
theorem rankCost_eq_score_iff [Fintype Y] (gp : GeneralPosition xs) (defn : Defines xs H)
    (hδ : 0 < δ) (F : (Fin n → Y) → β) {t : DataTree n d Unit} {T : AffineTree d Y}
    (hr : Realizes xs H δ t T) :
    rankCost F (predictions xs T) = score (rankCost F) xs H t ↔
      ∀ U, Realizes xs H δ t U → F (predictions xs T) ≤ F (predictions xs U) := by
  obtain ⟨⟨V, hv, eq⟩, lower⟩ := score_exact gp defn hδ (rankCost F) t
  constructor
  · intro h U hu
    rw [← rankCost_le_iff, h]
    exact lower U hu
  · intro best
    refine le_antisymm ?_ (lower T hr)
    rw [← eq, rankCost_le_iff]
    exact best V hv

end Odt
