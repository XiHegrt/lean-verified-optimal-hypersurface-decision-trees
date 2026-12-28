import Odt.Proof.«predictive-losses».Comparison
import Odt.Proof.Scoring.Score

namespace Odt

variable {n d k : ℕ} {Y : Type} {xs : Dataset n d Y} {H : Planes n d} {δ : ℝ} [Nonempty Y]

/-- Any minimizing candidate and any realization attaining its score suffice, even against
competitors with fewer than k splits. -/
theorem optimal_of_min_score (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n)
    (hk : k < n) (defn : Defines xs H) {F : (Fin n → Y) → ℕ}
    {t : DataTree n d Unit} {T : AffineTree d Y} (gen : Generated (ancestry xs H) k t)
    (best : ∀ u, Generated (ancestry xs H) k u → score F xs H t ≤ score F xs H u)
    (hr : Realizes xs H δ t T) (he : F (predictions xs T) = score F xs H t) :
    T.size = k ∧ ∀ V : AffineTree d Y, V.size ≤ k →
      F (predictions xs T) ≤ F (predictions xs V) :=
  optimal_of_score_bound gp hd hn hk defn (score_le F) gen best hr he

theorem global_optimality (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n)
    (hk : k < n) (defn : Defines xs H) (hδ : 0 < δ) (F : (Fin n → Y) → ℕ) :
    ∃ t T, odt (ancestry xs H) (score F xs H) k = some t ∧
      Realizes xs H δ t T ∧ F (predictions xs T) = score F xs H t ∧
      odtSpec k (F ∘ predictions xs) T :=
  global_of_exact_score gp hd hn hk defn hδ (score_spec F xs H)

variable {β : Type} [LinearOrder β]

/-- Only comparison of objective values is needed when the label type is finite. -/
theorem global_ordered [Fintype Y] (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n)
    (hk : k < n) (defn : Defines xs H) (hδ : 0 < δ) (F : (Fin n → Y) → β) :
    ∃ t T, odt (ancestry xs H) (score (rankCost F) xs H) k = some t ∧
      Realizes xs H δ t T ∧ odtSpec k (F ∘ predictions xs) T := by
  obtain ⟨t, T, ht, hr, _, hs, hm⟩ := global_optimality gp hd hn hk defn hδ (rankCost F)
  exact ⟨t, T, ht, hr, hs, fun V hV ↦ (rankCost_le_iff F _ _).mp (hm V hV)⟩

theorem global_real [Fintype Y] (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n)
    (hk : k < n) (defn : Defines xs H) (hδ : 0 < δ) (F : (Fin n → Y) → ℝ) :
    ∃ t T, odt (ancestry xs H) (score (rankCost F) xs H) k = some t ∧
      Realizes xs H δ t T ∧ odtSpec k (F ∘ predictions xs) T :=
  global_ordered gp hd hn hk defn hδ F

end Odt
