import Odt.Proof.Representation.Completeness
import Odt.Proof.Search.Decomposition

namespace Odt

variable {n d k : ℕ} {Y β : Type} {xs : Dataset n d Y} {H : Planes n d} {δ : ℝ}
  {F : (Fin n → Y) → β} {s : DataTree n d Unit → β}

/-- Compare any tied minimizer with every affine tree using at most k splits.
Only a lower bound on feasible costs and attainment at the chosen candidate are needed. -/
theorem optimal_of_score_bound [Preorder β] (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n)
    (hk : k < n) (defn : Defines xs H)
    (bound : ∀ {p u}, Fits xs H p u Finset.univ → s u ≤ F p)
    {t : DataTree n d Unit} {T : AffineTree d Y} (gen : Generated (ancestry xs H) k t)
    (best : ∀ u, Generated (ancestry xs H) k u → s t ≤ s u)
    (hr : Realizes xs H δ t T) (he : F (predictions xs T) = s t) :
    T.size = k ∧ ∀ V : AffineTree d Y, V.size ≤ k →
      F (predictions xs T) ≤ F (predictions xs V) := by
  refine ⟨hr.size_eq.trans gen.size_eq, fun V hV ↦ ?_⟩
  obtain ⟨u, hu⟩ := representation_le gp hd hn hk defn V hV
  exact he.le.trans ((best u hu.generated).trans (bound hu.fits))

/-- The search is correct for any scoring function giving the least feasible value of F. -/
theorem global_of_exact_score [Nonempty Y] [LinearOrder β] (gp : GeneralPosition xs)
    (hd : 2 ≤ d) (hn : d < n) (hk : k < n) (defn : Defines xs H) (hδ : 0 < δ)
    (hs : ∀ t, IsLeast (F '' {p | Fits xs H p t Finset.univ}) (s t)) :
    ∃ t T, odt (ancestry xs H) s k = some t ∧ Realizes xs H δ t T ∧
      F (predictions xs T) = s t ∧ odtSpec k (F ∘ predictions xs) T := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨_, h⟩ := representation_le gp hd hn hk defn (.leaf y) (Nat.zero_le k)
  obtain ⟨t, ht⟩ := h.generated.exists_odt s
  obtain ⟨p, hp, he⟩ := (hs t).1
  obtain ⟨T, hr, rfl⟩ := (fits_iff_realizes gp defn hδ).mp hp
  obtain ⟨size, best⟩ := optimal_of_score_bound gp hd hn hk defn (s := s) (F := F)
    (fun h ↦ (hs _).2 ⟨_, h, rfl⟩) (odt_generated ht) (fun _ ↦ decomposition ht) hr he
  exact ⟨t, T, ht, hr, he, size, fun V hV ↦ best V hV.le⟩

end Odt
