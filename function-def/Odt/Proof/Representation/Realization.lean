import Odt.Proof.«predictive-losses».Leaves
import Odt.Proof.«predictive-losses».Routing
import Odt.Proof.Representation.Partition

namespace Odt
open Finset

variable {n d : ℕ} {Y : Type} {xs : Dataset n d Y} {H : Planes n d} {δ : ℝ}

theorem Realizes.size_eq {t : DataTree n d Unit} {u : AffineTree d Y}
    (h : Realizes xs H δ t u) : u.size = t.size := by
  induction t generalizing u with
  | leaf => cases u <;> simp_all [Realizes, Tree.size]
  | node l r m hl hm =>
    cases u with
    | leaf => contradiction
    | node => exact congrArg (· + 1) (congrArg₂ Nat.add (hl h.2.1) (hm h.2.2))

theorem realization (gp : GeneralPosition xs) (hd : Defines xs H) (hδ : 0 < δ)
    {p : Fin n → Y} {t : DataTree n d Unit} {S : Finset (Fin n)} (h : Fits xs H p t S) :
    ∃ u, Realizes xs H δ t u ∧ ∀ i ∈ S, predict (xs i).1 u = p i := by
  obtain ⟨c, hc⟩ := (fits_iff_labeling S).mp h
  have choice (i : Fin n) : ∃ a, Reachable xs H t i a ∧ (i ∈ S → c a = p i) := by
    by_cases hi : i ∈ S
    · obtain ⟨a, ha, e⟩ := hc i hi
      exact ⟨a, ha, fun _ ↦ e⟩
    obtain ⟨a, ha⟩ := exists_reachable xs H t i
    exact ⟨a, ha, fun h ↦ (hi h).elim⟩
  choose l hl he using choice
  obtain ⟨T, hr, _, e⟩ := simultaneous_realization gp hd hδ c l hl
  exact ⟨T, hr, fun i hi ↦ (congrFun e i).trans (he i hi)⟩

theorem Realizes.fits {t : DataTree n d Unit} {u : AffineTree d Y}
    (h : Realizes xs H δ t u) {S : Finset (Fin n)} {p : Fin n → Y}
    (e : ∀ i ∈ S, predict (xs i).1 u = p i) : Fits xs H p t S := by
  induction t generalizing u S with
  | leaf =>
    cases u with
    | leaf y => exact ⟨y, fun i hi ↦ (e i hi).symm⟩
    | node => contradiction
  | node l r m hl hm =>
    cases u with
    | leaf => contradiction
    | node a g b =>
      obtain ⟨hg, ha, hb⟩ := h
      obtain ⟨left, right⟩ := predict_children e
      refine ⟨_, _, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, hl ha left, hm hb right⟩
      · simp only [mem_filter, hi, true_and, or_not]
      · exact le_of_not_gt fun lt ↦ ((hg.2 i).2.1 lt).not_ge (mem_filter.mp hi).2
      · exact le_of_not_gt fun lt ↦ (mem_filter.mp hi).2 ((hg.2 i).1 lt).le

/-- A reachable training vector is exactly the prediction vector of one admissible tree. -/
theorem fits_iff_realizes (gp : GeneralPosition xs) (hd : Defines xs H) (hδ : 0 < δ)
    {p : Fin n → Y} {t : DataTree n d Unit} :
    Fits xs H p t univ ↔ ∃ u, Realizes xs H δ t u ∧ predictions xs u = p := by
  constructor
  · intro h
    obtain ⟨u, hu, e⟩ := realization gp hd hδ h
    exact ⟨u, hu, funext fun i ↦ e i (mem_univ i)⟩
  · rintro ⟨u, hu, rfl⟩
    exact hu.fits fun _ _ ↦ rfl

end Odt
