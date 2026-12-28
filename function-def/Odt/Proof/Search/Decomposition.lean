import Odt.Solver.Existence
import Odt.Proof.Search.Enumeration

namespace Odt

variable {n d k : ℕ} {β : Type} [LinearOrder β] {A : Ancestry n d}
  {score : DataTree n d Unit → β} {t : DataTree n d Unit}

theorem odt_generated (h : odt A score k = some t) : Generated A k t := by
  obtain ⟨rs, hrs, hs⟩ := List.mem_filterMap.mp (List.argmin_mem (Option.mem_def.mpr h))
  exact ⟨rs, hrs, List.argmin_mem (Option.mem_def.mpr hs)⟩

/-- The two minima attain the minimum over the union of the configurations. -/
theorem decomposition (h : odt A score k = some t) {u : DataTree n d Unit}
    (hu : Generated A k u) : score t ≤ score u := by
  obtain ⟨rs, hrs, hm⟩ := hu
  cases he : (genDTs A rs).argmin score with
  | none => simp [List.argmin_eq_none.mp he] at hm
  | some v =>
    have hv : v ∈ (nestedCombs n d k).filterMap (sodt A score) :=
      List.mem_filterMap.mpr ⟨rs, hrs, he⟩
    exact (List.le_of_mem_argmin hv (Option.mem_def.mpr h)).trans
      (List.le_of_mem_argmin hm (Option.mem_def.mpr he))

theorem Generated.exists_odt (h : Generated A k t) (s : DataTree n d Unit → β) :
    ∃ u, odt A s k = some u := by
  obtain ⟨rs, hrs, ht⟩ := h
  obtain ⟨xs, hp, hi⟩ := List.mem_filterMap.mp ht
  exact (odt_returns_iff A s k).mpr ⟨rs, hrs, xs, List.mem_permutations'.mp hp, t, hi⟩

end Odt
