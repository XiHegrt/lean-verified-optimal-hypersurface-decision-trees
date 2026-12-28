import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sublists

namespace Odt

variable {α : Type*} {xs ys : List α} {k : ℕ}

/-- Choose positions without replacement, preserving input order within each choice. -/
def kcombs (k : ℕ) (xs : List α) : List (List α) :=
  xs.sublistsLen k

theorem mem_kcombs : ys ∈ kcombs k xs ↔ ys.Sublist xs ∧ ys.length = k :=
  List.mem_sublistsLen

/-- Any choice of k distinct elements occurs, up to reordering. -/
theorem kcombs_complete (hsub : ys ⊆ xs) (huniq : ys.Nodup) (hlen : ys.length = k) :
    ∃ zs ∈ kcombs k xs, ys.Perm zs := by
  obtain ⟨zs, hp, hs⟩ := huniq.subperm hsub
  exact ⟨zs, mem_kcombs.mpr ⟨hs, hp.length_eq.trans hlen⟩, hp.symm⟩

theorem nodup_kcombs (h : xs.Nodup) : (kcombs k xs).Nodup :=
  List.nodup_sublistsLen k h

theorem length_kcombs : (kcombs k xs).length = xs.length.choose k :=
  List.length_sublistsLen k xs

theorem kcombs_nonempty_iff : kcombs k xs ≠ [] ↔ k ≤ xs.length := by
  rw [ne_eq, ← List.length_eq_zero_iff, length_kcombs]
  exact Nat.choose_ne_zero_iff

end Odt
