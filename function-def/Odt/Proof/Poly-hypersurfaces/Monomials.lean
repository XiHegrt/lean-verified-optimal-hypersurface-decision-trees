import Odt.Spec.«polynomial-hypersurfaces».Monomials
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

namespace Odt
open Finset

/-- The feature map has exactly the nonconstant monomials of total degree at most r. -/
theorem mem_monomialIndices {D r : ℕ} {α : Fin D →₀ ℕ} :
    α ∈ monomialIndices D r ↔ α ≠ 0 ∧ (α.sum fun _ a ↦ a) ≤ r := by
  simp only [monomialIndices, mem_erase, mem_biUnion, mem_range, mem_finsuppAntidiag',
    subset_univ, and_true, exists_eq_right', Nat.lt_succ_iff]

/-- Counting each total degree separately gives the lifted dimension in the paper. -/
theorem polyDim_eq (D r : ℕ) : polyDim D r = (D + r).choose r - 1 := by
  let s := (univ : Finset (Fin D))
  have zero : (0 : Fin D →₀ ℕ) ∈ (range (r + 1)).biUnion s.finsuppAntidiag :=
    mem_biUnion.mpr ⟨0, by simp, by simp⟩
  have disj : (range (r + 1) : Set ℕ).PairwiseDisjoint s.finsuppAntidiag := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro α hi hj
    exact ne ((mem_finsuppAntidiag.mp hi).1.symm.trans (mem_finsuppAntidiag.mp hj).1)
  rw [polyDim, monomialIndices, card_erase_of_mem zero, card_biUnion disj]
  congr 1
  clear disj zero
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, card_finsuppAntidiag_nat_eq_choose]
    simp [s, ← Nat.add_assoc, Nat.choose_succ_succ']

end Odt
