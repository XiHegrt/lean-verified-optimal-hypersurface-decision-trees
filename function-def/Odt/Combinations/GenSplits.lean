import Odt.Combinations.KCombs
import Odt.Tree.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Sort

namespace Odt

variable {n d : ℕ}

private def toRule (xs : {xs // xs ∈ kcombs d (List.finRange n)}) : DataRule n d :=
  ⟨xs.val.toFinset, by
    obtain ⟨hs, hl⟩ := mem_kcombs.mp xs.property
    exact (List.toFinset_card_of_nodup (hs.nodup (List.nodup_finRange n))).trans hl⟩

/-- Enumerate defining sets in the order produced by the first combination step. -/
def genSplits (n d : ℕ) : List (DataRule n d) :=
  (kcombs d (List.finRange n)).attach.map toRule

theorem length_genSplits : (genSplits n d).length = n.choose d := by
  simp [genSplits, length_kcombs]

theorem nodup_genSplits : (genSplits n d).Nodup := by
  apply List.Nodup.map _ (nodup_kcombs (List.nodup_finRange n)).attach
  intro xs ys heq
  apply Subtype.ext
  have hs : xs.val.toFinset = ys.val.toFinset := congrArg Subtype.val heq
  apply List.Pairwise.eq_of_mem_iff
    ((List.pairwise_lt_finRange n).sublist (mem_kcombs.mp xs.property).1)
    ((List.pairwise_lt_finRange n).sublist (mem_kcombs.mp ys.property).1)
  intro i
  simp only [← List.mem_toFinset, hs]

theorem mem_genSplits (r : DataRule n d) : r ∈ genSplits n d := by
  have hsub : r.val.sort ⊆ List.finRange n := by simp [List.subset_def]
  obtain ⟨xs, hx, hp⟩ := kcombs_complete hsub (r.val.sort_nodup (· ≤ ·))
    (show r.val.sort.length = d by simp [r.property])
  refine List.mem_map.mpr ⟨⟨xs, hx⟩, List.mem_attach _ _, Subtype.ext ?_⟩
  change xs.toFinset = r.val
  ext i
  simp [← hp.mem_iff]

end Odt
