import Odt.Combinations.GenSplits

namespace Odt

variable {k n d : ℕ}

/-- Choose d indices per rule, then k distinct rules per configuration. -/
def nestedCombs (n d k : ℕ) : List (List (DataRule n d)) :=
  kcombs k (genSplits n d)

theorem mem_nestedCombs {rs : List (DataRule n d)} :
    rs ∈ nestedCombs n d k ↔
      rs.Sublist (genSplits n d) ∧ rs.length = k :=
  mem_kcombs

theorem nodup_nestedCombs : (nestedCombs n d k).Nodup :=
  nodup_kcombs nodup_genSplits

theorem distinct_rules {rs : List (DataRule n d)} (h : rs ∈ nestedCombs n d k) :
    rs.Nodup :=
  (mem_nestedCombs.mp h).1.nodup nodup_genSplits

theorem length_nestedCombs : (nestedCombs n d k).length = (n.choose d).choose k := by
  rw [nestedCombs, length_kcombs, length_genSplits]

theorem nestedCombs_nonempty_iff : nestedCombs n d k ≠ [] ↔ k ≤ n.choose d := by
  rw [nestedCombs, kcombs_nonempty_iff, length_genSplits]

private theorem le_choose (hd : 0 < d) (hn : d < n) : n ≤ n.choose d := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases h : d = m
    · subst d
      exact (Nat.choose_succ_self_right m).ge
    · rw [Nat.choose_succ_left m d hd]
      have hpos := Nat.choose_pos (show d - 1 ≤ m by omega)
      exact Nat.add_comm m 1 ▸ Nat.add_le_add hpos (ih (by omega))

/-- The paper's size bounds suffice, without an assumption on the sample coordinates. -/
theorem nestedCombs_nonempty (hd : 0 < d) (hn : d < n) (hk : k < n) :
    nestedCombs n d k ≠ [] :=
  nestedCombs_nonempty_iff.mpr (hk.le.trans (le_choose hd hn))

end Odt
