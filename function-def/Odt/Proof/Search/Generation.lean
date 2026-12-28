import Odt.Tree.GenDTs
import Mathlib.Data.List.Perm.Subperm

namespace Odt
open List

variable {n d : ℕ} {A : Ancestry n d} {rs order : List (DataRule n d)}
  {t : DataTree n d Unit}

@[simp] theorem genDTs_nil : genDTs A [] = [.leaf ()] := rfl

/-- The recursive equation in the paper, with the length argument eliminated. -/
theorem genDTs_eq (h : rs ≠ []) :
    genDTs A rs = (candidates rs).flatMap fun p ↦ updates A p.1 (genDTs A p.2) := by
  cases rs with
  | nil => contradiction
  | cons x xs =>
    rw [genDTs, length_cons, genDTsAux]
    apply flatMap_congr
    rintro _ hp
    obtain ⟨r, hr, rfl⟩ := mem_map.mp hp
    simp only [genDTs, length_erase_of_mem hr, length_cons, Nat.add_sub_cancel]

theorem insertAll_append_singleton (r : DataRule n d) :
    insertAll A (order ++ [r]) = (insertAll A order).bind (update A r) := by
  simp [insertAll, foldlM_append]

private theorem erase_shorter {r : DataRule n d} (hr : r ∈ rs) :
    (rs.erase r).length < rs.length := by
  rw [length_erase_of_mem hr]
  have := length_pos_of_mem hr
  omega

private theorem mem_last_orders (h : rs ≠ []) :
    order ∈ rs.flatMap (fun r ↦ (rs.erase r).permutations'.map (· ++ [r])) ↔ order.Perm rs := by
  constructor
  · intro ho
    obtain ⟨r, hr, hm⟩ := mem_flatMap.mp ho
    obtain ⟨xs, hx, rfl⟩ := mem_map.mp hm
    exact (perm_append_singleton r xs).trans
      (((mem_permutations'.mp hx).cons r).trans (perm_cons_erase hr).symm)
  · intro hp
    cases order using reverseRecOn with
    | nil => exact (h (List.nil_perm.mp hp)).elim
    | append_singleton xs r =>
      have hr : r ∈ rs := hp.subset (by simp)
      refine mem_flatMap.mpr ⟨r, hr, mem_map.mpr ⟨xs, mem_permutations'.mpr ?_, rfl⟩⟩
      exact ((perm_append_singleton r xs).symm.trans (hp.trans (perm_cons_erase hr))).cons_inv

private theorem last_block (r : DataRule n d) :
    updates A r (genDTsPerm A rs) =
      (rs.permutations'.map (· ++ [r])).filterMap (insertAll A) := by
  simp [updates, genDTsPerm, filterMap_filterMap, filterMap_map,
    insertAll_append_singleton]

/-- Membership is independent of how the insertion orders are enumerated. -/
theorem mem_genDTs_iff_perm :
    t ∈ genDTs A rs ↔ t ∈ genDTsPerm A rs := by
  induction rs using (measure List.length).wf.induction generalizing t
  rename_i rs ih
  by_cases h : rs = []
  · subst rs
    rfl
  rw [genDTs_eq h, candidates, flatMap_map]
  have step (r) (hr : r ∈ rs) :
      t ∈ updates A r (genDTs A (rs.erase r)) ↔ t ∈ updates A r (genDTsPerm A (rs.erase r)) := by
    simp only [updates, mem_filterMap]
    exact exists_congr fun _ ↦ and_congr_left' (ih _ (erase_shorter hr))
  rw [mem_flatMap]
  refine (exists_congr fun r ↦ and_congr_right (step r)).trans ?_
  rw [← mem_flatMap]
  simp only [last_block, ← filterMap_flatMap]
  simp only [genDTsPerm, mem_filterMap, mem_last_orders h, mem_permutations']

theorem mem_genDTs :
    t ∈ genDTs A rs ↔ ∃ order, order.Perm rs ∧ insertAll A order = some t := by
  simp only [mem_genDTs_iff_perm, genDTsPerm, mem_filterMap, mem_permutations']

theorem genDTs_eq_nil_iff : genDTs A rs = [] ↔ genDTsPerm A rs = [] := by
  simp only [eq_nil_iff_forall_not_mem, mem_genDTs_iff_perm]

private theorem last_orders_perm (h : rs ≠ []) (hd : rs.Nodup) :
    (rs.flatMap fun r ↦ (rs.erase r).permutations'.map (· ++ [r])).Perm rs.permutations' := by
  have len (xs : List (DataRule n d)) : xs.permutations'.length = xs.length.factorial :=
    (permutations_perm_permutations' xs).length_eq.symm.trans (length_permutations xs)
  apply Perm.symm
  refine (subperm_of_subset ((permutations_perm_permutations' rs).nodup_iff.mp
    (nodup_permutations rs hd)) (fun _ hm ↦ (mem_last_orders h).mpr (mem_permutations'.mp hm)))
      |>.perm_of_length_le ?_
  rw [length_flatMap, len]
  have eq : rs.map (fun r ↦ ((rs.erase r).permutations'.map (· ++ [r])).length) =
      rs.map (fun _ ↦ (rs.length - 1).factorial) := by
    apply map_congr_left
    intro r hr
    rw [length_map, len, length_erase_of_mem hr]
  rw [eq, map_const', sum_replicate_nat]
  cases rs with
  | nil => contradiction
  | cons => simp [Nat.factorial_succ]

/-- On a configuration of distinct rules the two generators preserve even multiplicities. -/
theorem genDTs_perm (hd : rs.Nodup) : (genDTs A rs).Perm (genDTsPerm A rs) := by
  induction rs using (measure List.length).wf.induction
  rename_i rs ih
  by_cases h : rs = []
  · subst rs
    exact Perm.refl _
  rw [genDTs_eq h, candidates, flatMap_map]
  refine Perm.trans ?_ ((last_orders_perm h hd).filterMap (insertAll A))
  rw [filterMap_flatMap]
  apply Perm.flatMap_left
  intro r hr
  rw [← last_block]
  exact (ih _ (erase_shorter hr) (hd.erase r)).filterMap (update A r)

end Odt
