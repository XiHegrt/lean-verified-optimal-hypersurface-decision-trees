import Odt.Solver.Odt
import Odt.Proof.Search.Generation

namespace Odt

variable {n d : ℕ} {β : Type} [LinearOrder β] (A : Ancestry n d) (score : DataTree n d Unit → β)

/-- A single successful insertion order suffices, even if other configurations fail. -/
theorem odt_returns_iff (k : ℕ) :
    (∃ t, odt A score k = some t) ↔
      ∃ rs ∈ nestedCombs n d k, ∃ order, order.Perm rs ∧
        ∃ t, insertAll A order = some t := by
  have some_iff (o : Option (DataTree n d Unit)) : (∃ t, o = some t) ↔ o ≠ none := by
    cases o <;> simp
  simp only [some_iff, odt, sodt, ne_eq, List.argmin_eq_none, genDTs_eq_nil_iff,
    genDTsPerm,
    List.filterMap_eq_nil_iff, List.mem_permutations', not_forall, exists_prop]

/-- The witness may list rules in the desired insertion order, regardless of enumeration order. -/
theorem odt_returns_of_order {k : ℕ} {order : List (DataRule n d)} {t : DataTree n d Unit}
    (hrules : order ⊆ genSplits n d)
    (hdistinct : order.Nodup) (hsize : order.length = k)
    (hsuccess : insertAll A order = some t) :
    ∃ out, odt A score k = some out := by
  obtain ⟨rs, hrs, hp⟩ := kcombs_complete hrules hdistinct hsize
  exact (odt_returns_iff A score k).mpr ⟨rs, hrs, order, hp, t, hsuccess⟩

theorem odt_zero : odt A score 0 = some (.leaf ()) := by
  simp [odt, nestedCombs, kcombs, sodt]

theorem odt_one (hd : d ≤ n) :
    ∃ t, odt A score 1 = some t := by
  obtain ⟨rs, hrs⟩ := List.exists_mem_of_ne_nil _ (nestedCombs_nonempty_iff.mpr
    (show 1 ≤ n.choose d from Nat.choose_pos hd))
  refine (odt_returns_iff A score 1).mpr ⟨rs, hrs, rs, .refl _, ?_⟩
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (mem_nestedCombs.mp hrs).2
  exact ⟨.node (.leaf ()) r (.leaf ()), rfl⟩

end Odt
