import Odt.Combinations.NestedCombs
import Odt.Proof.Search.Generation
import Odt.Spec.OdtSpec

namespace Odt

variable {n d k : ℕ} {A : Ancestry n d}

def Tree.preorder {R Y : Type} : Tree R Y → List R
  | .leaf _ => []
  | .node u r v => r :: (u.preorder ++ v.preorder)

theorem Tree.length_preorder {R Y : Type} (t : Tree R Y) : t.preorder.length = t.size := by
  induction t <;> simp_all [preorder, size]

/-- Every descendant must lie on the branch prescribed by its ancestor. -/
def Compatible (A : Ancestry n d) : DataTree n d Unit → Prop
  | .leaf _ => True
  | .node u r v =>
    (∀ s ∈ u.preorder, A r s = .positive) ∧ (∀ s ∈ v.preorder, A r s = .negative) ∧
    Compatible A u ∧ Compatible A v

def Generated (A : Ancestry n d) (k : ℕ) (t : DataTree n d Unit) : Prop :=
  ∃ rs ∈ nestedCombs n d k, t ∈ genDTs A rs

theorem genDTs_perm_of_mem_nestedCombs {rs : List (DataRule n d)}
    (h : rs ∈ nestedCombs n d k) : (genDTs A rs).Perm (genDTsPerm A rs) :=
  genDTs_perm (distinct_rules h)

/-- A repeated rule would be its own descendant or occur on both sides of a split. -/
theorem Compatible.nodup {t : DataTree n d Unit} (h : Compatible A t)
    (diag : ∀ r, A r r = .incompatible) : t.preorder.Nodup := by
  induction t with
  | leaf => exact List.nodup_nil
  | node u r v hu hv =>
    obtain ⟨pos, neg, l, m⟩ := h
    rw [Tree.preorder, List.nodup_cons, List.nodup_append, List.mem_append]
    exact ⟨by grind, hu l, hv m, by grind⟩

private theorem lift_insert (ctx : DataTree n d Unit → DataTree n d Unit)
    (xs : List (DataRule n d))
    (h : ∀ r ∈ xs, ∀ t, update A r (ctx t) = (update A r t).map ctx)
    (t : DataTree n d Unit) :
    xs.foldlM (fun u r ↦ update A r u) (ctx t) =
      (xs.foldlM (fun u r ↦ update A r u) t).map ctx := by
  induction xs generalizing t with
  | nil => rfl
  | cons r xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons, h r (by simp)]
    cases update A r t with
    | none => rfl
    | some u => exact ih (fun s hs ↦ h s (by simp [hs])) u

theorem insert_preorder {t : DataTree n d Unit} (h : Compatible A t) :
    insertAll A t.preorder = some t := by
  induction t with
  | leaf => rfl
  | node u r v hu hv =>
    obtain ⟨hp, hn, hl, hr⟩ := h
    have left := lift_insert (A := A) (fun x ↦ .node x r (.leaf ())) u.preorder
      (by intro s hs x; simp [update, hp s hs]) (.leaf ())
    have right := lift_insert (A := A) (fun x ↦ .node u r x) v.preorder
      (by intro s hs x; simp [update, hn s hs]) (.leaf ())
    specialize hu hl
    specialize hv hr
    unfold insertAll at *
    rw [hu] at left
    rw [hv] at right
    simp [Tree.preorder, update, List.foldlM_append, left, right, bind, Option.bind]

theorem configuration_complete {A : Ancestry n d} {rs : List (DataRule n d)}
    {t : DataTree n d Unit} (h : Compatible A t) (hp : t.preorder.Perm rs) :
    t ∈ genDTs A rs :=
  mem_genDTs.mpr ⟨_, hp, insert_preorder h⟩

theorem enumeration {t : DataTree n d Unit} (h : Compatible A t)
    (hd : t.preorder.Nodup) (hk : t.size = k) : Generated A k t := by
  obtain ⟨rs, hrs, hp⟩ := kcombs_complete (xs := genSplits n d)
    (fun _ _ ↦ mem_genSplits _) hd (t.length_preorder.trans hk)
  exact ⟨rs, hrs, configuration_complete h hp⟩

private theorem update_size {r : DataRule n d} {t u : DataTree n d Unit}
    (h : update A r t = some u) : u.size = t.size + 1 := by
  induction t generalizing u with
  | leaf => simp [update] at h; subst u; rfl
  | node x s y hx hy =>
    simp only [update] at h
    split at h
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Tree.size, hx hz]; omega
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Tree.size, hy hz]; omega
    · contradiction

theorem Generated.size_eq {t : DataTree n d Unit} (h : Generated A k t) : t.size = k := by
  obtain ⟨rs, hrs, ht⟩ := h
  obtain ⟨xs, hp, hi⟩ := mem_genDTs.mp ht
  have aux (l : List (DataRule n d)) (u : DataTree n d Unit)
      (he : l.foldlM (fun x r ↦ update A r x) u = some t) : t.size = u.size + l.length := by
    induction l generalizing u with
    | nil => simp at he; subst u; simp
    | cons r l ih =>
      rw [List.foldlM_cons] at he
      cases hu : update A r u with
      | none => simp [hu] at he
      | some v =>
        rw [hu] at he
        rw [ih v he, update_size hu, List.length_cons]; omega
  simpa [Tree.size, hp.length_eq, (mem_nestedCombs.mp hrs).2]
    using aux xs (.leaf ()) hi

end Odt
