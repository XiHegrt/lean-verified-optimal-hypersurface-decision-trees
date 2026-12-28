import Odt.Proof.Representation.Chain
import Odt.Proof.Representation.Partition

namespace Odt
open Finset
variable {n d k : ℕ} {Y : Type} {xs : Dataset n d Y} {H : Planes n d}
  {p : Fin n → Y} {S : Finset (Fin n)}

private theorem labels_fit [DecidableEq Y] {T : AffineTree d Y}
    (ok : ∀ i ∈ S, predict (xs i).1 T = p i) (cap : T.size ≤ k ∨ k + 1 = S.card) :
    (S.image p).card ≤ k + 1 := by
  rcases cap with h | h
  · exact (label_bound T ok).trans (Nat.succ_le_succ h)
  · rw [h]
    exact card_image_le

/-- On a sample subset, the budget may exceed the source size or allow one leaf per sample.
All defining points can be chosen within the subset. -/
theorem representation_on (gp : GeneralPosition xs) (hd : 2 ≤ d) (defn : Defines xs H)
    (hs : d < S.card) (hk : k < S.card) (T : AffineTree d Y)
    (ok : ∀ i ∈ S, predict (xs i).1 T = p i) (cap : T.size ≤ k ∨ k + 1 = S.card) :
    ∃ t, Witness xs H p S k t ∧ ∀ s ∈ t.preorder, s.val ⊆ S := by
  classical
  induction k using Nat.strong_induction_on generalizing S T with
  | h k ih =>
    rcases le_or_gt S.card (d + 1) with small | big
    · obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_le k |>.trans_lt hk)
      obtain ⟨t, h, rules⟩ :=
        chain_within gp defn small (Subset.refl S) hs hx hk (labels_fit ok cap)
      exact ⟨t, h, fun r hr ↦ (rules r hr).1⟩
    cases k with
    | zero => exact ⟨_, Witness.leaf_of_card (card_pos.mp hk) (labels_fit ok cap),
        by simp [Tree.preorder]⟩
    | succ k =>
      obtain ⟨P, Q, f, u, v, e, dis, pp, qq, sep, ou, ov, c⟩ := split_task gp hd (by omega) T ok
      have card : P.card + Q.card = S.card := (card_union_of_disjoint dis).symm.trans
        (congrArg Finset.card e)
      obtain ⟨i, j, eq, hi, hj, ci, cj⟩ := allocate (k := k) (card_pos.mpr pp) (card_pos.mpr qq)
        (by omega) (l := u.size) (m := v.size) (by omega)
      obtain ⟨r, sub, rp, rq, w⟩ := large_split gp hd defn dis pp qq (by rw [e]; exact big) sep
      rw [e] at sub
      have child (U : Finset (Fin n)) (a : ℕ) (t : AffineTree d Y)
          (o : ∀ x ∈ U, predict (xs x).1 t = p x) (room : Room U r.val)
          (ne : ¬ r.val ⊆ U) (ha : a < k + 1) (hu : a < U.card)
          (hc : t.size ≤ a ∨ a + 1 = U.card) :
          ∃ b, Witness xs H p U a b ∧ ∀ s ∈ b.preorder, s.val ⊆ U ∪ r.val ∧ s ≠ r := by
        rcases lt_or_ge (d + 1) U.card with large | small
        · obtain ⟨b, hb, mem⟩ := ih a ha (by omega) hu t o hc
          refine ⟨b, hb, fun s h ↦ ⟨(mem s h).trans subset_union_left, ?_⟩⟩
          rintro rfl
          exact ne (mem _ h)
        rcases a with _ | a
        · exact ⟨_, Witness.leaf_of_card (card_pos.mp hu) (labels_fit o hc),
            by simp [Tree.preorder]⟩
        obtain ⟨x, hx, nx⟩ := room.2 (by omega)
        have more : d < (U ∪ r.val).card := by
          apply lt_of_eq_of_lt r.property.symm
          exact card_lt_card ((ssubset_iff_of_subset subset_union_right).mpr
            ⟨x, mem_union_left _ hx, nx⟩)
        obtain ⟨b, hb, mem⟩ :=
          chain_within gp defn small subset_union_left more hx hu (labels_fit o hc)
        exact ⟨b, hb, fun s h ↦ ⟨(mem s h).1, fun e ↦ nx (e ▸ (mem s h).2)⟩⟩
      obtain ⟨x, xp, xr⟩ := rp.1
      obtain ⟨y, yq, yr⟩ := rq.1
      obtain ⟨l, hl, sl⟩ := child P i u ou rp (fun h ↦ disjoint_left.mp dis (h yr) yq)
        (by omega) hi ci
      obtain ⟨m, hm, sm⟩ := child Q j v ov rq (fun h ↦ disjoint_left.mp dis xp (h xr))
        (by omega) hj cj
      obtain ⟨b, hb, mem⟩ := join_witness gp defn (S := S)
        (fun _ h ↦ mem_union.mp (e.symm ▸ h)) w hl hm sl sm
      rw [eq] at hb
      refine ⟨b, hb, fun s h ↦ ?_⟩
      rcases mem s h with rfl | h | h
      · exact sub
      · exact (sl s h).1.trans (union_subset (union_subset_left (subset_of_eq e)) sub)
      · exact (sm s h).1.trans (union_subset (union_subset_right (subset_of_eq e)) sub)

/-- A tree with at most k splits can be represented with exactly k distinct rules. -/
theorem representation_le (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n) (hk : k < n)
    (defn : Defines xs H) (T : AffineTree d Y) (ht : T.size ≤ k) :
    ∃ t, Witness xs H (predictions xs T) univ k t := by
  obtain ⟨t, h, _⟩ := representation_on gp hd defn (S := univ) (k := k)
    (by simpa using hn) (by simpa using hk) T (fun _ _ ↦ rfl) (.inl ht)
  exact ⟨t, h⟩

theorem representation (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n) (hk : k < n)
    (defn : Defines xs H) (T : AffineTree d Y) (ht : T.size = k) :
    ∃ t, Witness xs H (predictions xs T) univ k t :=
  representation_le gp hd hn hk defn T ht.le

theorem representation_realized (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n)
    (hk : k < n) (defn : Defines xs H) (T : AffineTree d Y) (ht : T.size = k) :
    ∃ t, Generated (ancestry xs H) k t ∧
      ∀ δ : ℝ, 0 < δ → ∃ T', Realizes xs H δ t T' ∧ T'.size = k ∧
        ∀ i, predict (xs i).1 T' = predict (xs i).1 T := by
  obtain ⟨t, h⟩ := representation gp hd hn hk defn T ht
  refine ⟨t, h.generated, fun δ hδ ↦ ?_⟩
  obtain ⟨T', hr, he⟩ := (fits_iff_realizes gp defn hδ).mp h.fits
  exact ⟨T', hr, hr.size_eq.trans h.size, congrFun he⟩

end Odt
