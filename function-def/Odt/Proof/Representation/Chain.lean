import Odt.Proof.Representation.Witness

namespace Odt
open Finset
variable {n d k : ℕ} {Y : Type} {xs : Dataset n d Y} {H : Planes n d}
  {p : Fin n → Y} {S B : Finset (Fin n)} {a : Fin n}

private theorem peel {ι : Type*} [DecidableEq ι] [DecidableEq Y] {S : Finset ι} {a : ι}
    {p : ι → Y} (ha : a ∈ S) (hk : k + 1 < S.card) (hc : (S.image p).card ≤ k + 2) :
    ∃ Q ⊆ S, a ∉ Q ∧ k < Q.card ∧ (Q.image p).card ≤ k + 1 ∧
      ∀ i ∈ S, i ∉ Q → p i = p a := by
  -- Remove just the anchor if possible, otherwise remove its entire label class.
  by_cases h : (S.image p).card ≤ k + 1
  · refine ⟨S.erase a, erase_subset _ _, notMem_erase _ _, ?_,
      (card_le_card (image_mono p (erase_subset a S))).trans h,
      fun _ hi ni ↦ congrArg p (eq_of_mem_of_notMem_erase hi ni)⟩
    rw [card_erase_of_mem ha]
    omega
  let Q := S.filter (fun i ↦ p i ≠ p a)
  have image : Q.image p = (S.image p).erase (p a) :=
    (filter_image (p := (· ≠ p a))).symm.trans (filter_ne' _ _)
  have eq : (Q.image p).card = k + 1 := by
    rw [image, card_erase_of_mem (mem_image_of_mem p ha)]
    omega
  refine ⟨Q, filter_subset _ _, by simp [Q], ?_, eq.le, fun i hi hn ↦ ?_⟩
  · exact (show k < (Q.image p).card by omega).trans_le card_image_le
  · simpa [Q, hi] using hn

theorem Witness.leaf_of_card [DecidableEq Y] (ne : S.Nonempty) (h : (S.image p).card ≤ 1) :
    Witness xs H p S 0 (.leaf ()) := by
  obtain ⟨a, ha⟩ := ne
  exact Witness.leaf (p a) fun i hi ↦
    card_le_one_iff.mp h (mem_image_of_mem p hi) (mem_image_of_mem p ha)

/-- In a simplex, omit the next anchor at each step. All later rules contain it. -/
theorem chain [DecidableEq Y] (gp : GeneralPosition xs) (defn : Defines xs H)
    (hb : B.card = d+1) (sub : S ⊆ B) (ha : a ∈ S)
    (hk : k < S.card) (hc : (S.image p).card ≤ k+1) :
    ∃ t, Witness xs H p S k t ∧
      ∀ r ∈ t.preorder, ∃ z ∈ S, z ≠ a ∧ r.val = B.erase z := by
  induction k generalizing S a with
  | zero => exact ⟨_, Witness.leaf_of_card ⟨a, ha⟩ hc, by simp [Tree.preorder]⟩
  | succ k ih =>
    obtain ⟨Q, qs, na, qk, qc, same⟩ := peel ha hk hc
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Q.card by omega)
    obtain ⟨v,hv,desc⟩ := ih (qs.trans sub) hz qk qc
    let r : DataRule n d := ⟨B.erase z, by rw [card_erase_of_mem (sub (qs hz)),hb]; simp⟩
    let P := S \ Q
    have w : WeakSplit xs P Q (H r).coeff ∨ WeakSplit xs Q P (H r).coeff := by
      have zero (i) (hi : i ∈ S) (ne : i ≠ z) := defn r i (mem_erase.mpr ⟨ne,sub hi⟩)
      have zp (i) (hi : i ∈ P) := zero i (mem_sdiff.mp hi).1
        (fun e ↦ (mem_sdiff.mp hi).2 (e.symm ▸ hz))
      rcases le_total (valAt xs (H r).coeff z) 0 with h|h
      · refine .inl ⟨fun i hi ↦ (zp i hi).ge, fun i hi ↦ ?_⟩
        by_cases e : i = z
        · exact e.symm ▸ h
        · exact (zero i (qs hi) e).le
      · refine .inr ⟨fun i hi ↦ ?_, fun i hi ↦ (zp i hi).le⟩
        by_cases e : i = z
        · exact e.symm ▸ h
        · exact (zero i (qs hi) e).ge
    have hl : Witness xs H p P 0 (.leaf ()) :=
      Witness.leaf (p a) fun i h ↦ same i (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
    have cov (i) (hi : i ∈ S) : i ∈ P ∨ i ∈ Q :=
      mem_union.mp (show i ∈ P ∪ Q by rwa [sdiff_union_of_subset qs])
    have side (s) (hs : s ∈ v.preorder) : s.val ⊆ Q ∪ r.val ∧ s ≠ r := by
      obtain ⟨j, hj, ne, eq⟩ := desc s hs
      have cover : B ⊆ Q ∪ r.val :=
        (insert_erase_subset z B).trans (insert_subset (mem_union_left _ hz) subset_union_right)
      refine ⟨by rw [eq]; exact (erase_subset _ _).trans cover, fun e ↦ ?_⟩
      exact ne ((B.erase_inj (sub (qs hj))).mp (eq.symm.trans (congrArg Subtype.val e)))
    obtain ⟨t,ht,mem⟩ := join_witness gp defn cov w hl hv (by simp [Tree.preorder]) side
    rw [zero_add] at ht
    refine ⟨t,ht,fun s hs ↦ ?_⟩
    rcases mem s hs with e|h|h
    · exact ⟨z,qs hz,fun e ↦ na (e ▸ hz),congrArg Subtype.val e⟩
    · simp [Tree.preorder] at h
    · obtain ⟨j,hj,_,eq⟩ := desc s h
      exact ⟨j,qs hj,fun e ↦ na (e ▸ hj),eq⟩

/-- Complete the samples to a simplex inside an allowed set of indices. The anchor belongs
to every defining set, so choosing it off a parent plane prevents reuse of that plane. -/
theorem chain_within [DecidableEq Y] (gp : GeneralPosition xs) (defn : Defines xs H)
    (small : S.card ≤ d + 1) (sub : S ⊆ B) (room : d < B.card) (ha : a ∈ S)
    (hk : k < S.card) (hc : (S.image p).card ≤ k + 1) :
    ∃ t, Witness xs H p S k t ∧ ∀ r ∈ t.preorder, r.val ⊆ B ∧ a ∈ r.val := by
  obtain ⟨C, hS, hB, hC⟩ := exists_subsuperset_card_eq sub small room
  obtain ⟨t, ht, rules⟩ := chain gp defn hC hS ha hk hc
  refine ⟨t, ht, fun r hr ↦ ?_⟩
  obtain ⟨z, _, ne, e⟩ := rules r hr
  rw [e]
  exact ⟨(erase_subset _ _).trans hB, mem_erase.mpr ⟨ne.symm, hS ha⟩⟩

end Odt
