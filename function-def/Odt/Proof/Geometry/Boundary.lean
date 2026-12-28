import Odt.Proof.Geometry.Pivot

namespace Odt
open Finset
variable {n d : ℕ} {Y : Type} {xs : Dataset n d Y} {P Q : Finset (Fin n)}

-- Keep Z fixed and move p strictly off the boundary until a new point becomes tight.
private theorem turn (gp : GeneralPosition xs) (dis : Disjoint P Q) (big : d < (P ∪ Q).card)
    {f : Coeff d} (hw : WeakSplit xs P Q f)
    {Z : Finset (Fin n)} (hz : Z.card < d) (zero : ∀ i ∈ Z, valAt xs f i = 0)
    {p : Fin n} (hp : p ∈ P ∪ Q) (np : p ∉ Z)
    (cover : ∀ i ∈ P ∪ Q, valAt xs f i = 0 → i ∈ insert p Z) :
    ∃ g : Coeff d, WeakSplit xs P Q g ∧ (∀ i ∈ Z, valAt xs g i = 0) ∧
      valAt xs g p ≠ 0 ∧ ∃ i ∈ P ∪ Q, i ∉ Z ∧ valAt xs g i = 0 := by
  classical
  obtain ⟨q, hq, nq⟩ := exists_mem_notMem_of_card_lt_card
    ((card_insert_le p Z).trans_lt (Nat.succ_le_of_lt hz |>.trans_lt big))
  simp only [mem_insert, not_or] at nq
  let s (i : Fin n) : ℝ := if i ∈ P then 1 else -1
  have sp (i) (h : i ∈ P) : s i = 1 := if_pos h
  have sn (i) (h : i ∈ Q) : s i = -1 := if_neg (fun h' ↦ disjoint_left.mp dis h' h)
  have sq (i) : s i * s i = 1 := by unfold s; split <;> simp
  have snz (i) := left_ne_zero_of_mul_eq_one (sq i)
  have pos (i) (h : i ∈ P ∪ Q) : 0 ≤ s i * valAt xs f i := by
    rcases mem_union.mp h with h|h
    · simpa [sp i h] using hw.1 i h
    · simpa [sn i h] using hw.2 i h
  obtain ⟨b, hb⟩ := gp.interpolate (insert p (insert q Z))
    (by have := card_insert_le p (insert q Z); have := card_insert_le q Z; omega)
    (fun i ↦ if i = p then s i else if i = q then -s i else 0)
  have bp : s p * valAt xs b p = 1 := by rw [hb p (by simp), if_pos rfl, sq]
  have bq : s q * valAt xs b q = -1 := by
    rw [hb q (by simp), if_neg nq.1, if_pos rfl, mul_neg, sq]
  have bz (i) (hi : i ∈ Z) : valAt xs b i = 0 := by
    rw [hb i (by simp [hi]), if_neg (show i ≠ p by rintro rfl; contradiction),
      if_neg (show i ≠ q from fun e ↦ nq.2 (e ▸ hi))]
  obtain ⟨t, ht, safe, i, hi, neg, eq⟩ := first_tight (P ∪ Q)
    (fun i ↦ s i * valAt xs f i) (fun i ↦ s i * valAt xs b i)
    (by
      intro i hi
      refine ⟨pos i hi, fun he ↦ ?_⟩
      have e := (mul_eq_zero_iff_left (snz i)).mp he
      rcases mem_insert.mp (cover i hi e) with rfl | h
      · simp [bp]
      · simp [bz i h])
    ⟨q, hq, by simp [bq]⟩
  have signed (j) : s j * valAt xs (f + t • b) j =
      s j * valAt xs f j + t * (s j * valAt xs b j) := by
    rw [valAt_add, valAt_smul, mul_add, mul_left_comm _ t]
  have side (j) (hj : j ∈ P ∪ Q) : 0 ≤ s j * valAt xs (f + t • b) j := by
    rw [signed]; exact safe j hj
  refine ⟨f + t • b, ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun j hj ↦ ?_, ?_,
    i, hi, fun h ↦ ?_, ?_⟩
  · simpa only [sp j hj, one_mul] using side j (mem_union_left _ hj)
  · simpa only [sn j hj, neg_one_mul, neg_nonneg] using side j (mem_union_right _ hj)
  · simp [zero j hj, bz j hj]
  · have h : 0 < s p * valAt xs (f + t • b) p := by
      rw [signed, bp, mul_one]
      exact add_pos_of_nonneg_of_pos (pos p hp) ht
    exact right_ne_zero_of_mul h.ne'
  · simp [bz i h] at neg
  · exact (mul_eq_zero_iff_left (snz i)).mp ((signed i).trans eq)

theorem full_boundary (gp : GeneralPosition xs) (dis : Disjoint P Q)
    (big : d + 1 < (P ∪ Q).card) (f : Coeff d) (hf : f ≠ 0) (hw : WeakSplit xs P Q f) :
    ∃ r : DataRule n d, ∃ g : Coeff d, r.val ⊆ P ∪ Q ∧ g ≠ 0 ∧ WeakSplit xs P Q g ∧
      (∀ i ∈ r.val, valAt xs g i = 0) ∧ (∀ i ∈ P ∪ Q, valAt xs f i = 0 → i ∈ r.val) := by
  classical
  let Z := (P ∪ Q).filter (fun i ↦ valAt xs f i = 0)
  have sub : Z ⊆ P ∪ Q := filter_subset _ _
  have hz (i) (hi : i ∈ Z) := (mem_filter.mp hi).2
  have bound : Z.card ≤ d := by
    by_contra! h
    obtain ⟨U, hu, hc⟩ := exists_subset_card_eq (show d + 1 ≤ Z.card from h)
    exact hf (gp.unique U hc _ _ (fun i hi ↦ (hz i (hu hi)).trans (valAt_zero i).symm))
  rcases bound.eq_or_lt with he|hl
  · exact ⟨⟨Z, he⟩, f, sub, hf, hw, hz, fun _ h e ↦ mem_filter.mpr ⟨h,e⟩⟩
  have more : d < (P ∪ Q).card := by omega
  obtain ⟨p, hp, np⟩ := exists_mem_notMem_of_card_lt_card (hl.trans more)
  obtain ⟨g, hg, gz, gn, i, hi, ni, gi⟩ := turn gp dis more hw hl hz hp np
    (fun _ h e ↦ mem_insert_of_mem (mem_filter.mpr ⟨h, e⟩))
  have ne : g ≠ 0 := by intro h; simp [h] at gn
  have inc : Z ⊂ (P ∪ Q).filter (fun j ↦ valAt xs g j = 0) :=
    ⟨fun j h ↦ mem_filter.mpr ⟨sub h, gz j h⟩, fun h ↦ ni (h (mem_filter.mpr ⟨hi,gi⟩))⟩
  obtain ⟨r,u,hr,hn,hu,he,hc⟩ := full_boundary gp dis big g ne hg
  exact ⟨r,u,hr,hn,hu,he,fun j h e ↦ hc j h (gz j (mem_filter.mpr ⟨h,e⟩))⟩
termination_by d - ((P ∪ Q).filter (fun i ↦ valAt xs f i = 0)).card
decreasing_by
  have := card_lt_card inc
  change d - _ < d - Z.card
  omega

/-- Any coefficients vanishing on the same defining points preserve a weak split up to
swapping the two children. -/
theorem WeakSplit.reorient {r : DataRule n d} {f g : Coeff d} (w : WeakSplit xs P Q f)
    (gp : GeneralPosition xs) (hf : f ≠ 0)
    (fz : ∀ i ∈ r.val, valAt xs f i = 0) (gz : ∀ i ∈ r.val, valAt xs g i = 0) :
    WeakSplit xs P Q g ∨ WeakSplit xs Q P g := by
  by_cases all : ∀ i, i ∈ r.val
  · exact .inl ⟨fun j _ ↦ (gz j (all j)).ge, fun j _ ↦ (gz j (all j)).le⟩
  obtain ⟨i, ni⟩ := not_forall.mp all
  let c := valAt xs g i / valAt xs f i
  have e : g = c • f := by
    apply gp.unique (insert i r.val) (by simp [ni, r.property])
    intro j hj
    rw [valAt_smul]
    rcases mem_insert.mp hj with rfl | hj
    · exact (div_mul_cancel₀ _ (mt (zero_iff gp hf fz (r := r) j).mp ni)).symm
    · rw [fz j hj, gz j hj, mul_zero]
  rw [e]
  simp only [WeakSplit, valAt_smul]
  rcases le_total 0 c with hc | hc
  · exact .inl ⟨fun j h ↦ mul_nonneg hc (w.1 j h),
      fun j h ↦ mul_nonpos_of_nonneg_of_nonpos hc (w.2 j h)⟩
  · exact .inr ⟨fun j h ↦ mul_nonneg_of_nonpos_of_nonpos hc (w.2 j h),
      fun j h ↦ mul_nonpos_of_nonpos_of_nonneg hc (w.1 j h)⟩

/-- The set meets the child and leaves a strict point for any further split. -/
def Room (P I : Finset (Fin n)) : Prop :=
  (∃ i ∈ P, i ∈ I) ∧ (1 < P.card → ∃ i ∈ P, i ∉ I)

private theorem repair (gp : GeneralPosition xs) {H : Planes n d} (defn : Defines xs H)
    (dis : Disjoint P Q)
    (big : d + 1 < (P ∪ Q).card) (r : DataRule n d) (f : Coeff d)
    (sub : r.val ⊆ P ∪ Q) (hf : f ≠ 0) (hw : WeakSplit xs P Q f)
    (hz : ∀ i ∈ r.val, valAt xs f i = 0)
    {U V : Finset (Fin n)} (huv : U ∪ V = P ∪ Q) (disUV : Disjoint U V)
    (hu : ∃ i ∈ U, i ∈ r.val) (hv : ∃ i ∈ V, i ∈ r.val)
    (bad : ¬ Room U r.val) :
    ∃ s : DataRule n d, s.val ⊆ P ∪ Q ∧ Room U s.val ∧ Room V s.val ∧
      (WeakSplit xs P Q (H s).coeff ∨ WeakSplit xs Q P (H s).coeff) := by
  classical
  have fail : ¬ (1 < U.card → ∃ i ∈ U, i ∉ r.val) := fun h ↦ bad ⟨hu,h⟩
  push Not at fail
  obtain ⟨hc, hall⟩ := fail
  obtain ⟨p, hp, hpr⟩ := hu
  have eq := zero_iff gp hf hz (r := r)
  let Z := r.val.erase p
  have cz : Z.card + 1 = d := (card_erase_add_one hpr).trans r.property
  obtain ⟨g, wg, zg, pg, i, hi, ni, gi⟩ := turn gp dis (by omega) hw (show Z.card < d by omega)
    (fun j h ↦ hz j (mem_of_mem_erase h)) (sub hpr) (notMem_erase _ _)
    (fun j _ e ↦ insert_erase_subset _ _ ((eq j).mp e))
  let s : DataRule n d := ⟨insert i Z, (card_insert_of_notMem ni).trans cz⟩
  have gs (j) (h : j ∈ s.val) : valAt xs g j = 0 := by
    rcases mem_insert.mp h with rfl|h
    · exact gi
    · exact zg j h
  have other (j) (h : j ∈ r.val) (ne : j ≠ p) : j ∈ s.val :=
    mem_insert_of_mem (mem_erase.mpr ⟨ne,h⟩)
  have gn : g ≠ 0 := by intro h; simp [h] at pg
  refine ⟨s, insert_subset hi ((erase_subset _ _).trans sub),
    ⟨?_, fun _ ↦ ⟨p, hp, fun h ↦ pg (gs p h)⟩⟩, ⟨?_, fun _ ↦ ?_⟩, wg.reorient gp gn gs (defn s)⟩
  · obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p} : Finset _).card < U.card by simpa)
    exact ⟨a,ha,other a (hall a ha) (by simpa using na)⟩
  · obtain ⟨a,ha,h⟩ := hv
    exact ⟨a,ha,other a h (fun e ↦ disjoint_left.mp disUV (e.symm ▸ hp) ha)⟩
  · obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card
      ((card_insert_le i r.val).trans_lt (show r.val.card + 1 < (P ∪ Q).card by
        rw [r.property]; exact big))
    rw [← huv] at ha
    have n : a ∉ r.val := fun h ↦ na (mem_insert_of_mem h)
    refine ⟨a,(mem_union.mp ha).resolve_left (fun h ↦ n (hall a h)),fun h ↦ na ?_⟩
    exact insert_subset (mem_insert_self _ _) ((erase_subset p r.val).trans
      (subset_insert _ _)) h

theorem large_split (gp : GeneralPosition xs) (hd : 2 ≤ d)
    {H : Planes n d} (defn : Defines xs H)
    (dis : Disjoint P Q) (hp : P.Nonempty) (hq : Q.Nonempty) (big : d + 1 < (P ∪ Q).card)
    {a : Coeff d} (sep : ∀ i ∈ P, ∀ j ∈ Q, valAt xs a j < valAt xs a i) :
    ∃ r : DataRule n d, r.val ⊆ P ∪ Q ∧ Room P r.val ∧ Room Q r.val ∧
      (WeakSplit xs P Q (H r).coeff ∨ WeakSplit xs Q P (H r).coeff) := by
  obtain ⟨f,fn,fw,⟨p,pp,fp⟩,⟨q,qq,fq⟩⟩ := tight_pair gp hd hp hq (by omega) sep
  obtain ⟨r,g,sub,gn,gw,gz,cov⟩ := full_boundary gp dis big f fn fw
  have hp' : ∃ i ∈ P, i ∈ r.val := ⟨p,pp,cov p (mem_union_left _ pp) fp⟩
  have hq' : ∃ i ∈ Q, i ∈ r.val := ⟨q,qq,cov q (mem_union_right _ qq) fq⟩
  by_cases h : Room P r.val
  · by_cases h' : Room Q r.val
    · exact ⟨r, sub, h, h', gw.reorient gp gn gz (defn r)⟩
    · obtain ⟨s, hs, l, m, w⟩ :=
        repair gp defn dis big r g sub gn gw gz (union_comm Q P) dis.symm hq' hp' h'
      exact ⟨s, hs, m, l, w⟩
  · exact repair gp defn dis big r g sub gn gw gz rfl dis hp' hq' h

end Odt
