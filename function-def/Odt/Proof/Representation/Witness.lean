import Odt.Proof.Geometry.Boundary
import Odt.Proof.Representation.Realization
import Odt.Proof.Search.Enumeration

namespace Odt
open Finset

variable {n d k : ℕ} {Y : Type} {xs : Dataset n d Y} {H : Planes n d}
  {p : Fin n → Y} {S P Q : Finset (Fin n)}

noncomputable def ancestry (xs : Dataset n d Y) (H : Planes n d) : Ancestry n d := by
  classical
  exact fun r s ↦ if r = s then .incompatible
    else if ∀ i ∈ s.val, 0 ≤ valAt xs (H r).coeff i then .positive
    else if ∀ i ∈ s.val, valAt xs (H r).coeff i ≤ 0 then .negative
    else .incompatible

structure Witness (xs : Dataset n d Y) (H : Planes n d) (p : Fin n → Y)
    (S : Finset (Fin n)) (k : ℕ) (t : DataTree n d Unit) : Prop where
  fits : Fits xs H p t S
  compat : Compatible (ancestry xs H) t
  size : t.size = k

theorem Witness.distinct {t : DataTree n d Unit} (h : Witness xs H p S k t) :
    t.preorder.Nodup :=
  h.compat.nodup (by simp [ancestry])

theorem Witness.generated {t : DataTree n d Unit} (h : Witness xs H p S k t) :
    Generated (ancestry xs H) k t :=
  enumeration h.compat h.distinct h.size

theorem Witness.leaf (y : Y) (h : ∀ i ∈ S, p i = y) :
    Witness xs H p S 0 (.leaf ()) :=
  ⟨⟨y, h⟩, trivial, rfl⟩

/-- Combine two subtrees, swapping children to match the fixed orientation. -/
theorem join_witness (gp : GeneralPosition xs) (defn : Defines xs H)
    {r : DataRule n d} {a b : ℕ} {u v : DataTree n d Unit}
    (cover : ∀ i ∈ S, i ∈ P ∨ i ∈ Q)
    (w : WeakSplit xs P Q (H r).coeff ∨ WeakSplit xs Q P (H r).coeff)
    (l : Witness xs H p P a u) (m : Witness xs H p Q b v)
    (lu : ∀ s ∈ u.preorder, s.val ⊆ P ∪ r.val ∧ s ≠ r)
    (mv : ∀ s ∈ v.preorder, s.val ⊆ Q ∪ r.val ∧ s ≠ r) :
    ∃ t, Witness xs H p S (a+b+1) t ∧
      ∀ s ∈ t.preorder, s = r ∨ s ∈ u.preorder ∨ s ∈ v.preorder := by
  have aux {P Q : Finset (Fin n)} {a b : ℕ} {u v : DataTree n d Unit}
      (cover : ∀ i ∈ S, i ∈ P ∨ i ∈ Q) (w : WeakSplit xs P Q (H r).coeff)
      (l : Witness xs H p P a u) (m : Witness xs H p Q b v)
      (lu : ∀ s ∈ u.preorder, s.val ⊆ P ∪ r.val ∧ s ≠ r)
      (mv : ∀ s ∈ v.preorder, s.val ⊆ Q ∪ r.val ∧ s ≠ r) :
      Witness xs H p S (a+b+1) (.node u r v) := by
    have pos (s) (h : s ∈ u.preorder) : ancestry xs H r s = .positive := by
      have side (i) (hi : i ∈ s.val) : 0 ≤ valAt xs (H r).coeff i := by
        rcases mem_union.mp ((lu s h).1 hi) with hi|hi
        · exact w.1 i hi
        · exact (defn r i hi).ge
      unfold ancestry
      rw [if_neg (Ne.symm (lu s h).2), if_pos side]
    have neg (s) (h : s ∈ v.preorder) : ancestry xs H r s = .negative := by
      have side (i) (hi : i ∈ s.val) : valAt xs (H r).coeff i ≤ 0 := by
        rcases mem_union.mp ((mv s h).1 hi) with hi|hi
        · exact w.2 i hi
        · exact (defn r i hi).le
      have hn : ¬ ∀ i ∈ s.val, 0 ≤ valAt xs (H r).coeff i := by
        intro hp
        apply (mv s h).2
        apply Subtype.ext
        exact eq_of_subset_of_card_le
          (fun i hi ↦ (defn.exact gp r i).mp (le_antisymm (side i hi) (hp i hi)))
          (by rw [r.property, s.property])
      unfold ancestry
      rw [if_neg (Ne.symm (mv s h).2), if_neg hn, if_pos side]
    exact ⟨⟨P, Q, cover, w.1, w.2, l.fits, m.fits⟩, ⟨pos, neg, l.compat, m.compat⟩,
      by simp [Tree.size, l.size, m.size]⟩
  rcases w with w|w
  · exact ⟨_,aux cover w l m lu mv, by simp [Tree.preorder]⟩
  · rw [Nat.add_comm a b]
    refine ⟨_,aux (fun i hi ↦ (cover i hi).symm) w m l mv lu, ?_⟩
    simp only [Tree.preorder, List.mem_cons, List.mem_append]
    tauto

end Odt
