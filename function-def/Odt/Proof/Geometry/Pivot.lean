import Odt.Proof.Geometry.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

namespace Odt
open Finset

/-- Move to the first tight constraint in a finite system of affine inequalities. -/
theorem first_tight {ι : Type} (S : Finset ι) (a b : ι → ℝ)
    (safe : ∀ i ∈ S, 0 ≤ a i ∧ (a i = 0 → 0 ≤ b i))
    (move : ∃ i ∈ S, b i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i ∈ S, 0 ≤ a i + t * b i) ∧
      ∃ i ∈ S, b i < 0 ∧ a i + t * b i = 0 := by
  classical
  obtain ⟨x, hx, hbx⟩ := move
  obtain ⟨i, hi, hmin⟩ := exists_min_image (S.filter (fun j ↦ b j < 0))
    (fun j ↦ a j / -b j) ⟨x, mem_filter.mpr ⟨hx, hbx⟩⟩
  obtain ⟨hi, hb⟩ := mem_filter.mp hi
  have ha : 0 < a i := lt_of_le_of_ne (safe i hi).1
    (fun he ↦ hb.not_ge ((safe i hi).2 he.symm))
  have ht := div_pos ha (neg_pos.mpr hb)
  refine ⟨_, ht, fun j hj ↦ ?_, i, hi, hb, ?_⟩
  · rcases lt_or_ge (b j) 0 with hn | hn
    · have := (le_div_iff₀ (neg_pos.mpr hn)).mp (hmin j (mem_filter.mpr ⟨hj, hn⟩))
      linarith
    · exact add_nonneg (safe j hj).1 (mul_nonneg ht.le hn)
  · have := div_mul_cancel₀ (a i) (neg_ne_zero.mpr hb.ne)
    linarith

variable {n d : ℕ} {Y : Type} {xs : Dataset n d Y} {P Q : Finset (Fin n)}

def WeakSplit (xs : Dataset n d Y) (P Q : Finset (Fin n)) (f : Coeff d) : Prop :=
  (∀ i ∈ P, 0 ≤ valAt xs f i) ∧ (∀ i ∈ Q, valAt xs f i ≤ 0)

/-- Rotate until the lowest positive and highest negative projections coincide. -/
theorem tight_pair (gp : GeneralPosition xs) (hd : 2 ≤ d)
    (hp : P.Nonempty) (hq : Q.Nonempty) (hcard : 2 < (P ∪ Q).card)
    {f : Coeff d} (sep : ∀ i ∈ P, ∀ j ∈ Q, valAt xs f j < valAt xs f i) :
    ∃ g : Coeff d, g ≠ 0 ∧ WeakSplit xs P Q g ∧
      (∃ i ∈ P, valAt xs g i = 0) ∧ (∃ i ∈ Q, valAt xs g i = 0) := by
  classical
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  have cp : ( {p,q} : Finset (Fin n)).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card (cp.trans_lt hcard)
  obtain ⟨b, hb⟩ := gp.interpolate (insert z {p,q}) ((card_insert_le _ _).trans (by omega))
    (fun i ↦ if i = z then (if z ∈ P then -1 else 1) else 0)
  simp only [mem_insert, mem_singleton, not_or] at hz'
  have bp : valAt xs b p = 0 := by rw [hb p (by simp), if_neg (Ne.symm hz'.1)]
  have bq : valAt xs b q = 0 := by rw [hb q (by simp), if_neg (Ne.symm hz'.2)]
  have bz := hb z (by simp)
  rw [if_pos rfl] at bz
  have mov : ∃ ij ∈ P ×ˢ Q, valAt xs b ij.1 - valAt xs b ij.2 < 0 := by
    by_cases h : z ∈ P
    · exact ⟨(z,q), mem_product.mpr ⟨h,hq⟩, by simp [bz,h,bq]⟩
    · exact ⟨(p,z), mem_product.mpr ⟨hp,(mem_union.mp hz).resolve_left h⟩, by simp [bp,bz,h]⟩
  obtain ⟨t, _, hall, ⟨i,j⟩, hij, _, he⟩ := first_tight (P ×ˢ Q)
    (fun ij ↦ valAt xs f ij.1 - valAt xs f ij.2)
    (fun ij ↦ valAt xs b ij.1 - valAt xs b ij.2)
    (fun ij h ↦ by
      have ht := sub_pos.mpr (sep _ (mem_product.mp h).1 _ (mem_product.mp h).2)
      exact ⟨ht.le, fun e ↦ (ht.ne' e).elim⟩) mov
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  let u := f + t • b
  let g : Coeff d := u + (0, -valAt xs u j)
  have eg (a) : valAt xs g a = valAt xs u a - valAt xs u j := by
    rw [show g = _ from rfl, valAt_add]
    simp [valAt, sub_eq_add_neg]
  have eq : valAt xs u i = valAt xs u j := by
    simp only [u, valAt_add, valAt_smul]; dsimp at he; linarith
  have weak (x) (hx : x ∈ P) (y) (hy : y ∈ Q) : valAt xs u y ≤ valAt xs u x := by
    have h := hall (x,y) (mem_product.mpr ⟨hx, hy⟩)
    simp only [u, valAt_add, valAt_smul]; dsimp at h; linarith
  refine ⟨g, ?_, ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, ⟨i, hi, ?_⟩, j, hj, ?_⟩
  · intro e
    have a := eg p
    have c := eg q
    rw [e, valAt_zero] at a c
    simp only [u, valAt_add, valAt_smul, bp, bq] at a c
    linarith [sep p hp q hq]
  · rw [eg]; exact sub_nonneg.mpr (weak x hx j hj)
  · rw [eg, ← eq]; exact sub_nonpos.mpr (weak i hi y hy)
  · rw [eg, eq, sub_self]
  · rw [eg, sub_self]

end Odt
