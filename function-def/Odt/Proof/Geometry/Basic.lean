import Odt.Spec.OdtSpec
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Odt

variable {n d : ℕ} {Y : Type} {xs : Dataset n d Y}

abbrev Coeff (d : ℕ) := (Fin d → ℝ) × ℝ

noncomputable def valAt (xs : Dataset n d Y) (f : Coeff d) (i : Fin n) : ℝ :=
  (∑ j, f.1 j * (xs i).1 j) + f.2

def AffineRule.coeff (r : AffineRule d) : Coeff d := (r.a, r.b)

@[simp] theorem valAt_zero (i : Fin n) : valAt xs 0 i = 0 := by simp [valAt]

@[simp] theorem valAt_add (f g : Coeff d) (i : Fin n) :
    valAt xs (f + g) i = valAt xs f i + valAt xs g i := by
  simp [valAt, add_mul, Finset.sum_add_distrib]; ring

@[simp] theorem valAt_smul (c : ℝ) (f : Coeff d) (i : Fin n) :
    valAt xs (c • f) i = c * valAt xs f i := by
  simp [valAt, mul_add, Finset.mul_sum, mul_assoc]

/-- Affine general position in interpolation form. At d+1 points the coefficients are unique. -/
structure GeneralPosition (xs : Dataset n d Y) : Prop where
  interpolate : ∀ S : Finset (Fin n), S.card ≤ d + 1 → ∀ y : Fin n → ℝ,
    ∃ f : Coeff d, ∀ i ∈ S, valAt xs f i = y i
  unique : ∀ S : Finset (Fin n), S.card = d + 1 → ∀ f g : Coeff d,
    (∀ i ∈ S, valAt xs f i = valAt xs g i) → f = g

abbrev Planes (n d : ℕ) := DataRule n d → AffineRule d

def Defines (xs : Dataset n d Y) (H : Planes n d) : Prop :=
  ∀ r i, i ∈ r.val → valAt xs (H r).coeff i = 0

theorem zero_iff (gp : GeneralPosition xs) {r : DataRule n d} {f : Coeff d}
    (hf : f ≠ 0) (hz : ∀ i ∈ r.val, valAt xs f i = 0) (i : Fin n) :
    valAt xs f i = 0 ↔ i ∈ r.val := by
  refine ⟨fun hi ↦ ?_, hz i⟩
  by_contra hn
  apply hf
  apply gp.unique (insert i r.val) (by simp [hn, r.property])
  intro j hj
  rw [valAt_zero]
  rcases Finset.mem_insert.mp hj with rfl | h
  · exact hi
  · exact hz j h

theorem Defines.exact {H : Planes n d} (h : Defines xs H) (gp : GeneralPosition xs)
    (r : DataRule n d) (i : Fin n) : valAt xs (H r).coeff i = 0 ↔ i ∈ r.val :=
  zero_iff gp (fun e ↦ (H r).nonzero (congrArg Prod.fst e)) (h r) i

open Finset in
theorem exists_planes (gp : GeneralPosition xs) (hd : 2 ≤ d) (hn : d < n) :
    ∃ H, Defines xs H := by
  classical
  have aux (r : DataRule n d) :
      ∃ a : AffineRule d, ∀ j ∈ r.val, valAt xs a.coeff j = 0 := by
    obtain ⟨i,_,ni⟩ := exists_mem_notMem_of_card_lt_card
      (show r.val.card < (univ : Finset (Fin n)).card by simpa [r.property])
    obtain ⟨f,hf⟩ := gp.interpolate (insert i r.val) (by simp [ni,r.property])
      (fun j ↦ if j = i then 1 else 0)
    have zero (j) (hj : j ∈ r.val) : valAt xs f j = 0 := by
      have ne : j ≠ i := fun e ↦ ni (e ▸ hj)
      simpa [ne] using hf j (mem_insert_of_mem hj)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < r.val.card by rw [r.property]; omega)
    have ne : f.1 ≠ 0 := by
      intro h
      have eq : valAt xs f j = valAt xs f i := by simp [valAt,h]
      rw [zero j hj,hf i (by simp)] at eq
      simp at eq
    exact ⟨⟨f.1,f.2,ne⟩,zero⟩
  exact ⟨fun r ↦ (aux r).choose,fun r ↦ (aux r).choose_spec⟩

end Odt
