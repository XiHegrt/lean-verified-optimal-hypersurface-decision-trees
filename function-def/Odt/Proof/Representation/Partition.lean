import Odt.Proof.Geometry.Basic
import Mathlib.Data.Finset.Image

namespace Odt
open Finset
variable {n d k : ℕ} {Y : Type} {xs : Dataset n d Y}
  {p : Fin n → Y} {S : Finset (Fin n)}

/-- Restrict a node's predictions to the samples routed to each child. -/
theorem predict_children {u v : AffineTree d Y} {r : AffineRule d}
    (ok : ∀ i ∈ S, predict (xs i).1 (.node u r v) = p i) :
    (∀ i ∈ S.filter (fun i ↦ 0 ≤ r.eval (xs i).1), predict (xs i).1 u = p i) ∧
    (∀ i ∈ S.filter (fun i ↦ ¬ 0 ≤ r.eval (xs i).1), predict (xs i).1 v = p i) := by
  constructor <;> intro i hi <;> obtain ⟨hi, h⟩ := mem_filter.mp hi <;>
    simpa [predict, h] using ok i hi

theorem label_bound [DecidableEq Y] (t : AffineTree d Y)
    (ok : ∀ i ∈ S, predict (xs i).1 t = p i) :
    (S.image p).card ≤ t.size + 1 := by
  classical
  induction t generalizing S with
  | leaf y =>
    have sub : S.image p ⊆ {y} :=
      image_subset_iff.mpr fun i hi ↦ mem_singleton.mpr (ok i hi).symm
    simpa [Tree.size] using card_le_card sub
  | node u r v hu hv =>
    let F (i : Fin n) := 0 ≤ r.eval (xs i).1
    let P := S.filter F
    let Q := S.filter (fun i ↦ ¬ F i)
    obtain ⟨left, right⟩ := predict_children ok
    have he : S = P ∪ Q := (filter_union_filter_not_eq _ _).symm
    rw [he, image_union, Tree.size]
    refine (card_union_le _ _).trans ?_
    exact (Nat.add_le_add (hu left) (hv right)).trans (by omega)

/-- Drop empty branches. A constant leaf may be split again with its label on both sides. -/
theorem split_task (gp : GeneralPosition xs) (hd : 2 ≤ d) (big : 1 < S.card)
    (t : AffineTree d Y) (ok : ∀ i ∈ S, predict (xs i).1 t = p i) :
    ∃ (P Q : Finset (Fin n)) (f : Coeff d) (u v : AffineTree d Y),
      P ∪ Q = S ∧ Disjoint P Q ∧ P.Nonempty ∧ Q.Nonempty ∧
      (∀ i ∈ P, ∀ j ∈ Q, valAt xs f j < valAt xs f i) ∧
      (∀ i ∈ P, predict (xs i).1 u = p i) ∧ (∀ i ∈ Q, predict (xs i).1 v = p i) ∧
      u.size + v.size ≤ t.size - 1 := by
  classical
  -- Keep the same budget when bypassing a node with an empty training branch.
  generalize bound : t.size - 1 = limit
  replace bound := bound.le
  induction t with
  | leaf y =>
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp big
    obtain ⟨f,hf⟩ := gp.interpolate {i,j}
      ((card_insert_le _ _).trans (by simp; omega)) (fun a ↦ if a = i then 1 else -1)
    let F (a : Fin n) := 0 ≤ valAt xs f a
    refine ⟨S.filter F,S.filter (fun a ↦ ¬ F a),f,.leaf y,.leaf y,
      filter_union_filter_not_eq _ _,disjoint_filter_filter_not _ _ _,
      ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩,⟨j,mem_filter.mpr ⟨hj,?_⟩⟩,?_,
      fun a h ↦ ok a (mem_filter.mp h).1,fun a h ↦ ok a (mem_filter.mp h).1,by simp [Tree.size]⟩
    · simp [F,hf i (by simp)]
    · simp [F,hf j (by simp),ne.symm]
    · exact fun _ h _ g ↦ lt_of_lt_of_le (lt_of_not_ge (mem_filter.mp g).2) (mem_filter.mp h).2
  | node u r v hu hv =>
    rw [Tree.size] at bound
    let F (i : Fin n) := 0 ≤ r.eval (xs i).1
    let P := S.filter F
    let Q := S.filter (fun i ↦ ¬ F i)
    have cover : P ∪ Q = S := filter_union_filter_not_eq _ _
    obtain ⟨left, right⟩ := predict_children ok
    rcases P.eq_empty_or_nonempty with hp | hp
    · rw [hp, empty_union] at cover
      exact hv (cover ▸ right) (by omega)
    rcases Q.eq_empty_or_nonempty with hq | hq
    · rw [hq, union_empty] at cover
      exact hu (cover ▸ left) (by omega)
    refine ⟨P, Q, r.coeff, u, v, cover, disjoint_filter_filter_not _ _ _, hp, hq, ?_,
      left, right, by omega⟩
    exact fun _ h _ g ↦ lt_of_lt_of_le (lt_of_not_ge (mem_filter.mp g).2) (mem_filter.mp h).2

theorem allocate {a b l m : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : k+1 < a+b)
    (hc : l+m ≤ k ∨ k+2 = a+b) :
    ∃ i j, i+j = k ∧ i < a ∧ j < b ∧ (l ≤ i ∨ i+1 = a) ∧ (m ≤ j ∨ j+1 = b) := by
  exact ⟨min (a-1) (max l (k+1-b)), k - min (a-1) (max l (k+1-b)), by omega⟩

variable [Nonempty Y]

theorem exists_affine_tree (hd : 2 ≤ d) (k : ℕ) :
    ∃ T : AffineTree d Y, T.size = k := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  induction k with
  | zero => exact ⟨.leaf y,rfl⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    have ne : (fun _ : Fin d ↦ (1 : ℝ)) ≠ 0 :=
      fun h ↦ one_ne_zero (congrFun h ⟨0,by omega⟩)
    exact ⟨.node t ⟨_,0,ne⟩ (.leaf y),by simp [Tree.size,ht]⟩

end Odt
