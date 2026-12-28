import Odt

open Odt

-- One empty choice differs from no choice.
example : kcombs 0 [0, 1, 2] = [[]] := by decide
example : kcombs 4 [0, 1, 2] = [] := by decide

-- Three possible pairs of two-point defining sets.
example : (nestedCombs 3 2 2).length = 3 := by decide

-- Synthetic ancestry tables isolate the effect of insertion failures.
-- Neither table is assumed to come from affine data.
private def blocked : Ancestry 3 2 := fun _ _ ↦ .incompatible
private def allowed : Ancestry 3 2 := fun _ _ ↦ .positive

example : odt blocked (fun _ ↦ 0) 2 = none := by decide
example : (odt allowed (fun _ ↦ 0) 2).isSome = true := by decide

#eval kcombs 2 [0, 1, 2]
#eval nestedCombs 3 2 2
#eval odt blocked (fun _ ↦ 0) 2
#eval odt allowed (fun _ ↦ 0) 2

-- The defining set is independent of the order of its indices.
example : (⟨{0, 1}, by decide⟩ : DataRule 3 2) = ⟨{1, 0}, by decide⟩ := by decide

example : DataTree 3 2 Bool :=
  .node (.leaf true) ⟨{0, 1}, by decide⟩ (.leaf false)

example : AffineTree 2 Bool :=
  .node (.leaf true) ⟨fun _ ↦ 1, 0, by
    intro h
    have heq := congrFun h 0
    exact one_ne_zero heq⟩ (.leaf false)

-- Any size-k affine tree with zero errors is optimal for 0–1 loss.
example {n d k : ℕ} {Y : Type} [DecidableEq Y] (xs : Dataset n d Y) (t : AffineTree d Y)
    (hs : t.size = k) (h : loss01 xs t = 0) : odtSpec k (loss01 xs) t := by
  exact ⟨hs, fun _ _ ↦ h ▸ Nat.zero_le _⟩

example {d : ℕ} (r : AffineRule d) (x : Fin d → ℝ) (h : r.eval x = 0) :
    predict x (.node (.leaf true) r (.leaf false)) = true := by
  simp [predict, h]

-- The paper's non-additive disagreement penalty on the first two predictions.
example {k : ℕ} {xs : Dataset 4 2 Bool} {H : Planes 4 2} {δ : ℝ}
    (gp : GeneralPosition xs) (hk : k < 4) (hd : Defines xs H) (hδ : 0 < δ) :
    let F := fun p : Fin 4 → Bool ↦ if p 0 = p 1 then (0 : ℝ) else 1
    ∃ t T, odt (ancestry xs H) (predictiveScore F xs H) k = some t ∧
      Realizes xs H δ t T ∧ odtSpec k (F ∘ predictions xs) T := by
  intro F
  exact odt_predictive_correct gp (by decide) (by decide) hk hd hδ F

-- The two-dimensional quadratic lift has five nonconstant coordinates.
example : polyDim 2 2 = 5 := by rw [polyDim_eq]; decide

-- The paper's hyperbola is the inverse image of the line z₂ = b under a smaller lift.
example (b : ℝ) :
    FeatureSplit (fun x : Fin 2 → ℝ ↦ ![x 0, x 0 * x 1]) (fun x ↦ x 0 * x 1 - b) := by
  refine ⟨⟨![0, 1], -b, fun h ↦ one_ne_zero (congrFun h 1)⟩, fun x ↦ ?_⟩
  simp [AffineRule.eval, Fin.sum_univ_two, sub_eq_add_neg]

-- The pullback keeps the positive branch at a tie, even for a nonlinear feature map.
example {X : Type} {d : ℕ} (φ : X → Fin d → ℝ) (x : X) (r : AffineRule d)
    (h : r.eval (φ x) = 0) :
    testPredict x (pullback φ (.node (.leaf true) r (.leaf false))) = true := by
  simp [predict, h]

-- With equal scores, the paper tries a as the last insertion first, so b is the root.
example :
    let a : DataRule 3 2 := ⟨{0, 1}, by decide⟩
    let b : DataRule 3 2 := ⟨{0, 2}, by decide⟩
    sodt allowed (fun _ ↦ 0) [a, b] = insertAll allowed [b, a] ∧
      (genDTsPerm allowed [a, b]).argmin (fun _ ↦ 0) = insertAll allowed [a, b] ∧
      insertAll allowed [b, a] ≠ insertAll allowed [a, b] := by decide

-- A failed insertion eliminates every order of the two incompatible rules.
example :
    let a : DataRule 3 2 := ⟨{0, 1}, by decide⟩
    let b : DataRule 3 2 := ⟨{0, 2}, by decide⟩
    genDTs blocked [a, b] = [] := by decide
