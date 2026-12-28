import Odt.Tree.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace Odt

variable {R Y : Type} {n d : ℕ}

/-- Count every split, including splits with an empty training branch. -/
def Tree.size : Tree R Y → ℕ
  | .leaf _ => 0
  | .node pos _ neg => pos.size + neg.size + 1

/-- An optimal labelled affine tree among all ordered full binary trees of size k.
The objective closes over the training data. All tied minimizers satisfy the specification. -/
def odtSpec {β : Type} [Preorder β] (k : ℕ) (objective : AffineTree d Y → β)
    (t : AffineTree d Y) : Prop :=
  t.size = k ∧ ∀ u : AffineTree d Y, u.size = k → objective t ≤ objective u

abbrev Dataset (n d : ℕ) (Y : Type) := Fin n → (Fin d → ℝ) × Y

noncomputable def AffineRule.eval (r : AffineRule d) (x : Fin d → ℝ) : ℝ :=
  (∑ j, r.a j * x j) + r.b

/-- An affine tree sends a boundary point to the positive child. -/
noncomputable def predict (x : Fin d → ℝ) : AffineTree d Y → Y
  | .leaf y => y
  | .node pos r neg => if 0 ≤ r.eval x then predict x pos else predict x neg

/-- The training prediction vector to which a prediction-based objective is applied. -/
noncomputable abbrev predictions {n d : ℕ} {Y : Type} (xs : Dataset n d Y)
    (T : AffineTree d Y) : Fin n → Y :=
  fun i ↦ predict (xs i).1 T

/-- Number of misclassified training samples. -/
noncomputable def loss01 [DecidableEq Y] (xs : Dataset n d Y) (t : AffineTree d Y) : ℕ :=
  ∑ i, if predict (xs i).1 t = (xs i).2 then 0 else 1

end Odt
