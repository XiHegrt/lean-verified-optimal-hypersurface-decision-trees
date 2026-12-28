import Odt.Spec.OdtSpec

namespace Odt

variable {n d : ℕ} {X Y R : Type}

/-- Apply the same feature map to each training input and retain the labels. -/
def liftDataset (φ : X → Fin d → ℝ) (xs : Fin n → X × Y) : Dataset n d Y :=
  fun i ↦ (φ (xs i).1, (xs i).2)

/-- An input-space test branches on the sign of a real-valued function. -/
abbrev TestTree (X Y : Type) := Tree (X → ℝ) Y

/-- All affine scores in the fixed features, with nonzero normal. -/
def FeatureSplit (φ : X → Fin d → ℝ) (f : X → ℝ) : Prop :=
  ∃ a : AffineRule d, ∀ x, f x = a.eval (φ x)

/-- Every internal node uses a rule from the specified family. -/
def Tree.Uses (P : R → Prop) : Tree R Y → Prop
  | .leaf _ => True
  | .node l f r => P f ∧ l.Uses P ∧ r.Uses P

/-- Substitute the features at each split while preserving the ordered tree and leaf labels. -/
noncomputable def pullback (φ : X → Fin d → ℝ) : AffineTree d Y → TestTree X Y
  | .leaf y => .leaf y
  | .node l a r => .node (pullback φ l) (fun x ↦ a.eval (φ x)) (pullback φ r)

/-- Evaluate a test tree with boundary ties sent to the positive child. -/
noncomputable def testPredict (x : X) : TestTree X Y → Y
  | .leaf y => y
  | .node l f r => if 0 ≤ f x then testPredict x l else testPredict x r

/-- The predictions on the original training inputs. -/
noncomputable def testPredictions (xs : Fin n → X × Y) (T : TestTree X Y) : Fin n → Y :=
  fun i ↦ testPredict (xs i).1 T

/-- Optimality among size-k trees whose split functions lie in the family P. -/
def testSpec {β : Type} [Preorder β] (P : (X → ℝ) → Prop) (k : ℕ)
    (E : TestTree X Y → β) (T : TestTree X Y) : Prop :=
  T.Uses P ∧ T.size = k ∧ ∀ V, V.Uses P → V.size = k → E T ≤ E V

end Odt
