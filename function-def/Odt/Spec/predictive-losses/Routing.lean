import Odt.Spec.«predictive-losses».Leaves

namespace Odt

variable {n d : ℕ} {Y : Type}

/-- Every leaf has the prescribed label, and every pair in `L` follows the actual splits.
The relation can omit samples outside the current subtree. -/
def Routes (xs : Dataset n d Y) :
    (t : DataTree n d Unit) → AffineTree d Y → (Leaf t → Y) → (Fin n → Leaf t → Prop) → Prop
  | .leaf _, .leaf y, c, _ => y = c ()
  | .node u _ v, .node A g B, c, L =>
    (∀ i a, L i (Sum.inl a) → 0 ≤ g.eval (xs i).1) ∧
    (∀ i b, L i (Sum.inr b) → ¬ 0 ≤ g.eval (xs i).1) ∧
    Routes xs u A (fun a ↦ c (Sum.inl a)) (fun i a ↦ L i (Sum.inl a)) ∧
    Routes xs v B (fun b ↦ c (Sum.inr b)) (fun i b ↦ L i (Sum.inr b))
  | _, _, _, _ => False

end Odt
