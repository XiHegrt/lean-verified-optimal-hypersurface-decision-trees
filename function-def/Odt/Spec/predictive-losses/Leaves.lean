import Odt.Proof.Geometry.Basic

namespace Odt

variable {n d : ℕ} {Y : Type}

/-- Leaf positions in a candidate tree. The two children have disjoint sets of leaves. -/
def Leaf : DataTree n d Unit → Type
  | .leaf _ => Unit
  | .node u _ v => Leaf u ⊕ Leaf v

/-- A sample can follow a path if each split allows the chosen sign, including ties. -/
def Reachable (xs : Dataset n d Y) (H : Planes n d) :
    (t : DataTree n d Unit) → Fin n → Leaf t → Prop
  | .leaf _, _, _ => True
  | .node u r v, i, l => Sum.elim
      (fun a ↦ 0 ≤ valAt xs (H r).coeff i ∧ Reachable xs H u i a)
      (fun b ↦ valAt xs (H r).coeff i ≤ 0 ∧ Reachable xs H v i b) l

end Odt
