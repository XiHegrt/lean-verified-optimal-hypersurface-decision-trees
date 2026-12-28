import Odt.Proof.Geometry.Perturbation

namespace Odt

variable {n d : ℕ} {Y : Type}

/-- One shared label per leaf. Boundary samples may be assigned to either child. -/
def Fits (xs : Dataset n d Y) (H : Planes n d) (p : Fin n → Y) :
    DataTree n d Unit → Finset (Fin n) → Prop
  | .leaf _, S => ∃ y, ∀ i ∈ S, p i = y
  | .node u r v, S => ∃ P Q : Finset (Fin n),
    (∀ i ∈ S, i ∈ P ∨ i ∈ Q) ∧
    (∀ i ∈ P, 0 ≤ valAt xs (H r).coeff i) ∧ (∀ i ∈ Q, valAt xs (H r).coeff i ≤ 0) ∧
    Fits xs H p u P ∧ Fits xs H p v Q

def Realizes (xs : Dataset n d Y) (H : Planes n d) (δ : ℝ) :
    DataTree n d Unit → AffineTree d Y → Prop
  | .leaf _, .leaf _ => True
  | .node u r v, .node l f m =>
    Admissible xs δ (H r) f ∧ Realizes xs H δ u l ∧ Realizes xs H δ v m
  | _, _ => False

end Odt
