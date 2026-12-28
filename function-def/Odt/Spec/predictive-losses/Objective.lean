import Odt.Proof.Scoring.Score
import Mathlib.Data.Finset.Max

namespace Odt

variable {n d : ℕ} {Y β : Type}

/-- Two trees agreeing on the training sample must have the same objective value.
The map P can evaluate affine trees or trees with tests on an arbitrary input space. -/
def PredictionBased {T : Type} (P : T → Fin n → Y) (E : T → β) : Prop :=
  ∀ ⦃t u⦄, (∀ i, P t i = P u i) → E t = E u

/-- The minimum of F over all training predictions attainable by one shared leaf labeling. -/
noncomputable def predictiveScore [Fintype Y] [Nonempty Y] [LinearOrder β]
    (F : (Fin n → Y) → β) (xs : Dataset n d Y) (H : Planes n d) (t : DataTree n d Unit) : β := by
  classical
  let vectors := Finset.univ.filter fun p ↦ Fits xs H p t Finset.univ
  exact (vectors.image F).min' (by
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact ⟨_, Finset.mem_image_of_mem F (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fits_constant y t _⟩)⟩)

end Odt
