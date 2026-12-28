import Odt.Combinations.NestedCombs
import Odt.Tree.GenDTs
import Mathlib.Data.List.MinMax

namespace Odt

variable {n d : ℕ} {β : Type} [LinearOrder β] (A : Ancestry n d) (score : DataTree n d Unit → β)

/-- Select one candidate per configuration. The caller supplies the total scoring function. -/
def sodt (rs : List (DataRule n d)) : Option (DataTree n d Unit) :=
  (genDTs A rs).argmin score

/-- Discrete search only, before realizing any affine splits. -/
def odt (k : ℕ) : Option (DataTree n d Unit) :=
  ((nestedCombs n d k).filterMap (sodt A score)).argmin score

end Odt
