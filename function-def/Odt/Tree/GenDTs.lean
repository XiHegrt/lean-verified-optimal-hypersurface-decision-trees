import Odt.Tree.Basic
import Mathlib.Data.List.Permutation

namespace Odt

variable {n d : ℕ} (A : Ancestry n d)

def update (r : DataRule n d) : DataTree n d Unit → Option (DataTree n d Unit)
  | .leaf () => some (.node (.leaf ()) r (.leaf ()))
  | .node u s v =>
    match A s r with
    | .positive => (update r u).map fun u' ↦ .node u' s v
    | .negative => (update r v).map fun v' ↦ .node u s v'
    | .incompatible => none

def insertAll (order : List (DataRule n d)) : Option (DataTree n d Unit) :=
  order.foldlM (fun t r ↦ update A r t) (.leaf ())

/-- Try every insertion order, skipping failed insertions. -/
def genDTs (rs : List (DataRule n d)) : List (DataTree n d Unit) :=
  rs.permutations'.filterMap (insertAll A)

end Odt
