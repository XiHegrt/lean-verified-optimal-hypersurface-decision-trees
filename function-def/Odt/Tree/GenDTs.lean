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
def genDTsPerm (rs : List (DataRule n d)) : List (DataTree n d Unit) :=
  rs.permutations'.filterMap (insertAll A)

/-- Each rule in turn is reserved for the last insertion. -/
def candidates {α : Type} [BEq α] (rs : List α) : List (α × List α) :=
  rs.map fun r ↦ (r, rs.erase r)

/-- Insert the last rule in every smaller tree, discarding incompatible insertions. -/
def updates (r : DataRule n d) (ts : List (DataTree n d Unit)) : List (DataTree n d Unit) :=
  ts.filterMap (update A r)

/-- Structural recursion on the number of rules remaining in the configuration. -/
def genDTsAux : ℕ → List (DataRule n d) → List (DataTree n d Unit)
  | 0, _ => [.leaf ()]
  | k + 1, rs => (candidates rs).flatMap fun (r, rest) ↦ updates A r (genDTsAux k rest)

/-- The paper's generator, with training data supplied separately during scoring. -/
def genDTs (rs : List (DataRule n d)) : List (DataTree n d Unit) :=
  genDTsAux A rs.length rs

end Odt
