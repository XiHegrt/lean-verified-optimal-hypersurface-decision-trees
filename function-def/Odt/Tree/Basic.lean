import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace Odt

/-- A rule is identified by its defining sample indices, before any geometry. -/
abbrev DataRule (n d : ℕ) := {s : Finset (Fin n) // s.card = d}

structure AffineRule (d : ℕ) where
  a : Fin d → ℝ
  b : ℝ
  nonzero : a ≠ 0

inductive Tree (R Y : Type) where
  | leaf (label : Y)
  | node (pos : Tree R Y) (rule : R) (neg : Tree R Y)
  deriving Repr, DecidableEq

abbrev DataTree (n d : ℕ) (Y : Type) := Tree (DataRule n d) Y
abbrev AffineTree (d : ℕ) (Y : Type) := Tree (AffineRule d) Y

inductive Direction where
  | positive
  | negative
  | incompatible

abbrev Ancestry (n d : ℕ) := DataRule n d → DataRule n d → Direction

end Odt
