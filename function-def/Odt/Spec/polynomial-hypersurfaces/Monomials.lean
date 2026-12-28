import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic

namespace Odt
open Finset

/-- Exponents of degree at most r, excluding the intercept handled by the affine rule. -/
noncomputable def monomialIndices (D r : ℕ) : Finset (Fin D →₀ ℕ) :=
  ((range (r + 1)).biUnion (univ : Finset (Fin D)).finsuppAntidiag).erase 0

/-- The dimension of the feature space of nonconstant monomials. -/
noncomputable abbrev polyDim (D r : ℕ) : ℕ := (monomialIndices D r).card

/-- A common coordinate order for both the input lift and all coefficient vectors. -/
noncomputable def monomialIndex (D r : ℕ) : Fin (polyDim D r) ≃ ↥(monomialIndices D r) :=
  (monomialIndices D r).equivFin.symm

/-- The polynomial feature map with one coordinate per monomial of degree 1 through r. -/
noncomputable def polynomialFeatures (D r : ℕ) (x : Fin D → ℝ) (j : Fin (polyDim D r)) : ℝ :=
  (monomialIndex D r j).val.prod fun i a ↦ x i ^ a

end Odt
