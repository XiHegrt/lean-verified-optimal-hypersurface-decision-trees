import Odt.Spec.«polynomial-hypersurfaces».Features
import Odt.Spec.«polynomial-hypersurfaces».Monomials
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

namespace Odt

/-- Scores of nonconstant real polynomials of total degree at most r. -/
def PolynomialSplit {D : ℕ} (r : ℕ) (f : (Fin D → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin D) ℝ, 0 < p.totalDegree ∧ p.totalDegree ≤ r ∧
    ∀ x, f x = MvPolynomial.eval x p

end Odt
