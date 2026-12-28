import Odt.Spec.«polynomial-hypersurfaces».Polynomial
import Odt.Proof.«Poly-hypersurfaces».Monomials

namespace Odt
open MvPolynomial

variable {D : ℕ}

/-- Polynomial scores of positive total degree at most r are exactly the affine scores
on the nonconstant monomials, including equality on the decision boundary. -/
theorem polynomial_split_iff (r : ℕ) (f : (Fin D → ℝ) → ℝ) :
    PolynomialSplit r f ↔ FeatureSplit (polynomialFeatures D r) f := by
  classical
  let idx (j : Fin (polyDim D r)) := (monomialIndex D r j).val
  have inj : Function.Injective idx := Subtype.val_injective.comp (monomialIndex D r).injective
  have bounds (j) : idx j ≠ 0 ∧ ((idx j).sum fun _ a ↦ a) ≤ r :=
    mem_monomialIndices.mp (monomialIndex D r j).property
  let poly (w : Fin (polyDim D r) → ℝ) (b : ℝ) :=
    (∑ j, monomial (idx j) (w j)) + C b
  have coord (w b j) : coeff (idx j) (poly w b) = w j := by
    simp [poly, coeff_sum, inj.eq_iff, (bounds j).1.symm]
  have eval_poly (w b x) : eval x (poly w b) = (∑ j, w j * polynomialFeatures D r x j) + b := by
    simp only [poly, map_add, map_sum, eval_monomial, eval_C, polynomialFeatures, idx]
  constructor
  · rintro ⟨p, pos, le, hf⟩
    let w (j) := p.coeff (idx j)
    have expand : p = poly w (p.coeff 0) := by
      ext m
      by_cases hm : m ∈ monomialIndices D r
      · obtain ⟨j, he⟩ := (monomialIndex D r).surjective ⟨m, hm⟩
        have e : idx j = m := congrArg Subtype.val he
        rw [← e, coord]
      have outside (j) : idx j ≠ m := fun h ↦ hm (h ▸ (monomialIndex D r j).property)
      by_cases h : m = 0
      · subst m
        simp [poly, coeff_sum, outside]
      have zero : p.coeff m = 0 := by
        by_contra nz
        exact hm (mem_monomialIndices.mpr ⟨h, (le_totalDegree (mem_support_iff.mpr nz)).trans le⟩)
      simp [poly, coeff_sum, outside, zero, Ne.symm h]
    have ne : w ≠ 0 := by
      intro hz
      apply pos.ne'
      apply totalDegree_eq_zero_iff_eq_C.mpr
      simpa [hz, poly] using expand
    refine ⟨⟨w, p.coeff 0, ne⟩, fun x ↦ ?_⟩
    exact (hf x).trans ((congrArg (eval x) expand).trans (eval_poly _ _ _))
  · rintro ⟨a, hf⟩
    refine ⟨poly a.a a.b, Nat.pos_of_ne_zero ?_, ?_, fun x ↦ (hf x).trans (eval_poly _ _ _).symm⟩
    · intro hz
      apply a.nonzero
      funext j
      rw [← coord a.a a.b j, totalDegree_eq_zero_iff_eq_C.mp hz]
      simp [(bounds j).1.symm]
    · refine (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le ?_) (by simp))
      exact fun j _ ↦ (totalDegree_monomial_le _ _).trans (bounds j).2

end Odt
