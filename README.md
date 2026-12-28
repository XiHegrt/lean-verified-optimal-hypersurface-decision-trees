# Lean Verification of Optimal Hypersurface Decision Trees

This repository contains a Lean 4 formalization of the mathematical foundations of [Optimal Hypersurface Decision Trees](https://github.com/XiHegrt/Optimal-hypersurface-decision-trees). It formalizes an unpruned search for optimal decision trees and proves correctness results under the assumptions stated in the Lean theorems. This is a mathematical formalization associated with the original project; it does not establish correctness of its numerical implementation.

## Formalization

The main results are in [`Odt.Proof.Correctness`](function-def/Odt/Proof/Correctness.lean):

- `Odt.odt_correct`: global optimality for 0–1 loss with affine splits.
- `Odt.odt_predictive_correct`: global optimality for objectives expressed as a function of the training predictions.
- `Odt.odt_hypersurface_correct`: optimality for splits induced by a shared feature map.
- `Odt.odt_polynomial_correct`: optimality for nonconstant polynomial splits up to a prescribed degree.

These results have explicit hypotheses, including bounds on the dimension and tree size, general position, and properties of the defining hyperplanes. See the theorem statements for the precise assumptions. The scoring function is mathematical and noncomputable, and the results establish the existence of a realizing tree. Numerical implementation and pruning are outside the scope of these proofs.

The [proof guide](function-def/Odt/Proof/statements.md) describes the main statements and proof structure, and the [notation table](notation.md) relates paper notation to Lean definitions. [`Examples.lean`](Examples.lean) contains examples.

## Build

Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager. From the repository root, run:

```sh
lake exe cache get
lake build
```

The `lean-toolchain` file selects Lean `v4.30.0-rc2`; the project uses the matching mathlib revision specified in `lakefile.toml` and `lake-manifest.json`. Fetching dependencies and the mathlib cache requires network access.

## Layout

- `function-def/Odt/`: definitions, specifications, solver, and proofs.
- `function-def/Odt/Proof/Correctness.lean`: main correctness theorems.
- `notation.md`: correspondence between paper notation and Lean names.
- `Examples.lean`: examples of the formalization.
- `hodt.pdf`: local copy of the paper.

## Related work

Original project: [XiHegrt/Optimal-hypersurface-decision-trees](https://github.com/XiHegrt/Optimal-hypersurface-decision-trees).
