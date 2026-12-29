/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.ConditionalRenewalExpectation.
Original source fingerprint: 40e8efcac51765f7038f509021b4cddd7eafd425ccd58c761dd4d3c8c1b7a826.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.PreviousMarkedTime
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionProbability
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction
public import Mathlib.Data.Fintype.Powerset

open scoped BigOperators Classical Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningConditionalRenewalExpectation {d N : ℕ}
    (hd : 0 < d) (_hd3 : 3 ≤ d) (a b : Fin (N + 1)) (_hab : a ≤ b)
    (F : (A : Finset ↥(Finset.Icc (1 : ℕ) N)) →
      (∀ k ∈ A, a.val < k.val) → ℝ) : ℝ :=
  let patterns := {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
    (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
      max a.val (A.sup (fun k => k.val)) = b.val}
  let weight (A : patterns) : ℝ :=
    ∏ k ∈ A.val,
      walkCollisionProbability hd
          (k.val - max a.val (walkPinningPreviousMarkedTime A.val k).val) /
        (walkCollisionGreenFunction hd).toReal
  (∑ A : patterns, weight A * F A.val (fun k hk => (A.property.1 k hk).1)) /
    (∑ A : patterns, weight A)
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
