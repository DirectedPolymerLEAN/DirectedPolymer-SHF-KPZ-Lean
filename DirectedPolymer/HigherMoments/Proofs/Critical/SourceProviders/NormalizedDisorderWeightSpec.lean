/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Providers.NormalizedDisorderWeightSpec.
Original source fingerprint: e9385616f72c65838dee6e941206d82c5f733a5656c212a0e9dd4b4428a21748.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedDisorderWeight

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
public section

theorem normalizedDisorderWeight_spec : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν),
  (∀ y : ℝ, 0 < normalizedDisorderWeight ν β hExp y) ∧
    Integrable (normalizedDisorderWeight ν β hExp) ν ∧
    (∫ y, normalizedDisorderWeight ν β hExp y ∂ν) = 1
) := by
  intro ν _ β hExp
  refine ⟨fun y => Real.exp_pos _, ?_, ?_⟩
  · change Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y - cgf id ν (β : ℝ))) ν
    simpa only [Real.exp_sub] using hExp.div_const (Real.exp (cgf id ν (β : ℝ)))
  · simp only [normalizedDisorderWeight, Real.exp_sub, exp_cgf (X := id) hExp]
    rw [integral_div]
    exact div_self (mgf_pos (X := id) hExp).ne'

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
