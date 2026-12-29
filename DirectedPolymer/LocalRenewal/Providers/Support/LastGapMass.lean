module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import DirectedPolymer.RenewalMoments.Providers.Support.Renewal
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u uα uγ
namespace DirectedPolymer.Internal.LocalRenewal.Proofs
public section


open Finset DirectedPolymer.Internal.RenewalMoments

lemma last_gap_mass (u : ℕ → ℝ) (v : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    v * (∑ j ∈ range n, mass u v j * u (n-j)) = mass u v n := by
  rw [recurrence u v hn, shiftSum, ← sum_range_reflect (fun j => v * u (j+1) * mass u v (n-(j+1))) n,
    mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show n-1-i+1 = n-i by omega, show n-(n-i) = i by omega]
  ring

end
end DirectedPolymer.Internal.LocalRenewal.Proofs
