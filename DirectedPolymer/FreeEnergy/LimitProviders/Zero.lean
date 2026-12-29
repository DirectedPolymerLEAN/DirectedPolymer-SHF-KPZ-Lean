module

public import DirectedPolymer.FreeEnergy.LimitProofs.Zero


public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer.Internal.FreeEnergyLimits
public section
theorem normalizedFreeEnergy_zero : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν),
  normalizedFreeEnergy p ν 0
    (by simpa only [zero_mul, Real.exp_zero] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) ν)) hAbs = 0
) := by
  exact normalizedFreeEnergy_zero_proof

end
end DirectedPolymer.Internal.FreeEnergyLimits
