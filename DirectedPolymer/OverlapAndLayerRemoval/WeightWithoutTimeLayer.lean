module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

noncomputable def weightWithoutTimeLayer {d : ℕ+}
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (k : ℕ+) :
    ℕ+ × LatticeSite d → {r : ℝ // 0 < r} :=
  fun j => if j.1 = k then ⟨1, zero_lt_one⟩ else w j

end
end DirectedPolymer
