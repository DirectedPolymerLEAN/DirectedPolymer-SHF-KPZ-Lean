module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


noncomputable def polymerPrefixProbability {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n N : ℕ) (hmn : m ≤ n) (hnN : n ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N (hmn.trans hnN) x ≠ ∞)
    (a : PathIncrements d (n - m)) : ℝ≥0∞ :=
  (PMF.map (fun b : PathIncrements d (N - m) =>
    fun i : Fin (n - m) => b (Fin.castLE (Nat.sub_le_sub_right hnN m) i))
    (polymerMeasure p w m N (hmn.trans hnN) x hFinite)) a

end
end DirectedPolymer
