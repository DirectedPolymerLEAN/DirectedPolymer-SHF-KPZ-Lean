module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA2
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

private lemma cancelMiddle (a b c v r : ℝ≥0∞) (hv : 0 < v) (hv' : v < ∞) :
    a * b * c / r = a * v / r * (b * c / v) := by
  simp only [div_eq_mul_inv]
  calc
    _ = a * b * c * r⁻¹ * (v * v⁻¹) := by
      rw [ENNReal.mul_inv_cancel hv.ne' hv'.ne, mul_one]
    _ = _ := by ac_rfl

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ᵐ η ∂P,
    let transition := infiniteVolumePolymerTransitionProbability p ν β hExp (fun j => ω j η)
    ∀ (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) (y z : LatticeSite d),
      transition m n (hmk.trans hkn) y z = ∑' v, transition m k hmk y v * transition k n hkn v z
) := by
  intro d p ν hν β hExp Ω mΩ P hP ω hi hl x hw
  filter_upwards [A2 p ν β hExp P ω hi hl x hw] with η h
  dsimp only
  intro m k n hmk hkn y z
  simp only [infiniteVolumePolymerTransitionProbability, normalized_pointToPoint_eq]
  rw [pointToPointPartitionFunction_concatenation p _ m k n hmk hkn,
      ← ENNReal.tsum_mul_right, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun v => cancelMiddle _ _ _ _ _ (h k v).1 (h k v).2.1

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
