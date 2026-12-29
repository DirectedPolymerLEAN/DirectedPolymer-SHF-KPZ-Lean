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
public import DirectedPolymer.InfiniteVolume.Providers.Support.Restriction
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ᵐ η ∂P,
    let μ := infiniteVolumePolymerPrefixProbability p ν β hExp (fun j => ω j η)
    ∀ (m n : ℕ) (hmn : m ≤ n) (y : LatticeSite d),
      (∑' a, μ m n hmn y a) = 1 ∧
      ∀ (N : ℕ) (hnN : n ≤ N) (a : PathIncrements d (n - m)),
        μ m n hmn y a = ∑' b : PathIncrements d (N - m),
          if (fun i : Fin (n - m) => b (Fin.castLE (Nat.sub_le_sub_right hnN m) i)) = a
          then μ m N (hmn.trans hnN) y b else 0
) := by
  intro d p ν hν β hExp Ω mΩ P hP ω hi hl x hw
  filter_upwards [A2 p ν β hExp P ω hi hl x hw, A1 p ν β hExp P ω hi hl] with η ht hr
  dsimp only
  intro m n hmn y
  let W := normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp (fun j => ω j η)
  let w := normalizedGibbsFactor ν β hExp (fun j => ω j η)
  have restart (i j : ℕ) (h : i ≤ j) (v : LatticeSite d) :
      (∑' z, pointToPointPartitionFunction p w i j h v z * W j z) = W i v := by
    simpa only [normalized_pointToPoint_eq] using (hr i j h v).symm
  constructor
  · simp only [infiniteVolumePolymerPrefixProbability, div_eq_mul_inv, ENNReal.tsum_mul_right]
    rw [terminalSum p w m n hmn y (W n), restart]
    exact ENNReal.mul_inv_cancel (ht m y).1.ne' (ht m y).2.1.ne
  · intro N hnN a
    simp only [infiniteVolumePolymerPrefixProbability, div_eq_mul_inv]
    have split := restrictionSum p w m n N hmn hnN y (W N) a
    rw [restart] at split
    rw [← split, ← ENNReal.tsum_mul_right]
    simp only [ite_mul, zero_mul, w, W]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
