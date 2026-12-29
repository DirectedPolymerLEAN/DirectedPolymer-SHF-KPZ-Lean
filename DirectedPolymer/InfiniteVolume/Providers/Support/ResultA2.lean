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
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA1
public import DirectedPolymer.ConditionalOvershoot.Providers.Support.GrowthStep
public import DirectedPolymer.RandomEnvironment.Proofs.PathNormalization
public import DirectedPolymer.FiniteVolume.Identities
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

theorem A2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ᵐ η ∂P,
    let ξ := fun j => ω j η
    let W := normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ
    let transition := infiniteVolumePolymerTransitionProbability p ν β hExp ξ
    ∀ (m : ℕ) (y : LatticeSite d),
      0 < W m y ∧ W m y < ∞ ∧
      (∀ (n : ℕ) (hmn : m ≤ n), (∑' z, transition m n hmn y z) = 1) ∧
      (∀ z, transition m m le_rfl y z = if z = y then 1 else 0) ∧
      (∀ z, transition m (m+1) (Nat.le_succ m) y z =
        p (z - y) *
        ENNReal.ofReal (normalizedGibbsFactor ν β hExp ξ (⟨m+1, Nat.succ_pos m⟩, z)).val *
        W (m+1) z / W m y)
) := by
  intro d p ν hν β hExp Ω mΩ P hP ω hi hl x hw
  obtain ⟨f, hm, hfi, hfl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have hwf : WeakDisorder p ν β hExp P f x := by
    filter_upwards [hw, he] with η h e
    have hf : (fun j => ω j η) = fun j => f j η := funext e
    rw [← hf]
    exact h
  refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun y => ?_
  have hs := environmentShift_preserves_iid_law ν P f hm hfi hfl m 0
  have hws := (disorderPhases_environmentShift p ν β hExp P f hm hfi hfl y m 0 x).1.mpr hwf
  have hp := (disorderPhases_iff_lowerLimit p ν β hExp P
    (fun j η => environmentShift m 0 (fun l => f l η) j)
    hs.1 hs.2.1 hs.2.2.1 y).1.mp hws
  have hc := (normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β hExp P
    (fun j η => environmentShift m 0 (fun l => f l η) j)
    hs.1 hs.2.1 hs.2.2.1 y).2.2.2
  filter_upwards [he, hp, hc, A1 p ν β hExp P f hfi hfl] with η e hy hlim hr
  have hf : (fun j => ω j η) = fun j => f j η := funext e
  rw [hf]
  have hd : normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp
      (fun j => f j η) m y / normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp
      (fun j => f j η) m y = 1 := ENNReal.div_self hy.ne' hlim.1
  refine ⟨hy, lt_top_iff_ne_top.mpr hlim.1, ?_, ?_, ?_⟩
  · intro n hmn
    simp only [infiniteVolumePolymerTransitionProbability, div_eq_mul_inv,
      ENNReal.tsum_mul_right, ← hr m n hmn y]
    exact hd
  · intro z
    rw [infiniteVolumePolymerTransitionProbability, normalized_pointToPoint_eq,
      pointToPointPartitionFunction_zero_duration]
    by_cases h : z = y
    · subst z
      simp [hd]
    · simp [h, Ne.symm h]
  · intro z
    rw [infiniteVolumePolymerTransitionProbability, normalized_pointToPoint_eq,
      ConditionalOvershoot.Proofs.growth_one_step]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
