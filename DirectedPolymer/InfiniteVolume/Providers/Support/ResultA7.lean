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
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA4
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA5
public import DirectedPolymer.InfiniteVolume.Providers.Support.Limits
public import DirectedPolymer.InfiniteVolume.Providers.Support.CountableVariation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

theorem A7 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let ξ := fun η j => ω j η
  let variation := fun (n k : ℕ) (η : Ω) =>
    if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 (n+k)
        (Nat.zero_le _) x ≠ ∞ then
      ∑' a : PathIncrements d (n - 0),
        ENNReal.ofReal |(polymerPrefixProbability p (gibbsFactor β (ξ η)) 0 n (n+k)
          (Nat.zero_le _) (Nat.le_add_right _ _) x hf a).toReal -
          (infiniteVolumePolymerPrefixProbability p ν β hExp (ξ η) 0 n
            (Nat.zero_le _) x a).toReal|
    else 0
  ∀ᵐ η ∂P, ∀ n, Tendsto (fun k => variation n k η) atTop (𝓝 0)
) := by
  intro d p ν hν β hExp Ω mΩ P hP ω hi hl x hw
  dsimp only
  filter_upwards [A2 p ν β hExp P ω hi hl x hw, A4 p ν β hExp P ω hi hl x hw,
    shifted_limits p ν β hExp P ω hi hl] with η ht hs hc
  intro n
  let ξ := fun j => ω j η
  have hf (k : ℕ) : pointToPlanePartitionFunction p (gibbsFactor β ξ)
      0 k (Nat.zero_le _) x ≠ ∞ := by
    simpa only [Nat.zero_add] using (hc 0 x).1 k
  let μ (k : ℕ) : PMF (PathIncrements d (n-0)) :=
    (polymerMeasure p (gibbsFactor β ξ) 0 (n+k) (Nat.zero_le _) x (hf (n+k))).map
      (fun b => fun i => b (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n k) 0) i))
  let ρ : PMF (PathIncrements d (n-0)) :=
    ⟨infiniteVolumePolymerPrefixProbability p ν β hExp ξ 0 n (Nat.zero_le _) x,
      (hs 0 n (Nat.zero_le _) x).1 ▸ ENNReal.summable.hasSum⟩
  have hd : Tendsto (fun k => normalizedPointToPlanePartitionFunction p ν β hExp ξ
      0 (n+k) (Nat.zero_le _) x) atTop (𝓝
        (normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ 0 x)) := by
    simpa only [Nat.zero_add, Function.comp_def, ξ] using
      (hc 0 x).2.comp (show Tendsto (fun k : ℕ => n+k) atTop atTop by
        simpa only [Nat.add_comm] using tendsto_add_atTop_nat n)
  have ha (a : PathIncrements d (n-0)) : Tendsto (fun k => μ k a) atTop (𝓝 (ρ a)) := by
    change Tendsto (fun k => polymerPrefixProbability p (gibbsFactor β ξ) 0 n (n+k)
      (Nat.zero_le _) (Nat.le_add_right n k) x (hf (n+k)) a) atTop
        (𝓝 (infiniteVolumePolymerPrefixProbability p ν β hExp ξ 0 n (Nat.zero_le _) x a))
    simp only [A5 p ν β hExp, infiniteVolumePolymerPrefixProbability]
    let z := pathPosition 0 n x a ⟨n, Nat.zero_le n, le_rfl⟩
    exact ENNReal.Tendsto.div (ENNReal.Tendsto.const_mul (hc n z).2 (Or.inl (ht n z).1.ne'))
      (Or.inr (ht 0 x).1.ne') hd (Or.inl (ht 0 x).2.1.ne)
  apply (variation_tendsto μ ρ ha).congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only
  split
  · rfl
  · rename_i hn
    exact (hn (hf (n+k))).elim

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
