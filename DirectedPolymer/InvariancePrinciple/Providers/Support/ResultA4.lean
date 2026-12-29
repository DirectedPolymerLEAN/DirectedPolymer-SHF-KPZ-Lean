module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation
public import DirectedPolymer.InvariancePrinciple.PolymerExpectation
public import DirectedPolymer.InvariancePrinciple.RescaledWalkPath
public import DirectedPolymer.InvariancePrinciple.Providers.Support.WeightedEvent
public import DirectedPolymer.InfiniteVolume.Providers.Support.Limits
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

open DirectedPolymer.Internal.InfiniteVolume.Proofs
theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  ∀ᵐ η ∂P,
    let ξ := fun j => ω j η
    let w := fun j => (normalizedGibbsFactor ν β hExp ξ j).val
    ∀ (N : ℕ),
      0 < weightedPathExpectation p w x N (fun _ => 1) ∧
      ENNReal.ofReal (weightedPathExpectation p w x N (fun _ => 1)) =
        normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 N (Nat.zero_le _) x ∧
      ∀ (n : ℕ) (hnN : n ≤ N) (a : PathIncrements d (n - 0)),
        ∃ hf : pointToPlanePartitionFunction p (gibbsFactor β ξ)
          0 N ((Nat.zero_le n).trans hnN) x ≠ ∞,
        ENNReal.ofReal (polymerExpectation p w x N
          ({b | ∀ i : Fin (n - 0), b i.val = a i}.indicator (fun _ => 1))) =
          polymerPrefixProbability p (gibbsFactor β ξ) 0 n N (Nat.zero_le _) hnN x hf a
) := by
  intro d p ν _ β hExp Ω _ P _ ω hi hl x
  filter_upwards [shifted_limits p ν β hExp P ω hi hl] with η h
  let ξ := fun j => ω j η
  let u := normalizedGibbsFactor ν β hExp ξ
  let w := fun j => (u j).val
  dsimp only
  intro N
  have hf : pointToPlanePartitionFunction p (gibbsFactor β ξ) 0 N (Nat.zero_le _) x ≠ ∞ := by
    simpa only [Nat.zero_add] using (h 0 x).1 N
  have hw := PredictiveOverlapAndSecondMoments.WposFinite p ν β hExp ξ 0 N (Nat.zero_le _) x
  have hfin : pointToPlanePartitionFunction p u 0 N (Nat.zero_le _) x ≠ ∞ := by
    rw [← normalized_pointToPlane_eq]
    exact hw.2.mpr hf
  have hW : ENNReal.ofReal (weightedPathExpectation p w x N (fun _ => 1)) =
      normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 N (Nat.zero_le _) x := by
    rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum]
    simpa only [ite_true] using! weightedEvent p u x N hfin (fun _ => 1) (fun _ => True) (by simp)
  have hpos := ENNReal.ofReal_pos.mp (hW.symm ▸ hw.1 :
    0 < ENNReal.ofReal (weightedPathExpectation p w x N (fun _ => 1)))
  refine ⟨hpos, hW, ?_⟩
  intro n hn a
  refine ⟨hf, ?_⟩
  let E := fun b : PathIncrements d N =>
    (fun i : Fin (n-0) => b (Fin.castLE (Nat.sub_le_sub_right hn 0) i)) = a
  let F := ({b : ℕ → LatticeSite d | ∀ i : Fin (n - 0), b i.val = a i}.indicator
    (fun _ => (1 : ℝ)))
  have he (b) : F b = if E (fun i => b i.val) then 1 else 0 := by
    simp [F, Set.indicator, E, funext_iff]
  change ENNReal.ofReal (polymerExpectation p w x N F) =
    polymerPrefixProbability p (gibbsFactor β ξ) 0 n N (Nat.zero_le _) hn x hf a
  rw [polymerExpectation, ENNReal.ofReal_div_of_pos hpos, hW, weightedEvent p u x N hfin F E he,
    polymerPrefixProbability, PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro b
  rw [normalizedMass p ν β hExp ξ 0 N _ x hf b, div_eq_mul_inv]
  by_cases hb : (fun i : Fin (n-0) => b (Fin.castLE (Nat.sub_le_sub_right hn 0) i)) = a
  · simp only [E, hb, ite_true, u]
  · simp only [E, hb, Ne.symm hb, ite_false, zero_mul]

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
