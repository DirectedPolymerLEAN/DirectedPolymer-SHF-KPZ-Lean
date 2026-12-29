module
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.ResultA1
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.ResultA3
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.TimeLimits
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.OverlapPair
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
public section

open MixedSecondMomentsAndOverlap.Proofs
theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r),
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let R := fun (N : ℕ+) η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  let expectedCount := fun (N : ℕ+) η => (N : ℝ) * R N η
  let limit := fun η => Filter.liminf (fun N : ℕ+ => expectedCount N η) atTop
  (∀ N : ℕ+, MemLp (expectedCount N) (ENNReal.ofReal r) P) ∧
    MemLp limit (ENNReal.ofReal r) P ∧
    Tendsto (fun N : ℕ+ => eLpNorm (expectedCount N - limit) (ENNReal.ofReal r) P)
      atTop (𝓝 0)
) := by
  intro d p ν hν β e q hq hneg hG hsmall Ω m P hP ω hi hl x r hr w R X l
  obtain ⟨hm,hc⟩ := A1 p ν β e hG hsmall P ω hi hl x
  obtain ⟨b,K,hb,_,ht⟩ := A3.{u} p ν β e q hq hneg hG hsmall
  refine count_moments (X := X) hr hb (fun N =>
    aemeasurable_const.mul (fullIntegrable p ν β P ω hl x N).aemeasurable) ?_ hm
    (hc.mono fun _ hz => hz.2) (ht P ω hi hl x)
  intro N z
  refine mul_nonneg (by positivity) ?_
  unfold R
  split
  · unfold expectedIntervalOverlap
    exact div_nonneg (Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => sq_nonneg _) (by positivity)
  · exact le_rfl

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
