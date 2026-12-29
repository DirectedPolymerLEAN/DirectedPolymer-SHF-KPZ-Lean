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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.WalkRestriction
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

variable {d : ℕ+}
lemma weightedEvent (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (x : LatticeSite d) (N : ℕ)
    (hfin : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞)
    (F : (ℕ → LatticeSite d) → ℝ)
    (E : PathIncrements d N → Prop) [DecidablePred E]
    (he : ∀ b, F b = if E (fun i => b i.val) then 1 else 0) :
    ENNReal.ofReal (weightedPathExpectation p (fun j => (w j).val) x N F) =
      ∑' a : PathIncrements d N, if E a then
        unnormalizedPolymerWeight p w 0 N (Nat.zero_le _) x a else 0 := by
  let g : PathIncrements d N → ℝ := fun a =>
    if E a then (pathWeight w 0 N (Nat.zero_le _) x a).val else 0
  let r := fun (b : ℕ → LatticeSite d) (i : Fin N) => b i.val
  have hr : Measurable r := by unfold r; fun_prop
  have hg : Measurable g := measurable_of_countable _
  have hpos (a) : 0 ≤ g a := by
    dsimp [g]
    split
    · exact (pathWeight _ _ _ _ _ _).property.le
    · exact le_rfl
  have e : weightedPathExpectation p (fun j => (w j).val) x N F =
      ∫ b, g (r b) ∂referenceWalkIncrementLaw p := by
    unfold weightedPathExpectation
    apply integral_congr_ae
    refine ae_of_all _ fun b => ?_
    refine (congrArg₂ (· * ·) (he b) (productOfPathWeights w x N b)).trans ?_
    simp only [g, r]
    split <;> simp
  rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun b => hpos (r b))
    (hg.comp hr).aestronglyMeasurable]
  have hmap := lintegral_map (μ := referenceWalkIncrementLaw p) hg.ennreal_ofReal hr
  rw [← hmap, initialWalkLaw, lintegral_countable']
  have heq (a : PathIncrements d N) :
      ENNReal.ofReal (g a) * Measure.pi (fun _ : Fin N => p.toMeasure) {a} =
      (if E a then unnormalizedPolymerWeight p w 0 N (Nat.zero_le _) x a else 0) := by
    rw [Measure.pi_singleton]
    simp only [PMF.toMeasure_apply_singleton p _ (measurableSet_singleton _)]
    by_cases h : E a
    · simp only [g, h, unnormalizedPolymerWeight, referencePathProbability]
      exact mul_comm _ _
    · simp [g,h]
  simp_rw [heq]
  apply ENNReal.ofReal_toReal
  refine ne_of_lt (lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin))
  rw [pointToPlanePartitionFunction_eq_tsum]
  exact ENNReal.tsum_le_tsum (fun a => by split <;> simp)

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
