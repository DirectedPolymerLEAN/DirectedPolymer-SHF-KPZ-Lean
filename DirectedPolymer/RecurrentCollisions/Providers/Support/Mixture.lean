module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.Spine.Proofs.SpineBase
public import DirectedPolymer.Frozen.SizeBiasedPathDisorder.DisorderMarginal
public import DirectedPolymer.Frozen.SizeBiasedDisorder.Expectation
public import DirectedPolymer.Frozen.SizeBiasedDisorder.Law
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (m N : ℕ) (h : m ≤ N) (x : LatticeSite d)

include hi hl in
lemma weighted_average (g : Ω → ℝ) (hg : Integrable g P)
    (C : ℝ) (hc : ∀ η, ‖g η‖ ≤ C) :
    let W := fun η => (normalizedPointToPlanePartitionFunction p ν β e
      (fun j => ω j η) m N h x).toReal
    Integrable (fun η => g η * W η) P ∧
    HasSum (fun z : PathIncrements d (N-m) => (referencePathProbability p z).toReal *
        ∫ η, g η ∂pathTiltedDisorderMeasure ν β e P ω m N h x z)
      (∫ η, g η * W η ∂P) := by
  intro W
  let Q := sizeBiasedDisorderMeasure p ν β e P ω m N h x
  let R := fun z => referencePathProbability p z • pathTiltedDisorderMeasure ν β e P ω m N h x z
  have hq : Q = Measure.sum R := by
    ext E hE
    unfold Q
    rw [← sizeBiasedPathDisorderMeasure_map_snd p ν β e P ω m N h x
      (fun j _ _ => (hl j).aemeasurable_fst), Measure.map_apply measurable_snd hE,
      Spine.Proofs.sizeBiasedPathDisorderMeasure_apply_sum, Measure.sum_apply R hE]
    apply tsum_congr
    intro z
    unfold R
    rw [Measure.smul_apply]
    rfl
  have : IsProbabilityMeasure Q := (sizeBiasedDisorderMeasure_spec p ν β e P ω hi hl m N h x).1
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hgq := Integrable.of_bound (hg.aemeasurable.mono_ac hac).aestronglyMeasurable C (ae_of_all Q hc)
  obtain ⟨hint,he⟩ := integral_sizeBiasedDisorderMeasure p ν β e P ω hi hl m N h x g hgq
  have ht : (fun η => g η * W η) = fun η => W η * g η := funext fun _ => mul_comm _ _
  rw [ht]
  refine ⟨hint,?_⟩
  change (∫ η, g η ∂Q) = ∫ η, W η * g η ∂P at he
  rw [← he,hq]
  rw [hq] at hgq
  refine (hasSum_integral_measure hgq).congr_fun fun z => ?_
  simp only [R,integral_smul_measure,smul_eq_mul]

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
