module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

public import DirectedPolymer.InvariancePrinciple.Providers.Support.BoundedQuotient
public import Mathlib.Tactic
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultA1
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.WeakFromLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open DirectedPolymer.Internal.InvariancePrinciple.Proofs
open DirectedPolymer.Internal.InfiniteVolume.Proofs
noncomputable section
open DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
variable {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun y : ℝ => Real.exp (β*y)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (hw : WeakDisorder p ν β e P ω x)


include hi hl hw in
lemma allTimes (G : (ℕ → LatticeSite d) → ℝ) (hg : Measurable G)
    (hb : ∀ b, G b ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) (u : ℝ) (hu : 0 < u) :
    let w := fun η j => (normalizedGibbsFactor ν β e (fun i => ω i η) j).val
    let R := referenceWalkIncrementLaw p
    let W := fun η n => weightedPathExpectation p (w η) x n (fun _ => 1)
    let L := fun η => (normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => ω i η) x).toReal
    ENNReal.ofReal u * P {η | ∃ n, u ≤ |weightedPathExpectation p (w η) x n G -
         (∫ b, G b ∂R) * W η n|} ≤
      (∫⁻ η, ENNReal.ofReal |(normalizedPointToPlanePartitionFunction p ν β e
        (fun i => ω i η) 0 m (Nat.zero_le _) x).toReal - L η| ∂P) +
      ∫⁻ z, ENNReal.ofReal |G z.1 - G (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R) := by
  intro w R W
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  let Z := fun n η => (normalizedPointToPlanePartitionFunction p ν β e
    (fun i => ω i η) 0 n (Nat.zero_le _) x).toReal
  let L := fun η => (normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => ω i η) x).toReal
  obtain ⟨hlm,_,ht⟩ := meanLimit p ν β e P ω hi hl x hw
  have mz (n) : AEMeasurable (Z n) P :=
    (weightFacts p ν β e P ω hi hl 0 n (Nat.zero_le _) x).1.ennreal_toReal
  have ml : AEMeasurable L P := hlm.ennreal_toReal
  let D := fun n η => ENNReal.ofReal |Z n η - L η|
  have md (n) : AEMeasurable (D n) P := by
    simp only [D,← Real.norm_eq_abs]
    exact ((mz n).sub ml).norm.ennreal_ofReal

  let J := fun z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d) =>
    |G z.1 - G (fun i => if i < m then z.2 i else z.1 i)|
  have hj : Measurable J := by
    have ht : Measurable (fun z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d) =>
        fun i => if i < m then z.2 i else z.1 i) := Measurable.of_eval fun i => by
      by_cases h : i < m <;> simp only [h, ↓reduceIte] <;> fun_prop
    simpa only [J,Real.norm_eq_abs,Pi.sub_apply,Function.comp_apply] using ((hg.comp measurable_fst).sub (hg.comp ht)).norm
  let S := fun N => {η | ∃ n : ℕ, n ≤ N ∧ u ≤ |weightedPathExpectation p (w η) x n G -
         (∫ b, G b ∂R) * W η n|}
  have hm : Monotone S := by
    rintro i j hij η ⟨n,hn,he⟩
    exact ⟨n,hn.trans hij,he⟩
  have hU : (⋃ N, S N) = {η | ∃ n, u ≤ |weightedPathExpectation p (w η) x n G -
         (∫ b, G b ∂R) * W η n|} := by
    ext η
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_,n,_,h⟩ => ⟨n,h⟩,fun ⟨n,h⟩ => ⟨n,n,le_rfl,h⟩⟩
  let B := ∫⁻ z, ENNReal.ofReal (J z) ∂(R.prod R)
  have ht' : Tendsto (fun N => ((∫⁻ η, D N η ∂P) + ∫⁻ η, D m η ∂P) + B) atTop
      (𝓝 ((∫⁻ η, D m η ∂P) + B)) := by
    simpa only [zero_add] using (ht.add_const (∫⁻ η, D m η ∂P)).add_const B
  rw [← hU]
  apply le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul (tendsto_measure_iUnion_atTop (μ := P) hm)
      (Or.inr ENNReal.ofReal_ne_top)) ht'
  obtain ⟨ha,hi',hp,hmean⟩ := site_weights ν β e P ω hi hl
  filter_upwards [eventually_ge_atTop m] with N hN
  refine (A1 p P _ ha hi' hp hmean x m N hN G hg hb u hu).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · change ENNReal.ofReal (∫ η, |W η N - W η m| ∂P) ≤ _
    have hz : (∫ η, |W η N - W η m| ∂P) = (∫ η, |Z N η - Z m η| ∂P) := by
      apply integral_congr_ae
      filter_upwards [A4 p ν β e P ω hi hl x] with η h
      have h1 (n) : Z n η = W η n := by
        unfold Z
        rw [← (h n).2.1, ENNReal.toReal_ofReal (h n).1.le]
      simp only [h1]
    rw [hz, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun η => abs_nonneg _)
      (show AEStronglyMeasurable (fun η => |Z N η - Z m η|) P from by
        simp_rw [← Real.norm_eq_abs]; exact ((mz N).sub (mz m)).norm.aestronglyMeasurable)]

    apply ENNReal.ofReal_toReal_le.trans
    rw [← lintegral_add_left' (md N)]
    apply lintegral_mono
    intro η
    exact (ENNReal.ofReal_le_ofReal (abs_sub_le (Z N η) (L η) (Z m η))).trans
      (by rw [abs_sub_comm (L η), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)])
  · change ENNReal.ofReal (∫ z, J z ∂(R.prod R)) ≤ B
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => abs_nonneg _) hj.aestronglyMeasurable]
    exact ENNReal.ofReal_toReal_le

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
