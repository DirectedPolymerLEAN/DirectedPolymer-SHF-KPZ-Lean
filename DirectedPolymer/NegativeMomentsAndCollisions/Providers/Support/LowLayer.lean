module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.ResultA1
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.NegativeMoments.A3
public import DirectedPolymer.Frozen.NegativeMoments.B1
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.StoppedMoments.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

lemma low_layer (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν) (q : ℝ) (hq : 0 < q)
    (hn : Integrable (fun y => (normalizedDisorderWeight ν β e y).val ^ (-q)) ν) :
    let Y := fun y => (normalizedDisorderWeight ν β e y).val
    let f := (Set.Iic (1/4 : ℝ)).indicator (fun y => y ^ (-q))
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (U : ι → Ω → ℝ),
      iIndepFun U P → (∀ i, IdentDistrib (U i) Y P ν) →
      ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → HasSum a 1 →
      let S := fun z => ∑' i, a i * U i z
      (∫⁻ z, ENNReal.ofReal (f (S z)) + ENNReal.ofReal K *
        ENNReal.ofReal (Real.sqrt (S z)) ∂P) ≤ ENNReal.ofReal K := by
  intro Y f
  have hY : Measurable Y := by unfold Y normalizedDisorderWeight; fun_prop
  let μ := ν.map Y
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hd : IdentDistrib Y id ν μ := ⟨hY.aemeasurable,aemeasurable_id,by rw [Measure.map_id]⟩
  obtain ⟨_,hI,hE⟩ := normalizedDisorderWeight_mean_one ν β e
  have hp : ∀ᵐ y ∂μ, 0 < y := hd.ae_snd (p := fun y => 0 < y) measurableSet_Ioi
    (ae_of_all ν fun y => (normalizedDisorderWeight ν β e y).property)
  have hI' : Integrable id μ := hd.integrable_snd hI
  have hn' : Integrable (fun y => y ^ (-q)) μ :=
    (hd.comp (measurable_id.pow_const (-q))).integrable_snd hn
  obtain ⟨C,hC,hstep⟩ := A1.{u,0} μ hp hI' (hd.integral_eq.symm.trans hE) q hq hn'
  refine ⟨2*C,by positivity,?_⟩
  intro ι hι Ω m P hP U hi hl a ha hs S
  obtain ⟨hz,hzI,_,hb⟩ := hstep P U hi (fun i => (hl i).trans hd) a ha hs
  have hpos (i) : ∀ᵐ z ∂P, 0 < U i z :=
    ((hl i).trans hd).symm.ae_snd (p := fun y => 0 < y) measurableSet_Ioi hp
  obtain ⟨_,hint,hmean⟩ := average_sum (P := P) ha hs U (ae_all_iff.mpr hpos)
    (fun i => (hl i).integrable_iff.mpr hI) 1 (fun i => (hl i).integral_eq.trans hE)
  have hroot := EndpointOverlapAndWeakDisorder.integrable_root hint
  have hsqrt := (sqrt_square_int hint (hz.mono fun _ h => h.2)).2
  rw [hmean] at hsqrt
  have hS : AEMeasurable S P := hint.aemeasurable
  have hfi : AEMeasurable (fun z => f (S z)) P :=
    ((measurable_id.pow_const (-q)).indicator measurableSet_Iic).comp_aemeasurable hS
  have hm : NullMeasurableSet {z | S z ≤ 1 / 4} P :=
    hS.nullMeasurable measurableSet_Iic
  have heq : (∫⁻ z, ENNReal.ofReal (f (S z)) ∂P) =
      ENNReal.ofReal (∫ z in {t | S t ≤ 1/4}, S z ^ (-q) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hzI.integrableOn (ae_restrict_of_ae
      (hz.mono fun z h => Real.rpow_nonneg h.2.le _)), ← lintegral_indicator₀ hm]
    apply lintegral_congr
    intro z
    by_cases hu : S z ≤ 1/4 <;> simp only [f,Set.indicator,Set.mem_Iic,Set.mem_ofPred_eq,hu,ite_true,ite_false,ENNReal.ofReal_zero]
    rfl
  rw [lintegral_add_left' hfi.ennreal_ofReal,heq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hroot (ae_of_all P fun z => Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C),
    ← ENNReal.ofReal_add (integral_nonneg_of_ae (ae_restrict_of_ae
      (hz.mono fun z h => Real.rpow_nonneg h.2.le _)))
      (mul_nonneg (by positivity) (integral_nonneg fun _ => Real.sqrt_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  change (∫ z in {t | S t ≤ 1/4}, S z ^ (-q) ∂P) ≤ C * ∫ z, (Real.sqrt (S z) - 1)^2 ∂P at hb
  rw [hsqrt] at hb
  linarith

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
