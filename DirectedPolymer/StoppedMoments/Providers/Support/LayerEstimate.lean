module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.TestFunction
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultA2
public import DirectedPolymer.Frozen.CollisionSecondMoments.NormalizedDisorderWeightVariance
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

lemma choose_layer_cutoff (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun y : ℝ => Real.exp (β*y)) ν)
    (h₂ : Integrable (fun y : ℝ => Real.exp (2*β*y)) ν) :
    let g := fun y => (normalizedDisorderWeight ν β e y).val
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (Y : ι → Ω → ℝ),
      iIndepFun Y P → (∀ i, IdentDistrib (Y i) g P ν) → (∀ i ζ, 0 < Y i ζ) →
      (∀ i, Measurable (Y i)) →
      ∀ (a : ι → ℝ) (s A : ℝ), (∀ i, 0 ≤ a i) → HasSum a s → s ≤ A →
      (∫⁻ ζ, ENNReal.ofReal (crossingTest (K*A) (∑' i, a i * Y i ζ)) ∂P) ≤
        ENNReal.ofReal (crossingTest (K*A) s) := by
  intro g
  have hg : Measurable g := by unfold g normalizedDisorderWeight; fun_prop
  let μ := ν.map g
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hdist : IdentDistrib g id ν μ :=
    ⟨hg.aemeasurable,measurable_id.aemeasurable,(Measure.map_id (μ := μ)).symm⟩
  have hn : ∀ᵐ y ∂μ, 0 ≤ y := hdist.ae_snd measurableSet_Ici
    (ae_of_all ν fun y => (normalizedDisorderWeight ν β e y).property.le)
  have hm : (∫ y, y ∂μ) = 1 := hdist.integral_eq.symm.trans
    (normalizedDisorderWeight_mean_one ν β e).2.2
  have hi : MemLp (id : ℝ → ℝ) 2 μ := by
    apply hdist.memLp_iff.mp
    apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    have hsq := normalizedDisorderWeight_second_moment_and_variance ν β e
    have htop := hsq.2.1.mpr h₂
    refine ⟨(hg.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all ν fun y => sq_nonneg (g y))]
    have heq (y) : ENNReal.ofReal (g y ^ 2) =
        ENNReal.ofReal (normalizedDisorderWeight ν β e y).val ^ (2:ℕ) :=
      ENNReal.ofReal_pow (normalizedDisorderWeight ν β e y).property.le 2
    simp_rw [heq]
    rw [hsq.1]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,htop.lt_top⟩
  obtain ⟨K,hK,hcut⟩ := A2.{u,0} μ hn hm hi (1/2) (by norm_num) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro ι hι Ω m P hP Y hind hl hp hmeas a s A ha hs hsA
  have hpair : Pairwise (fun i j => IndepFun (Y i) (Y j) P) :=
    fun _ _ hij => hind.indepFun hij
  have hl' (i) := (hl i).trans hdist
  have htail := hcut P Y hpair hl' a ha hs.summable
  obtain ⟨_,hS,hmS,_⟩ := A1 μ hn hm hi P Y hpair hl' a ha hs.summable
  simp only [hs.tsum_eq] at htail hmS
  let S := fun ζ => ∑' i, a i * Y i ζ
  have hSm : Measurable S := Measurable.tsum fun i => measurable_const.mul (hmeas i)
  have hsp : 0 ≤ s := hs.nonneg ha
  have hA := hsp.trans hsA
  have hk := zero_le_one.trans hK
  have hb : s ≤ K*A := hsA.trans (le_mul_of_one_le_left hA hK)
  refine test_bound P (S := S) (mul_nonneg hk hA) hb
    (fun ζ => tsum_nonneg fun i => mul_nonneg (ha i) (hp i ζ).le) hSm hS hmS ?_
  refine le_trans ?_ htail
  exact setIntegral_mono_set hS.integrable_sq.integrableOn (ae_of_all _ fun ζ => sq_nonneg (S ζ))
    (Eventually.of_forall fun ζ h => lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsA hk) h)

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
