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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.CanonicalWeight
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
lemma crossing_event (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (μ : (ℕ+ × LatticeSite d) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, (∫ a, max (a i) 0 ∂Measure.infinitePi μ) = 1)
    {F : (ℕ → LatticeSite d) → ℝ} (hf : Measurable F) (hi : Integrable F (referenceWalkIncrementLaw p))
    (hn : ∀ b, 0 ≤ F b) (m N : ℕ) :
    ∃ E : (ℕ+ × LatticeSite d → ℝ) → ℝ, Measurable E ∧ (∀ a, E a ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ a c, a ≤ c → (∀ i : ℕ+ × LatticeSite d, i.1.val ≤ m → a i = c i) → E a ≤ E c) ∧
    (∀ᵐ a ∂Measure.infinitePi μ, E a = if canon p x F m a ≤ canon p x F N a then 1 else 0) := by
  let R := referenceWalkIncrementLaw p
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  let W := fun n a => ∫⁻ b, ENNReal.ofReal (F b * pathFactor x b 0 n a) ∂R
  have hm (n) : Measurable (W n) :=
    ((hf.comp measurable_snd).mul (pathFactor_meas x 0 n)).ennreal_ofReal.lintegral_prod_right'
  have he (n) : ∀ᵐ a ∂Measure.infinitePi μ, W n a = ENNReal.ofReal (canon p x F n a) ∧
      0 ≤ canon p x F n a := by
    filter_upwards [(canon_integrable p x μ h hf hi n).prod_right_ae] with a ha
    have h0 (b) := mul_nonneg (hn b) (pathFactor_nonneg x b 0 n a)
    exact ⟨(ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ h0)).symm, integral_nonneg h0⟩
  refine ⟨fun a => if W m a ≤ W N a then 1 else 0,
    Measurable.ite (measurableSet_le (hm _) (hm _)) measurable_const measurable_const,
    fun a => by dsimp only; split <;> simp, ?_, ?_⟩
  · intro a c hac hp
    have hfix : W m a = W m c := by
      apply lintegral_congr
      intro b
      have e : pathFactor x b 0 m a = pathFactor x b 0 m c := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hp _ (by simp [walkSite])]
      rw [e]
    have hle : W N a ≤ W N c := lintegral_mono (fun b =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pathFactor_mono x b 0 N hac) (hn b)))
    dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | order
  · filter_upwards [he m,he N] with a ha hb
    simp only [ha.1,hb.1,ENNReal.ofReal_le_ofReal_iff hb.2]

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
