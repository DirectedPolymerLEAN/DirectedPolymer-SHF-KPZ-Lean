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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.FixedPath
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
@[expose] noncomputable def canon (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (F : (ℕ → LatticeSite d) → ℝ) (n : ℕ) (a : ℕ+ × LatticeSite d → ℝ) :=
  ∫ b, F b * pathFactor x b 0 n a ∂referenceWalkIncrementLaw p

lemma canon_meas (p : PMF (LatticeSite d)) (x : LatticeSite d)
    {F : (ℕ → LatticeSite d) → ℝ} (hf : Measurable F) (n : ℕ) :
    Measurable (canon p x F n) := by
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by unfold referenceWalkIncrementLaw; infer_instance
  exact ((hf.comp measurable_snd).mul (pathFactor_meas x 0 n)).stronglyMeasurable.integral_prod_right'.measurable

lemma canon_integrable (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (μ : (ℕ+ × LatticeSite d) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, (∫ a, max (a i) 0 ∂Measure.infinitePi μ) = 1)
    {F : (ℕ → LatticeSite d) → ℝ} (hf : Measurable F) (hi : Integrable F (referenceWalkIncrementLaw p))
    (n : ℕ) :
    Integrable (fun z => F z.2 * pathFactor x z.2 0 n z.1)
      ((Measure.infinitePi μ).prod (referenceWalkIncrementLaw p)) := by
  let Q := Measure.infinitePi μ
  let R := referenceWalkIncrementLaw p
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by unfold referenceWalkIncrementLaw; infer_instance
  apply (integrable_prod_iff' ((hf.comp measurable_snd).mul (pathFactor_meas x 0 n)).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun b => (pathFactor_mean μ h x b 0 n).1.const_mul (F b), hi.norm.congr ?_⟩
  refine ae_of_all _ fun b => ?_
  change ‖F b‖ = ∫ a, ‖F b * pathFactor x b 0 n a‖ ∂Q
  simp_rw [norm_mul, Real.norm_of_nonneg (pathFactor_nonneg x b 0 n _)]
  rw [integral_const_mul, (pathFactor_mean μ h x b 0 n).2, mul_one]

lemma canon_expectation (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (μ : (ℕ+ × LatticeSite d) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, (∫ a, max (a i) 0 ∂Measure.infinitePi μ) = 1)
    {F : (ℕ → LatticeSite d) → ℝ} (hf : Measurable F) (hi : Integrable F (referenceWalkIncrementLaw p))
    (n : ℕ) :
    (∫ a, canon p x F n a ∂Measure.infinitePi μ) = ∫ b, F b ∂referenceWalkIncrementLaw p := by
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by unfold referenceWalkIncrementLaw; infer_instance
  unfold canon
  rw [integral_integral_swap (canon_integrable p x μ h hf hi n)]
  apply integral_congr_ae
  exact ae_of_all _ fun b => by
    dsimp only
    rw [integral_const_mul, (pathFactor_mean μ h x b 0 n).2, mul_one]

lemma canon_increasing (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (μ : (ℕ+ × LatticeSite d) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, (∫ a, max (a i) 0 ∂Measure.infinitePi μ) = 1)
    {F : (ℕ → LatticeSite d) → ℝ} (hf : Measurable F) (hi : Integrable F (referenceWalkIncrementLaw p))
    (hn : ∀ b, 0 ≤ F b) {m N : ℕ} (hmN : m ≤ N)
    (E : (ℕ+ × LatticeSite d → ℝ) → ℝ) (hE : Measurable E)
    (hb : ∀ a, E a ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ a c, a ≤ c → (∀ i : ℕ+ × LatticeSite d, i.1.val ≤ m → a i = c i) → E a ≤ E c) :
    (∫ a, canon p x F m a * E a ∂Measure.infinitePi μ) ≤
      ∫ a, canon p x F N a * E a ∂Measure.infinitePi μ := by
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by unfold referenceWalkIncrementLaw; infer_instance
  have hint (n) : Integrable (fun z => F z.2 * pathFactor x z.2 0 n z.1 * E z.1)
      ((Measure.infinitePi μ).prod (referenceWalkIncrementLaw p)) :=
    integrable_event (canon_integrable p x μ h hf hi n) (hE.comp measurable_fst) (fun _ => hb _)
  unfold canon
  simp_rw [← integral_mul_const]
  conv_lhs => rw [integral_integral_swap (hint m)]
  conv_rhs => rw [integral_integral_swap (hint N)]
  apply integral_mono (hint m).integral_prod_right (hint N).integral_prod_right
  intro b
  simp only [mul_assoc, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (fixed_path μ h x b hmN E hE hb he) (hn b)

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
