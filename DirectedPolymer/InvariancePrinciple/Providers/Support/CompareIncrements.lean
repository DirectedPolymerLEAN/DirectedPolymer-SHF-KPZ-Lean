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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.CrossingEvent
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

lemma compare_increments {α : Type u} [MeasurableSpace α] {Q : Measure α}
    {F G E : α → ℝ} (hf : Integrable F Q) (hg : Integrable G Q)
    (hf0 : (∫ z, F z ∂Q) = 0) (hg0 : (∫ z, G z ∂Q) = 0)
    (he : Measurable E) (hb : ∀ a, E a ∈ Set.Icc (0 : ℝ) 1)
    (heq : ∀ᵐ a ∂Q, E a = if 0 ≤ F a then 1 else 0)
    (h : 0 ≤ ∫ a, (G a - F a) * E a ∂Q) :
    (∫ a, |F a| ∂Q) ≤ ∫ a, |G a| ∂Q := by
  have hi : Integrable (fun a => (G a - F a) * E a) Q := integrable_event (hg.sub hf) he hb
  have hm : (∫ a, |F a| + 2 * ((G a - F a) * E a) ∂Q) ≤ ∫ a, |G a| + (G a - F a) ∂Q := by
    refine integral_mono_ae (hf.abs.add (hi.const_mul 2)) (hg.abs.add (hg.sub hf)) ?_
    filter_upwards [heq] with a ha
    simp only [ha]
    split_ifs with h0
    · rw [abs_of_nonneg h0]; linarith [le_abs_self (G a)]
    · rw [abs_of_neg (lt_of_not_ge h0)]; linarith [neg_le_abs (G a)]
  erw [integral_add hf.abs (hi.const_mul 2),integral_const_mul,integral_add hg.abs (hg.sub hf),
    integral_sub hg hf,hg0,hf0, sub_self, add_zero] at hm
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) h)) hm

variable {d : ℕ+}
lemma canon_comparison (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (μ : (ℕ+ × LatticeSite d) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, (∫ a, max (a i) 0 ∂Measure.infinitePi μ) = 1)
    {m N : ℕ} (hm : m ≤ N) {F G : (ℕ → LatticeSite d) → ℝ}
    (hf : Measurable F) (hg : Measurable G) (hn : ∀ b, 0 ≤ F b) (hl : ∀ b, F b ≤ G b)
    (hig : Integrable G (referenceWalkIncrementLaw p)) :
    (∫ a, |canon p x F N a - canon p x F m a| ∂Measure.infinitePi μ) ≤
      ∫ a, |canon p x G N a - canon p x G m a| ∂Measure.infinitePi μ := by
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by unfold referenceWalkIncrementLaw; infer_instance
  have hif := hig.mono' hf.aestronglyMeasurable (ae_of_all _ fun b =>
    (Real.norm_of_nonneg (hn b)).le.trans (hl b))
  have fi := canon_integrable p x μ h hf hif
  have gi := canon_integrable p x μ h hg hig
  obtain ⟨E, he,hb,hr,heq⟩ := crossing_event p x μ h hf hif hn m N
  refine compare_increments ((fi N).integral_prod_left.sub (fi m).integral_prod_left)
    ((gi N).integral_prod_left.sub (gi m).integral_prod_left) ?_ ?_ he hb ?_ ?_
  · change (∫ a, canon p x F N a - canon p x F m a ∂Measure.infinitePi μ) = 0
    erw [integral_sub (fi N).integral_prod_left (fi m).integral_prod_left,
      canon_expectation p x μ h hf hif,canon_expectation p x μ h hf hif,sub_self]
  · change (∫ a, canon p x G N a - canon p x G m a ∂Measure.infinitePi μ) = 0
    erw [integral_sub (gi N).integral_prod_left (gi m).integral_prod_left,
      canon_expectation p x μ h hg hig,canon_expectation p x μ h hg hig,sub_self]
  · simpa only [sub_nonneg] using heq
  · have hu := canon_increasing p x μ h (hg.sub hf) (hig.sub hif)
      (fun b => sub_nonneg.mpr (hl b)) hm E he hb hr
    have hi (n) := integrable_event
      (canon_integrable p x μ h (hg.sub hf) (hig.sub hif) n).integral_prod_left he hb
    have eq (n) : ∀ᵐ a ∂Measure.infinitePi μ,
        canon p x (fun b => G b - F b) n a = canon p x G n a - canon p x F n a := by
      filter_upwards [(fi n).prod_right_ae, (gi n).prod_right_ae] with a ha hc
      unfold canon
      simp_rw [sub_mul]
      exact integral_sub hc ha
    apply sub_nonneg.mpr at hu
    erw [← integral_sub (hi N) (hi m)] at hu
    refine hu.trans_eq (integral_congr_ae ?_)
    filter_upwards [eq m, eq N] with a ha hc
    change canon p x (fun b => G b - F b) N a * E a - canon p x (fun b => G b - F b) m a * E a =
      (canon p x G N a - canon p x G m a - (canon p x F N a - canon p x F m a)) * E a
    rw [hc, ha]
    ring

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
