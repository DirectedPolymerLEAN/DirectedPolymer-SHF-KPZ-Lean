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

variable {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d)
  (μ : (ℕ+ × LatticeSite d) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  (h : ∀ i, (∫ a, max (a i) 0 ∂Measure.infinitePi μ) = 1)

lemma samePast {F : (ℕ → LatticeSite d) → ℝ} {n : ℕ}
    {a b : ℕ+ × LatticeSite d → ℝ} (hab : ∀ i : ℕ+ × LatticeSite d, i.1.val ≤ n → a i = b i) :
    canon p x F n a = canon p x F n b := by
  apply integral_congr_ae
  refine ae_of_all _ fun z => congrArg (F z * ·) ?_
  unfold pathFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hab _ (by simp [walkSite])]

include h in
lemma pastIntegral {F : (ℕ → LatticeSite d) → ℝ} (hf : Measurable F)
    (hi : Integrable F (referenceWalkIncrementLaw p)) (hn : ∀ b, 0 ≤ F b)
    {n : ℕ} (S : Set (ℕ+ × LatticeSite d → ℝ)) (hs : MeasurableSet S)
    (he : ∀ a b, (∀ i : ℕ+ × LatticeSite d, i.1.val ≤ n → a i = b i) → (a ∈ S ↔ b ∈ S)) :
    (∫ a in S, canon p x F n a ∂Measure.infinitePi μ) =
      ∫ a in S, canon p x F (n+1) a ∂Measure.infinitePi μ := by
  classical
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by unfold referenceWalkIncrementLaw; infer_instance
  have mono (T : Set (ℕ+ × LatticeSite d → ℝ)) (mt : MeasurableSet T)
      (ht : ∀ a b, (∀ i : ℕ+ × LatticeSite d, i.1.val ≤ n → a i = b i) → (a ∈ T ↔ b ∈ T)) :
      (∫ a in T, canon p x F n a ∂Measure.infinitePi μ) ≤
        ∫ a in T, canon p x F (n+1) a ∂Measure.infinitePi μ := by
    have aux := canon_increasing p x μ h hf hi hn (Nat.le_succ n)
      (T.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator mt)
      (fun a => by by_cases ha : a ∈ T <;> simp [ha]) (by
        intro a b _ hab
        by_cases ha : a ∈ T
        · simp [ha,(ht a b hab).mp ha]
        · simp [ha,(ht a b hab).not.mp ha])
    simpa only [← Set.indicator_mul_right, mul_one, integral_indicator mt] using aux
  refine le_antisymm (mono S hs he) ?_
  have aux := mono Sᶜ hs.compl (fun a b hab => not_congr (he a b hab))
  have hh (k) : Integrable (canon p x F k) (Measure.infinitePi μ) :=
    (canon_integrable p x μ h hf hi k).integral_prod_left
  rw [setIntegral_compl hs (hh n),setIntegral_compl hs (hh (n+1)),
    canon_expectation p x μ h hf hi n,canon_expectation p x μ h hf hi (n+1)] at aux
  exact (sub_le_sub_iff_left _).mp aux

include h in
lemma centeredMax {F : (ℕ → LatticeSite d) → ℝ} (hf : Measurable F)
    (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1)
    (c u : ℝ) (hu : 0 < u) (N : ℕ) :
    let X := fun n a => canon p x F n a - c * canon p x (fun _ => 1) n a
    ENNReal.ofReal u * Measure.infinitePi μ {a | ∃ n : ℕ, n ≤ N ∧ u ≤ |X n a|} ≤
      ENNReal.ofReal (∫ a, |X N a| ∂Measure.infinitePi μ) := by
  intro X
  let Q := Measure.infinitePi μ
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by unfold referenceWalkIncrementLaw; infer_instance
  have hi : Integrable F (referenceWalkIncrementLaw p) := bounded_integrable hf hb
  have hf' (n) : Integrable (canon p x F n) Q := (canon_integrable p x μ h hf hi n).integral_prod_left
  have h1 (n) : Integrable (canon p x (fun _ => 1) n) Q :=
    (canon_integrable p x μ h measurable_const (integrable_const _) n).integral_prod_left
  have mX (n) : StronglyMeasurable (X n) :=
    ((canon_meas p x hf n).sub (measurable_const.mul (canon_meas p x measurable_const n))).stronglyMeasurable
  let G := Filtration.natural X mX
  have hm : Martingale X G Q := by
    apply martingale_of_setIntegral_eq_succ (Filtration.stronglyAdapted_natural mX)
      (fun n => (hf' n).sub ((h1 n).const_mul c))
    intro n S hs
    have he (a b) (hab : ∀ i : ℕ+ × LatticeSite d, i.1.val ≤ n → a i = b i) :
        a ∈ S ↔ b ∈ S := by
      rw [show G n = _ from Filtration.natural_eq_comap X mX n] at hs
      obtain ⟨T,_,rfl⟩ := hs
      have ee : (fun j : Set.Iic n => X j.val a) = fun j : Set.Iic n => X j.val b := by
        funext j
        have e : ∀ i : ℕ+ × LatticeSite d, i.1.val ≤ j.val → a i = b i :=
          fun i h' => hab i (h'.trans j.property)
        unfold X
        rw [samePast p x e, samePast p x e]
      simp only [Set.mem_preimage,ee]
    have ms : MeasurableSet S := G.le n _ hs
    simp only [X,integral_sub ((hf' _).integrableOn) (((h1 _).const_mul c).integrableOn),
      integral_const_mul]
    rw [pastIntegral p x μ h hf hi (fun b => (hb b).1) S ms he,
      pastIntegral p x μ h measurable_const (integrable_const _) (fun _ => zero_le_one) S ms he]
  have hsub : Submartingale (fun n a => |X n a|) G Q := by
    exact
      hm.submartingale.sup hm.neg.submartingale
  have mx := maximal_ineq (ε := u.toNNReal) hsub (fun _ _ => abs_nonneg _) N
  simp only [Real.coe_toNNReal _ hu.le, ENNReal.ofReal, Finset.le_sup'_iff,
    Finset.mem_range,Nat.lt_succ_iff] at mx ⊢
  exact mx.trans (ENNReal.ofReal_le_ofReal (setIntegral_le_integral
    (hsub.integrable N) (ae_of_all _ fun _ => abs_nonneg _)))

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
