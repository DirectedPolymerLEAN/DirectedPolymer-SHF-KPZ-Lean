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
variable {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun y : ℝ => Real.exp (β*y)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (hw : WeakDisorder p ν β e P ω x)


include hi hl in
lemma boundedTests (F : ℕ → (ℕ → LatticeSite d) → ℝ) (hf : ∀ n, Measurable (F n))
    (hbound : ∃ C : ℝ, ∀ n b, |F n b| ≤ C) :
    let w := fun η j => (normalizedGibbsFactor ν β e (fun i => ω i η) j).val
    let R := referenceWalkIncrementLaw p
    ∃ (D : ℝ) (G : ℕ → (ℕ → LatticeSite d) → ℝ), 0 < D ∧
      (∀ n, Measurable (G n)) ∧ (∀ n b, G n b ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n b a, |G n b - G n a| = |F n b - F n a| / D) ∧
      ∀ n N, Integrable (fun η => polymerExpectation p (w η) x N (F n)) P ∧
        ∀ᵐ η ∂P,
          |polymerExpectation p (w η) x N (F n) - ∫ b, F n b ∂R| =
            D * |polymerExpectation p (w η) x N (G n) - ∫ b, G n b ∂R| ∧
          |polymerExpectation p (w η) x N (F n) - ∫ b, F n b ∂R| ≤ D := by
  intro w R
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  obtain ⟨C,hC⟩ := hbound
  let K := |C| + 1
  let D := K + K
  have hk : 0 < K := by unfold K; positivity
  have hd : 0 < D := add_pos hk hk
  let G := fun n b => (F n b + K) / D
  have hg (n) : Measurable (G n) := ((hf n).add measurable_const).div_const D
  have hb (n b) : G n b ∈ Set.Icc (0 : ℝ) 1 := by
    have hh : |F n b| ≤ K := (hC n b).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    exact ⟨div_nonneg (by linarith [(abs_le.mp hh).1]) hd.le,
      (div_le_one hd).mpr (add_le_add_left (abs_le.mp hh).2 _)⟩
  have he (n b) : F n b = D * G n b - K := by
    unfold G; rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel_right]

  refine ⟨D,G,hd,hg,hb,?_,?_⟩
  · intro n b a
    simp only [G,← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos hd]
  intro n N
  obtain ⟨ha,hi',hp,hmean⟩ := site_weights ν β e P ω hi hl
  let Y := fun η => polymerExpectation p (w η) x N (G n)
  let a := ∫ b, G n b ∂R
  have iy : Integrable Y P := (bounded_quotient p ν β e P ω hi hl x N (G n) (hg n) (hb n)).1
  have ig : Integrable (G n) R := bounded_integrable (hg n) (hb n)
  have er : (∫ b, F n b ∂R) = D * a - K := by
    simp_rw [he n]
    rw [integral_sub (ig.const_mul D) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ,one_smul]
  have heq : (fun η => polymerExpectation p (w η) x N (F n)) =ᵐ[P] fun η => D * Y η - K := by
    have A := DirectedPolymer.Internal.InvariancePrinciple.Proofs.A2 p P _ ha hi' hp hmean x N
    filter_upwards [(A _ ig (hg n)).1,(A (fun _ => 1) (integrable_const _) measurable_const).1,
      A4 p ν β e P ω hi hl x] with η h1 h2 h3
    let L := along x N (w η)
    have iz : Integrable L R := by
      simpa only [one_mul, L, along, walkSite] using! h2
    have ij : Integrable (fun b => G n b * L b) R := h1
    have hz : 0 < ∫ b, L b ∂R := by
      simpa only [weightedPathExpectation,one_mul,L,along,walkSite] using! (h3 N).1
    change (∫ b, F n b * L b ∂R) / (∫ b, 1 * L b ∂R) =
      D * ((∫ b, G n b * L b ∂R)/(∫ b, 1 * L b ∂R)) - K
    simp_rw [he n,sub_mul,mul_assoc,one_mul]
    rw [integral_sub (ij.const_mul D) (iz.const_mul K),integral_const_mul,integral_const_mul,
      sub_div,mul_div_assoc, mul_div_cancel_right₀ _ hz.ne']

  refine ⟨((iy.const_mul D).sub (integrable_const K)).congr heq.symm,?_⟩
  have il : 0 ≤ a := integral_nonneg fun b => (hb n b).1
  have iu : a ≤ 1 := by
    simpa using (integral_mono ig (integrable_const (1 : ℝ)) (fun b => (hb n b).2))
  filter_upwards [heq,(bounded_quotient p ν β e P ω hi hl x N (G n) (hg n) (hb n)).2] with η h hh
  change Y η ∈ Set.Icc (0 : ℝ) 1 at hh
  change |_ - _| = D * |Y η - a| ∧ _
  rw [h,er,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hd]
  exact ⟨rfl,mul_le_of_le_one_right hd.le (abs_le.mpr
    ⟨by linarith [hh.1],by linarith [hh.2]⟩)⟩

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
