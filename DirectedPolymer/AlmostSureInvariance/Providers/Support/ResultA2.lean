module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

public import Mathlib.Tactic
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.Selection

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
theorem A2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let R := referenceWalkIncrementLaw p
  ∀ (F : ℕ → (ℕ → LatticeSite d) → ℝ) (hF : ∀ n, Measurable (F n))
    (hBound : ∃ C : ℝ, ∀ n b, |F n b| ≤ C)
    (hReplace : ∀ m : ℕ, Tendsto (fun n =>
      ∫ z, |F n z.1 - F n (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R)) atTop (𝓝 0)),
    let error := fun n η => ⨆ N : ℕ, ENNReal.ofReal
      |polymerExpectation p (w η) x N (F n) - (∫ b, F n b ∂R)|
    (∀ n : ℕ, AEMeasurable (error n) P) ∧
    Tendsto (fun n => ∫⁻ η, error n η ∂P) atTop (𝓝 0)
) := by

  intro d p ν _ β e Ω _ P _ ω hi hl x hw w R F hf hb hr error
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  obtain ⟨D,G,hd,hg,hg',he,ht⟩ := boundedTests p ν β e P ω hi hl x F hf hb
  have hm (n : ℕ) : AEMeasurable (error n) P := by
    simp only [error,← Real.norm_eq_abs]
    exact AEMeasurable.iSup fun N =>
      ((ht n N).1.aemeasurable.sub aemeasurable_const).norm.ennreal_ofReal
  refine ⟨hm,?_⟩
  have hbound (n : ℕ) : error n ≤ᵐ[P] fun _ => ENNReal.ofReal D := by
    filter_upwards [ae_all_iff.mpr fun N => (ht n N).2] with η h
    exact iSup_le fun N => ENNReal.ofReal_le_ofReal (h N).2
  obtain ⟨_,_,hwlim⟩ := meanLimit p ν β e P ω hi hl x hw
  refine bySummableSelection _ _ _ hwlim (fun m => replacementMean R F hf hb m (hr m)) ?_
  intro m n hW hR
  obtain ⟨C,hC⟩ := hb
  have h := B1 p ν β e P ω hi hl x (fun i => F (n i)) (fun i => hf (n i))
    ⟨C,fun i b => hC (n i) b⟩ m hW hR
  have ha : ∀ᵐ η ∂P, Tendsto (fun k => error (n k) η) atTop (𝓝 0) := by
    filter_upwards [h] with η hη
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    by_cases htop : ε = ∞
    · simp [htop]
    filter_upwards [hη ε.toReal (ENNReal.toReal_pos hε.ne' htop)] with k hk
    exact iSup_le fun N => (ENNReal.ofReal_le_ofReal (hk N).le).trans ENNReal.ofReal_toReal_le
  have hc := tendsto_lintegral_of_dominated_convergence' (μ := P)
    (F := fun k => error (n k)) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal D) (fun k => hm (n k)) (fun k => hbound (n k))
    (by simp) ha
  simpa only [lintegral_zero] using hc

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
