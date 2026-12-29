module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

public import DirectedPolymer.InvariancePrinciple.Providers.Support.Interpolation
public import DirectedPolymer.InvariancePrinciple.Providers.Support.MeanTransfer
public import Mathlib.Tactic
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultA2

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
theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw (referenceWalkCovariance p h₂) μ)
    (f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ),
    let Y := fun n N η => polymerExpectation p (w η) x N (fun b => f (rescaledWalkPath c (fun j => Real.sqrt j) n b))
    let error := fun n η => ⨆ k : ℕ, ENNReal.ofReal
      |Y n (n + k) η - (∫ y, f y ∂(μ : Measure _))|
    (∀ n : ℕ, AEMeasurable (error n) P) ∧
    Tendsto (fun n => ∫⁻ η, error n η ∂P) atTop (𝓝 0)
) := by

  intro d p h₂ ν instν β e Ω m P instP ω hi hl x hw w c μ hμ f Y error
  let R := referenceWalkIncrementLaw p
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  let X := rescaledWalkPath c (fun j => Real.sqrt j)
  have hd : TendstoInDistribution (rescaledWalkPath c (fun j => Real.sqrt j))
      atTop id (fun _ => referenceWalkIncrementLaw p) (μ : Measure _) := by
    exact rescaledWalkPath_tendstoInDistribution p h₂ μ hμ
  have hh := (tendstoInDistribution_iff_forall_integral_rclike_tendsto
    ℝ hd.forall_aemeasurable hd.aemeasurable_limit).mp hd
  have hx : ∀ n, Measurable (X n) := path_measurable c _
  let F := fun n b => f (X n b)
  let b := fun n => ∫ a, F n a ∂R
  let a := ∫ y, f y ∂(μ : Measure _)
  have hF (n) : Measurable (F n) := f.continuous.measurable.comp (hx n)
  have hb : ∃ C : ℝ, ∀ n z, |F n z| ≤ C :=
    ⟨‖f‖,fun n z => by rw [← Real.norm_eq_abs];exact f.norm_coe_le_norm _⟩
  have hs : Tendsto (fun j : ℕ => Real.sqrt j) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let E := fun n η => ⨆ N, ENNReal.ofReal |Y n N η - b n|
  have H : (∀ n, AEMeasurable (E n) P) ∧ Tendsto (fun n => ∫⁻ η, E n η ∂P) atTop (𝓝 0) :=
    DirectedPolymer.Internal.AlmostSureInvariance.Proofs.A2 p ν β e P ω hi hl x hw F hF hb
      (fun t => replacement_for_test p (μ : Measure _) X hx f t hh (path_replacement c _ p hs t))
  obtain ⟨_,_,_,_,_,_,ht⟩ := boundedTests p ν β e P ω hi hl x F hF hb
  constructor
  · intro n
    simp only [error,← Real.norm_eq_abs]
    exact AEMeasurable.iSup fun k =>
      ((ht n (n+k)).1.aemeasurable.sub aemeasurable_const).norm.ennreal_ofReal
  have hb' : Tendsto b atTop (𝓝 a) := hh f
  have hc : Tendsto (fun n => ENNReal.ofReal |b n - a|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp (hb'.sub_const a).abs
  have ht' := H.2.add hc
  rw [zero_add] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => zero_le) (fun n => ?_)
  calc
    _ ≤ ∫⁻ η, E n η + ENNReal.ofReal |b n - a| ∂P := by
      apply lintegral_mono
      intro η
      exact iSup_le fun k => (ENNReal.ofReal_le_ofReal (abs_sub_le (Y n (n+k) η) (b n) a)).trans
        (ENNReal.ofReal_add_le.trans (add_le_add (le_iSup (fun N => ENNReal.ofReal |Y n N η - b n|) _) le_rfl))
    _ = _ := by rw [lintegral_add_left' (H.1 n)]; simp

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
