module

public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance

public import DirectedPolymer.Donsker.ReferenceWalkCovariance
public import DirectedPolymer.Donsker.IsBrownianMotionLaw
public import DirectedPolymer.Donsker.Providers.Support.ResultB4
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u v w
namespace DirectedPolymer.Internal.Donsker.Proofs
public section

theorem C4 : (
∀ {d : ℕ+}
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x),
  let p := simpleSymmetricStepDistribution d
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ)) μ)
    (κ : Kernel Ω (ℕ → LatticeSite d)) [IsMarkovKernel κ]
    (hκ : ∀ᵐ η ∂P, ∀ (n : ℕ) (a : PathIncrements d (n - 0)),
      κ η {b | ∀ i : Fin (n - 0), b i.val = a i} =
        infiniteVolumePolymerPrefixProbability p ν β hExp (fun j => ω j η)
          0 n (Nat.zero_le _) x a)
    (f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ),
    let Y := fun n η => ∫ b, f (rescaledWalkPath 0 (fun j => Real.sqrt j) n b) ∂κ η
    Tendsto (fun n => ∫ η, |Y n η - (∫ y, f y ∂(μ : Measure _))| ∂P) atTop (𝓝 0) ∧
    TendstoInMeasure P Y atTop (fun _ => ∫ y, f y ∂(μ : Measure _))
) := by
  intro d ν instν β hExp Ω m P instP ω hIndep hLaw x hWeak p μ hμ κ instκ hκ f
  let : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  have hd : TendstoInDistribution (rescaledWalkPath 0 (fun j => Real.sqrt j))
      atTop id (fun _ => referenceWalkIncrementLaw p) (μ : Measure _) := by
    obtain ⟨ρ, _, hu, ht⟩ := B4 d
    have he : μ = ρ := hu μ hμ
    rw [he]
    exact ht
  have hh := (tendstoInDistribution_iff_forall_integral_rclike_tendsto
    ℝ hd.forall_aemeasurable hd.aemeasurable_limit).mp hd
  exact infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto p ν β hExp P ω hIndep hLaw x hWeak
    0 (fun j => Real.sqrt j) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (μ : Measure _) hh κ hκ f

end
end DirectedPolymer.Internal.Donsker.Proofs
