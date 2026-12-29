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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.Interpolation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

theorem C4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ (c : Fin (d : ℕ) → ℝ) (scale : ℕ → ℝ) (hScale : Tendsto scale atTop atTop)
    (μ : Measure (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ))) [IsProbabilityMeasure μ]
    (hLimit : ∀ f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ,
      Tendsto (fun n => ∫ b, f (rescaledWalkPath c scale n b) ∂referenceWalkIncrementLaw p)
        atTop (𝓝 (∫ y, f y ∂μ)))
    (κ : Kernel Ω (ℕ → LatticeSite d)) [IsMarkovKernel κ]
    (hκ : ∀ᵐ η ∂P, ∀ (n : ℕ) (a : PathIncrements d (n - 0)),
      κ η {b | ∀ i : Fin (n - 0), b i.val = a i} =
        infiniteVolumePolymerPrefixProbability p ν β hExp (fun j => ω j η)
          0 n (Nat.zero_le _) x a)
    (f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ),
    let Y := fun n η => ∫ b, f (rescaledWalkPath c scale n b) ∂κ η
    Tendsto (fun n => ∫ η, |Y n η - (∫ y, f y ∂μ)| ∂P) atTop (𝓝 0) ∧
    TendstoInMeasure P Y atTop (fun _ => ∫ y, f y ∂μ)
) := by
  intro d p ν _ β e Ω _ P _ ω hi hl x hw c scale hs μ _ hlim κ _ hκ f
  exact C2 p ν β e P ω hi hl x hw μ (rescaledWalkPath c scale) (path_measurable c scale)
    hlim (path_replacement c scale p hs) (determined c scale) κ hκ f

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
