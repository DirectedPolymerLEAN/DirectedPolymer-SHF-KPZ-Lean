module

public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultC4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.InvariancePrinciple.Providers
@[expose] public section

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
) := @DirectedPolymer.Internal.InvariancePrinciple.Proofs.C4

end
end DirectedPolymer.Internal.InvariancePrinciple.Providers
