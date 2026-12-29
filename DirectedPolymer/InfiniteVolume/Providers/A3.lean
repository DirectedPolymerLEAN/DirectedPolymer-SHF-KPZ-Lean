module

public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA3

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.InfiniteVolume.Providers
@[expose] public section


theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ᵐ η ∂P,
    let transition := infiniteVolumePolymerTransitionProbability p ν β hExp (fun j => ω j η)
    ∀ (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) (y z : LatticeSite d),
      transition m n (hmk.trans hkn) y z = ∑' v, transition m k hmk y v * transition k n hkn v z
) := @DirectedPolymer.Internal.InfiniteVolume.Proofs.A3

end
end DirectedPolymer.Internal.InfiniteVolume.Providers
