module

public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA4

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.InfiniteVolume.Providers
@[expose] public section


theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ᵐ η ∂P,
    let μ := infiniteVolumePolymerPrefixProbability p ν β hExp (fun j => ω j η)
    ∀ (m n : ℕ) (hmn : m ≤ n) (y : LatticeSite d),
      (∑' a, μ m n hmn y a) = 1 ∧
      ∀ (N : ℕ) (hnN : n ≤ N) (a : PathIncrements d (n - m)),
        μ m n hmn y a = ∑' b : PathIncrements d (N - m),
          if (fun i : Fin (n - m) => b (Fin.castLE (Nat.sub_le_sub_right hnN m) i)) = a
          then μ m N (hmn.trans hnN) y b else 0
) := @DirectedPolymer.Internal.InfiniteVolume.Proofs.A4

end
end DirectedPolymer.Internal.InfiniteVolume.Providers
