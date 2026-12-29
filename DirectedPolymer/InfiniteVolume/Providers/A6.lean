module

public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA6

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.InfiniteVolume.Providers
@[expose] public section


theorem A6 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ (m : ℕ) (y : LatticeSite d),
  ∃ κ : Kernel Ω (ℕ → LatticeSite d), IsMarkovKernel κ ∧
    ∀ᵐ η ∂P,
      let ξ := fun j => ω j η
      let μ := infiniteVolumePolymerPrefixProbability p ν β hExp ξ
      let transition := infiniteVolumePolymerTransitionProbability p ν β hExp ξ
      let S := fun (b : ℕ → LatticeSite d) (j : ℕ) => y + ∑ i ∈ Finset.range j, b i
      (∀ (n : ℕ) (hmn : m ≤ n) (a : PathIncrements d (n - m)),
        κ η {b | ∀ i : Fin (n - m), b i.val = a i} = μ m n hmn y a) ∧
      (∀ ρ : Measure (ℕ → LatticeSite d), IsProbabilityMeasure ρ →
        (∀ (n : ℕ) (hmn : m ≤ n) (a : PathIncrements d (n - m)),
          ρ {b | ∀ i : Fin (n - m), b i.val = a i} = μ m n hmn y a) → ρ = κ η) ∧
      (∀ (n : ℕ) (hmn : m ≤ n) (z : LatticeSite d),
        κ η {b | S b (n - m) = z} = transition m n hmn y z) ∧
      (∫⁻ b, ∑' j : ℕ+, (if S b.1 j.val = S b.2 j.val then (1 : ℝ≥0∞) else 0)
        ∂((κ η).prod (κ η))) =
        ∑' j : ℕ+, ∑' z, (transition m (m + j.val) (Nat.le_add_right m _) y z) ^ 2
) := @DirectedPolymer.Internal.InfiniteVolume.Proofs.A6

end
end DirectedPolymer.Internal.InfiniteVolume.Providers
