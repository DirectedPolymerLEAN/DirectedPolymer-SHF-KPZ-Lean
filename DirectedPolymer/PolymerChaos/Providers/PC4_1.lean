module

public import DirectedPolymer.PolymerChaos.Providers.Support.ResultPC4_1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι
namespace DirectedPolymer.Internal.PolymerChaos.Providers
public section

theorem PC4_1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n)
  (x : LatticeSite d) (g : LatticeSite d → ℝ)
  (hg : Summable (fun y => (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y|))
  (A : Finset (ℕ+ × LatticeSite d)),
  let c := referenceWalkVisitWeight p m n hmn x g A
  (∀ a : PathIncrements d (n - m), (pathArrivalSites m n hmn x a).card = n - m) ∧
  Summable (fun a : PathIncrements d (n - m) =>
    (referencePathProbability p a).toReal * |g (pathPosition m n x a ⟨n, hmn, le_rfl⟩)|) ∧
  |c| ≤ ∑' y, (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y| ∧
  (c ≠ 0 → (∀ i ∈ A, m < i.1.val ∧ i.1.val ≤ n) ∧
    Set.InjOn Prod.fst (↑A : Set (ℕ+ × LatticeSite d)))
) := @DirectedPolymer.Internal.PolymerChaos.Proofs.PC4_1

end
end DirectedPolymer.Internal.PolymerChaos.Providers
