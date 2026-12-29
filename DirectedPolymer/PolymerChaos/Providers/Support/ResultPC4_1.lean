module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.Visits
import Mathlib.Tactic
public import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι u uα uγ
namespace DirectedPolymer.Internal.PolymerChaos.Proofs
public section

open DirectedPolymer.Internal.SpatialMoments
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {p : PMF (LatticeSite d)} {m n : ℕ} {hmn : m ≤ n} {x y : LatticeSite d}
  {g : LatticeSite d → ℝ} {A : Finset (ℕ+ × LatticeSite d)}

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
) := by
  intro d p m n hmn x g hg A
  exact ⟨fun a => arr_card a, (pay hg).summable, visit_bound hg A, fun h => visit_supp h⟩

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
