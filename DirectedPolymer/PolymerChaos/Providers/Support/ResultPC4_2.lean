module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.Ordered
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

theorem PC4_2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n)
  (x : LatticeSite d) (g : LatticeSite d → ℝ)
  (hg : Summable (fun y => (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y|))
  (k : ℕ) (a : ℕ → ℕ+ × LatticeSite d),
  let t := fun j : ℕ => if j = 0 then m else (a (j - 1)).1.val
  let z := fun j : ℕ => if j = 0 then x else (a (j - 1)).2
  (∀ j < k, t j < t (j + 1)) → t k ≤ n →
  let q := fun (r : ℕ) (y z : LatticeSite d) =>
    (referenceWalkTransitionProbability p 0 r (Nat.zero_le r) y z).toReal
  let Q := ∏ j ∈ Finset.range k, q (t (j + 1) - t j) (z j) (z (j + 1))
  (Q ≠ 0 → Summable (fun y => q (n - t k) (z k) y * |g y|)) ∧
  referenceWalkVisitWeight p m n hmn x g ((Finset.range k).image a) =
    if Q = 0 then 0 else Q * ∑' y, q (n - t k) (z k) y * g y
) := by
  intro d p m n hmn x g hg k a t z ht hn q Q
  have hs := visit_push hg k a t z rfl rfl (fun j => by simp [t]) (fun j => by simp [z]) ht hn
  change HasSum (fun y => Q * q (n-t k) (z k) y * g y) _ at hs
  have hs' : HasSum (fun y => Q * (q (n-t k) (z k) y * g y)) (referenceWalkVisitWeight p m n hmn x g ((Finset.range k).image a)) := by
    simpa only [mul_assoc] using hs
  refine ⟨?_,?_⟩
  · intro hQ
    have hh := hs'.summable.mul_left Q⁻¹
    refine hh.abs.congr fun y => ?_
    rw [inv_mul_cancel_left₀ hQ,abs_mul,abs_of_nonneg (show 0 ≤ q (n-t k) (z k) y by exact ENNReal.toReal_nonneg)]
  · rw [← hs'.tsum_eq,tsum_mul_left]
    split
    · next h => rw [h,zero_mul]
    · rfl

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
