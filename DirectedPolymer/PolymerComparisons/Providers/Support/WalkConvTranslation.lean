module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.WalkConvPaths
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
public import DirectedPolymer.FiniteVolume.Identities.PathSplitting
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

section
variable {d : ℕ+} (p q : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)

lemma walk_convolution_arrival {n : ℕ} (a b : PathIncrements d n) (j : Fin n) :
    let k := pathArrival 0 n (Nat.zero_le n) 0 a j
    pathArrival 0 n (Nat.zero_le n) 0 (a + b) j =
      (k.1, k.2 + incrementPrefixSum b k.1.val) := by
  simp only [pathArrival, pathPosition_eq_incrementPrefixSum, Nat.sub_zero, zero_add]
  congr 1
  unfold incrementPrefixSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (if i.val < j.val + 1 then a i + b i else 0) =
    (if i.val < j.val + 1 then a i else 0) + (if i.val < j.val + 1 then b i else 0)
  split <;> simp only [add_zero]

/-- Given the added path, evaluate the original partition function in the
environment translated at each time by the current position of that path. -/
lemma walk_convolution_partition (η : ℕ+ × LatticeSite d → ℝ) (n : ℕ) :
    normalizedPointToPlanePartitionFunction
      (p.bind (fun x => q.map (fun y => x + y))) ν β e η 0 n (Nat.zero_le n) 0 =
      ∑' b : PathIncrements d n, referencePathProbability q b *
        normalizedPointToPlanePartitionFunction p ν β e
          (fun k => η (k.1, k.2 + incrementPrefixSum b k.1.val)) 0 n (Nat.zero_le n) 0 := by
  simp_rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum,
    unnormalizedPolymerWeight]
  rw [walk_convolution_average p q]
  apply tsum_congr
  intro b
  apply congrArg (_ * ·)
  apply tsum_congr
  intro a
  simp_rw [normalized_pathWeight_eq_prod, walk_convolution_arrival]

/-- Spatial translations that depend on time preserve the i.i.d. field. -/
lemma walk_convolution_translation (u : ℕ+ → LatticeSite d) :
    let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    MeasurePreserving (fun (η : ℕ+ × LatticeSite d → ℝ) k =>
      η (k.1, k.2 + u k.1)) P P := by
  intro P
  let σ := fun k : ℕ+ × LatticeSite d => (k.1, k.2 + u k.1)
  have hinj : Function.Injective σ := by
    rintro ⟨t,x⟩ ⟨s,y⟩ h
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    exact Prod.ext rfl (add_right_cancel he)
  exact ⟨Measurable.of_eval (fun k => measurable_pi_apply (σ k)),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ+ × LatticeSite d => ν) hinj⟩
end

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
