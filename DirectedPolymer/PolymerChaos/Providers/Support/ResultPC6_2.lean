module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.CountMeet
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

open Finset

noncomputable abbrev gapSum (p : PMF (LatticeSite d)) (k n : ℕ) :=
  ∑ r ∈ range (n+1), renewalKernelConvolution
    (fun _ j => (referenceWalkCollisionProbability p (j:ℕ)).toReal) k 0 r (Nat.zero_le _)

theorem cc_range (n : ℕ) : Icc 0 n = range (n+1) := by ext; simp

theorem gap_order (p : PMF (LatticeSite d)) (k n : ℕ) :
    gapSum p k n = ∑ A ∈ (Icc 1 n).powersetCard k, links (meetK p) 0 A := by
  have h := ordered_sum (meetK p) (fun _ => 1) 0 n (Nat.zero_le _) k
  simp only [block,cc_range,mul_one,chain,dite_eq_left (Nat.zero_le _),meetK,Nat.add_sub_cancel_left] at h
  exact h.symm

theorem PC6_2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n k : ℕ),
  let u := fun r => (referenceWalkCollisionProbability p r).toReal
  let b := fun (k t : ℕ) => ∑ r ∈ Finset.range (t + 1),
    renewalKernelConvolution (fun _ j => u (j : ℕ)) k 0 r (Nat.zero_le r)
  HasSum (fun z : PathIncrements d n × PathIncrements d n =>
    (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
      (Nat.choose (pathCollisionLocalTime n z.1 z.2) k : ℝ)) (b k n)
) := by
  intro d p n k u b
  change HasSum _ (gapSum p k n)
  rw [gap_order]
  refine (hasSum_sum (f := fun A (z : PathIncrements d n × PathIncrements d n) =>
    (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
      (if A ⊆ meetTimes z.1 z.2 then 1 else 0))
    (fun A ha => meet_sum p n A (mem_powersetCard.mp ha).1)).congr_fun fun z => ?_
  rw [meet_count,choose_sum (filter_subset _ _),mul_sum]

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
