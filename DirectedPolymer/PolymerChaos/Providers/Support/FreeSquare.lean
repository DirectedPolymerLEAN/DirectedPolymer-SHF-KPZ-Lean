module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.ResultPC6_2
public import DirectedPolymer.PolymerChaos.Providers.Support.ResultPC4_4
public import DirectedPolymer.PolynomialChaos.Providers.Support.Mass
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

open Finset DirectedPolymer.Internal.PolynomialChaos.Proofs

theorem inter_time (hmn : m ≤ n) (x : LatticeSite d) (a b : PathIncrements d (n-m)) :
    (pathArrivalSites m n hmn x a ∩ pathArrivalSites m n hmn x b).card =
    pathCollisionLocalTime (n-m) a b := by
  have e : pathArrivalSites m n hmn x a ∩ pathArrivalSites m n hmn x b =
      (univ.filter (fun j => pathArrival m n hmn x a j ∈ pathArrivalSites m n hmn x b)).image
        (pathArrival m n hmn x a) := by
    ext i
    rw [mem_inter]
    change (i ∈ univ.image (pathArrival m n hmn x a) ∧ _) ↔ _
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      exact ⟨j,hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,hj⟩
  rw [e,card_image_of_injective _ (pathArrival_injective ..),card_filter,pathCollisionLocalTime]
  refine sum_congr rfl fun j _ => ?_
  simp only [mem_arr]
  simp only [pathArrival,pathPosition_eq_incrementPrefixSum]
  have h : m < m+j.val+1 ∧ m+j.val+1 ≤ n := by omega
  simp [h.1,h.2,show m+j.val+1-m=j.val+1 by omega,eq_comm]

noncomputable abbrev slice {ι : Type*} (f : Finset ι → ℝ) (k : ℕ) (A : Finset ι) :=
  if A.card = k then f A else 0

noncomputable abbrev visit (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :=
  referenceWalkVisitWeight p m n hmn x (fun _ => 1)

theorem free_sq (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) (k : ℕ) :
    HasSum (fun A => (slice (visit p m n hmn x) k A)^2) (gapSum p k (n-m)) := by
  let c := fun a => (walkPMF p (n-m) a).toReal
  let S := pathArrivalSites m n hmn x
  have hc := uniform_bound (walkPMF p (n-m)) S (n-m) (fun a _ => (arr_card a).le) 1
  have hd := (sum_inclusion_mul_eq_sum_inter c S c S (fun _ => 1) hc hc).2.2 k
  have he := hd.2.congr_fun (g := fun A => (slice (visit p m n hmn x) k A)^2) (fun A => by
    by_cases ha : A.card = k <;> simp [slice,visit,prob_visit,c,S,ha,sq])
  simp only [S,prod_const_one,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,inter_time] at he
  convert he using 1
  exact (PC6_2 p (n-m) k).tsum_eq.symm

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
