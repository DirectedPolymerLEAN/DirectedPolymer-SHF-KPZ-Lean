module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.ResultPC6_1
public import DirectedPolymer.PolymerChaos.Providers.Support.Weights
public import DirectedPolymer.CollisionSecondMoments.WalkRenewal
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

open Finset CollisionSecondMoments

noncomputable abbrev collide (p : PMF (LatticeSite d)) (m l : ℕ) (A : Finset ℕ) :=
  ∑' a : PathIncrements d l, ∑' b : PathIncrements d l,
    referencePathProbability p a * referencePathProbability p b *
      (if ∀ t ∈ A, incrementPrefixSum a (t-m) = incrementPrefixSum b (t-m) then 1 else 0)

theorem meet_split (p : PMF (LatticeSite d)) (m r l : ℕ) (hr : m ≤ r)
    (A : Finset ℕ) (ha : ∀ t ∈ A, r < t) :
    collide p m (r-m+l) (insert r A) =
      referenceWalkCollisionProbability p (r-m) * collide p r l A := by
  unfold collide
  rw [tsum_pair_append,collision_probability_prefix,← tsum_pair_multiply]
  refine tsum_congr fun a => tsum_congr fun b => tsum_congr fun c => tsum_congr fun e => ?_
  simp only [referencePathProbability_append,forall_mem_insert,incrementPrefixSum_append_left a c le_rfl,
    incrementPrefixSum_append_left b e le_rfl]
  by_cases h : incrementPrefixSum a (r-m) = incrementPrefixSum b (r-m)
  · have hh : (∀ t ∈ A, incrementPrefixSum (Fin.append a c) (t-m) =
                           incrementPrefixSum (Fin.append b e) (t-m)) ↔
              (∀ t ∈ A, incrementPrefixSum c (t-r) = incrementPrefixSum e (t-r)) := by
      refine forall_congr' fun t => forall_congr' fun ht => ?_
      have := ha t ht
      rw [show t-m = r-m+(t-r) by omega,incrementPrefixSum_append_right,incrementPrefixSum_append_right,
        ← incrementPrefixSum_length a, ← incrementPrefixSum_length b,h,add_right_inj]
    simp only [h,hh,true_and,ite_true,mul_one]
    ac_rfl
  · simp [h]

noncomputable abbrev meetK (p : PMF (LatticeSite d)) (s t : ℕ) :=
  (referenceWalkCollisionProbability p (t-s)).toReal

theorem meet_prob (p : PMF (LatticeSite d)) (m n : ℕ) (A : Finset ℕ)
    (ha : A ⊆ Icc (m+1) n) :
    (collide p m (n-m) A).toReal = links (meetK p) m A := by
  induction A using Finset.strongInductionOn generalizing m with
  | _ A ih =>
    by_cases hn : A = ∅
    · simp [hn,collide,links,pair_referenceProbability_total]
    let r := A.min' (nonempty_iff_ne_empty.mpr hn)
    have hr : r ∈ A := min'_mem A _
    have ht := mem_Icc.mp (ha hr)
    have hsub : A.erase r ⊆ Icc (r+1) n := by
      intro b hb
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      exact mem_Icc.mpr ⟨lt_of_le_of_ne (A.min'_le b hb) (Ne.symm hne),(mem_Icc.mp (ha hb)).2⟩
    have hB (t) (h : t ∈ A.erase r) : r < t := (mem_Icc.mp (hsub h)).1
    have e := meet_split p m r (n-r) (by omega) _ hB
    rw [show r-m+(n-r) = n-m by omega] at e
    have h := links_insert (meetK p) (show m ≤ r by omega) hB
    rw [insert_erase hr] at h e
    rw [e,ENNReal.toReal_mul,h,ih _ (erase_ssubset hr) r hsub]

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
