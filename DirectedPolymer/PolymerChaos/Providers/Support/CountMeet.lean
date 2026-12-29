module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.Meet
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

theorem choose_sum {D A : Finset ℕ} (ha : A ⊆ D) (k : ℕ) :
    (Nat.choose A.card k : ℝ) = ∑ s ∈ D.powersetCard k, if s ⊆ A then 1 else 0 := by
  have h : (D.powersetCard k).filter (· ⊆ A) = A.powersetCard k := by
    ext s
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans ha,h.2⟩,h.1⟩⟩
  rw [sum_boole, h, card_powersetCard]

noncomputable abbrev meetTimes (a b : PathIncrements d n) :=
  (Icc 1 n).filter fun t => incrementPrefixSum a t = incrementPrefixSum b t

theorem meet_count (a b : PathIncrements d n) :
    pathCollisionLocalTime n a b = (meetTimes a b).card := by
  rw [pathCollisionLocalTime,meetTimes,card_filter]
  refine sum_bij (fun j _ => j.val+1) (fun j _ => mem_Icc.mpr ⟨by omega,by omega⟩)
    (fun i _ j _ h => Fin.ext (by omega)) ?_ ?_
  · intro r hr
    obtain ⟨_,_⟩ := mem_Icc.mp hr
    exact ⟨⟨r-1,by omega⟩, mem_univ _, by simp only; omega⟩
  · intro j _
    simp [pathPosition_eq_incrementPrefixSum]

theorem meet_sum (p : PMF (LatticeSite d)) (n : ℕ) (A : Finset ℕ) (ha : A ⊆ Icc 1 n) :
    HasSum (fun z : PathIncrements d n × PathIncrements d n =>
      (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
      (if A ⊆ meetTimes z.1 z.2 then 1 else 0)) (links (meetK p) 0 A) := by
  let f := fun z : PathIncrements d n × PathIncrements d n =>
      referencePathProbability p z.1 * referencePathProbability p z.2 *
        (if A ⊆ meetTimes z.1 z.2 then 1 else 0)
  have h : ∑' z, f z ≤ 1 := by
    rw [ENNReal.tsum_prod',← pair_referenceProbability_total p n]
    refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b => ?_
    dsimp only [f]
    split <;> simp
  have e : ∑' z, f z = collide p 0 n A := by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun a => tsum_congr fun b => ?_
    have iff : A ⊆ meetTimes a b ↔ ∀ t ∈ A, incrementPrefixSum a t = incrementPrefixSum b t :=
      ⟨fun hab t ht => (mem_filter.mp (hab ht)).2,fun hab _ ht => mem_filter.mpr ⟨ha ht,hab _ ht⟩⟩
    simp only [f,iff,Nat.sub_zero]
  have hs := real_sum (h.trans_lt ENNReal.one_lt_top).ne
  rw [e] at hs
  rw [← meet_prob p 0 n A ha]
  exact hs.congr_fun fun z => by simp [f,ENNReal.toReal_mul,apply_ite ENNReal.toReal]

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
