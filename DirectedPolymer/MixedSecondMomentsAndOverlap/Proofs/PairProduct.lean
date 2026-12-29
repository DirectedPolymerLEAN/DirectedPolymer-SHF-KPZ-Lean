module
public import DirectedPolymer.CollisionSecondMoments.Environment
import Mathlib.Tactic

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

theorem averageTwoProducts {J Ω : Type*} [DecidableEq J] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : J → Ω → ℝ≥0∞)
    (hY : ∀ q, Measurable (Y q)) (hi : iIndepFun Y P)
    (h1 : ∀ q, (∫⁻ η, Y q η ∂P) = 1) (b : ℝ≥0∞)
    (h2 : ∀ q, (∫⁻ η, (Y q η)^2 ∂P) = b) (s t : Finset J) :
    (∫⁻ η, (∏ q ∈ s, Y q η) * ∏ q ∈ t, Y q η ∂P) = b ^ (s ∩ t).card := by
  classical
  let g (q : J) (r : ℝ≥0∞) := if q ∈ s ∩ t then r ^ 2 else r
  have hg (q : J) : Measurable (g q) := by
    unfold g
    split <;> fun_prop
  have hf : (s ∪ t).filter (· ∈ s ∩ t) = s ∩ t := by ext; simp; tauto
  have hp (η : Ω) : (∏ q ∈ s, Y q η) * ∏ q ∈ t, Y q η =
      ∏ q ∈ s ∪ t, g q (Y q η) := by
    rw [← Finset.prod_union_inter]
    have he (q : J) : g q (Y q η) = Y q η * (if q ∈ s ∩ t then Y q η else 1) := by
      unfold g
      split <;> simp [pow_two]
    simp_rw [he]
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter, hf]
  simp_rw [hp]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun (s ∪ t) _ (hi.comp g hg)
    (fun q => (hg q).comp (hY q))).trans ?_
  have hav (q : J) : (∫⁻ η, g q (Y q η) ∂P) = if q ∈ s ∩ t then b else 1 := by
    by_cases h : q ∈ s ∩ t
    · simpa only [g, ite_eq_left h] using h2 q
    · simpa only [g, ite_eq_right h] using h1 q
  change (∏ q ∈ s ∪ t, ∫⁻ η, g q (Y q η) ∂P) = _
  simp_rw [hav]
  rw [← Finset.prod_filter, hf, Finset.prod_const]

theorem arrivalPosition {d : ℕ+} (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a : PathIncrements d (n-m)) (i : Fin (n-m)) :
    (pathArrival m n hmn x a i).2 =
      pathPosition 0 (n-m) x a ⟨i.val+1, Nat.zero_le _, Nat.succ_le_of_lt i.isLt⟩ := by
  simp only [pathArrival, pathPosition, Nat.sub_zero, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hh : (m + k.val + 1 ≤ m + i.val + 1) ↔ k.val + 1 ≤ i.val + 1 := by omega
  simp only [hh]

theorem arrivalInter {d : ℕ+} (m n l : ℕ) (hn : m ≤ n) (hl : m ≤ l) (x y : LatticeSite d)
    (a : PathIncrements d (n-m)) (b : PathIncrements d (l-m)) :
    (Finset.univ.image (pathArrival m n hn x a) ∩
      Finset.univ.image (pathArrival m l hl y b)).card = pathCollisionLocalTimeFromSites x y a b := by
  unfold pathCollisionLocalTimeFromSites
  rw [Finset.sum_boole, Nat.cast_id]
  let i (j : Fin (min (n-m) (l-m))) : Fin (n-m) := ⟨j.val, by omega⟩
  let k (j : Fin (min (n-m) (l-m))) : Fin (l-m) := ⟨j.val, by omega⟩
  symm
  apply Finset.card_bij (fun j _ => pathArrival m n hn x a (i j))
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i j, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨k j, Finset.mem_univ _, Prod.ext rfl ?_⟩⟩
    rw [arrivalPosition, arrivalPosition]
    exact h.symm
  · intro j _ j' _ he
    exact Fin.ext (congrArg (fun r : Fin (n-m) => r.val) (pathArrival_injective m n hn x a he))
  · intro q hq
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hq
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨s, _, he⟩ := Finset.mem_image.mp hb
    have htime := congrArg (fun q : ℕ+ × LatticeSite d => q.1.val) he
    change m + s.val + 1 = m + r.val + 1 at htime
    let j : Fin (min (n-m) (l-m)) := ⟨r.val, by omega⟩
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hs : s = k j := Fin.ext (by change s.val = r.val; omega)
    rw [hs] at he
    have h := congrArg Prod.snd he
    rw [arrivalPosition, arrivalPosition] at h
    exact h.symm

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
