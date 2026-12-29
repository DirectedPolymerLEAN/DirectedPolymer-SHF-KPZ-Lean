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

@[expose] noncomputable def stepMass (p : PMF (LatticeSite d)) (l : ℕ) (x y : LatticeSite d) :=
  ∑' b : PathIncrements d l, if x + ∑ i, b i = y then referencePathProbability p b else 0

theorem step_real (p : PMF (LatticeSite d)) (l : ℕ) (x y : LatticeSite d) :
    (stepMass p l x y).toReal = q p l x y := by
  suffices ∀ m n (h : m ≤ n), (stepMass p (n-m) x y) =
      referenceWalkTransitionProbability p m n h x y by
    have h := this 0 l (Nat.zero_le _)
    rw [Nat.sub_zero] at h
    exact congrArg ENNReal.toReal h
  intro m n h
  unfold stepMass referenceWalkTransitionProbability
  refine tsum_congr fun a => ?_
  rw [pathPosition_endpoint m n h]

@[expose] noncomputable def marked (p : PMF (LatticeSite d)) (x : LatticeSite d) (l k : ℕ)
    (t : ℕ → ℕ) (z : ℕ → LatticeSite d) (y : LatticeSite d) :=
  ∑' a : PathIncrements d l,
    if (∀ j < k, x + incrementPrefixSum a (t (j+1)) = z (j+1)) ∧ x + ∑ i, a i = y
      then referencePathProbability p a else 0

theorem split_mark (p : PMF (LatticeSite d)) (x : LatticeSite d) (r s k : ℕ)
    (t : ℕ → ℕ) (z : ℕ → LatticeSite d) (y : LatticeSite d)
    (hr : t (k+1) = r) (ht : ∀ j < k, t (j+1) ≤ r) :
    marked p x (r+s) (k+1) t z y =
      marked p x r k t z (z (k+1)) * stepMass p s (z (k+1)) y := by
  unfold marked stepMass
  rw [tsum_increment_append, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  have hh : (∀ j < k+1, x + incrementPrefixSum (Fin.append a b) (t (j+1)) = z (j+1)) ↔
      (∀ j < k, x + incrementPrefixSum a (t (j+1)) = z (j+1)) ∧
      x + ∑ i, a i = z (k+1) := by
    rw [Nat.forall_lt_succ_right, hr, incrementPrefixSum_append_left a b le_rfl, incrementPrefixSum_length]
    exact and_congr_left' (forall_congr' fun j => forall_congr' fun hj => by rw [incrementPrefixSum_append_left a b (ht j hj)])
  simp only [hh, incrementEndpoint_append, referencePathProbability_append]
  by_cases he : x + ∑ i, a i = z (k+1)
  · rw [he]
    simp only [and_true, ite_mul, mul_ite, zero_mul, mul_zero, ite_and]
    split_ifs <;> rfl
  · simp [he]

theorem mark_real (p : PMF (LatticeSite d)) (x : LatticeSite d) (k : ℕ)
    (t : ℕ → ℕ) (z : ℕ → LatticeSite d) (ht : ∀ j < k, t j < t (j+1))
    (h0 : t 0 = 0) (hz : z 0 = x) (l : ℕ) (y : LatticeSite d) (hl : t k ≤ l) :
    (marked p x l k t z y).toReal =
      (∏ j ∈ Finset.range k, q p (t (j+1) - t j) (z j) (z (j+1))) * q p (l-t k) (z k) y := by
  induction k generalizing l y with
  | zero =>
    simpa [marked,h0,hz,stepMass] using step_real p l x y
  | succ k ih =>
    have he : ∀ j ≤ k, t j ≤ t (k+1) := by
      intro j hj
      exact (strictMonoOn_Iic_of_lt_succ (n := k+1) (fun i hi => ht i (by omega))).monotoneOn
        (show j ∈ Set.Iic (k+1) from by exact Nat.le_succ_of_le hj) (Set.mem_Iic.mpr le_rfl) (by omega)
    have hs := split_mark p x (t (k+1)) (l - t (k+1)) k t z y rfl (fun j hj => he (j+1) hj)
    rw [Nat.add_sub_of_le hl] at hs
    rw [hs, ENNReal.toReal_mul, step_real, ih (fun j hj => ht j (by omega)) _ _ (he k le_rfl), Finset.prod_range_succ]

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
