module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.PairJensen
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.GaussianInterval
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

theorem overlapFromPaths {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (x : LatticeSite d) (N : ℕ+)
    (hf : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞)
    (a : ℝ) (ha : 0 ≤ a) :
    let R := expectedIntervalOverlap p w 0 N (Nat.zero_le _) x hf 1 N
      (Nat.zero_le _) N.property le_rfl
    let U := fun t : ℝ => (polymerPairExpectation p w 0 N N (Nat.zero_le _)
      (Nat.zero_le _) x x hf hf (fun s s' => ENNReal.ofReal
        (Real.exp (t * (pathCollisionLocalTime N s s' : ℝ))))).toReal
    Real.exp (a * (N : ℝ) * R) ≤ U a ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 → U (θ * a) ≤ (U a) ^ θ := by
  intro R U
  let q := polymerMeasure p w 0 N (Nat.zero_le _) x hf
  let F (u : PathIncrements d N × PathIncrements d N) := (pathCollisionLocalTime N u.1 u.2 : ℝ)
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.property
  have hF (i) : 0 ≤ F i ∧ F i ≤ (N : ℝ) := by
    unfold F
    exact ⟨by positivity, by exact_mod_cast countLe N i.1 i.2⟩
  have e : R = ∑' s, ∑' t, (q s).toReal * (q t).toReal * (F (s,t) / (N : ℝ)) := by
    unfold R
    refine (expectedIntervalOverlap_eq_two_independent_polymer_paths p w 0 N (Nat.zero_le _) x hf 1 N (Nat.zero_le _) N.property le_rfl).trans ?_
    apply tsum_congr
    intro s
    apply tsum_congr
    intro t
    congr 1
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    congr 1
    unfold F pathCollisionLocalTime
    push_cast
    let e : Fin N ≃ ↥(Finset.Icc 1 (N:ℕ)) :=
      ⟨fun i => ⟨i.val+1, Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩⟩,
        fun i => ⟨i.val-1, by have h := Finset.mem_Icc.mp i.property; omega⟩,
        fun i => Fin.ext (by simp), fun i => Subtype.ext (by
          have h := Finset.mem_Icc.mp i.property; change i.val-1+1=i.val; omega)⟩
    symm
    apply Fintype.sum_equiv e
    intro j
    simp only [e, Equiv.coe_fn_mk, pathPosition_eq_incrementPrefixSum, Nat.sub_zero, zero_add,
      add_right_inj]
  rw [e]
  exact pairJensen q F N hN hF a ha

variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)

omit [IsProbabilityMeasure ν] in
include hl in
theorem fullIntegrable (x : LatticeSite d) (N : ℕ+) :
    let w := fun η => gibbsFactor β (fun j => ω j η)
    Integrable (fun η => if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0) P := by
  intro w
  exact OverlapAndLayerRemoval.Proofs.integrable_interval_overlap p P w
    (fun j => (aemeasurable_const.mul (hl j).aemeasurable_fst).exp)
      0 N (Nat.zero_le _) x 1 N (Nat.zero_le _) N.property le_rfl

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
