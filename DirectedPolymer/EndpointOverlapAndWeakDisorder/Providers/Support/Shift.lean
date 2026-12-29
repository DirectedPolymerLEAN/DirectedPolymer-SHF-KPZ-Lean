module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.Averages
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofA1
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Ratio
public import DirectedPolymer.FreeEnergy
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open PredictiveOverlapAndSecondMoments

theorem endpoint_bounds_ae {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) :
    let I : ℕ → Ω → ℝ := fun n η =>
      let w := gibbsFactor β (fun j => ω j η)
      if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
        predictiveEndpointOverlap p w 0 (n + 1) (Nat.zero_lt_succ n) x h
      else 0
    let R : ℕ → Ω → ℝ := fun n η =>
      let w := gibbsFactor β (fun j => ω j η)
      if h : pointToPlanePartitionFunction p w 0 (n + 1) (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p w 0 (n + 1) (Nat.zero_le _) x h
          (n + 1) (n + 1) (Nat.zero_le _) le_rfl le_rfl
      else 0
    ∀ᵐ η ∂P,
      (∀ n, 0 ≤ I n η ∧ I n η ≤ 1) ∧
      (0 < liminf (fun N : ℕ => (∑ n ∈ Finset.range N, I n η) / (N : ℝ)) atTop ↔
       0 < liminf (fun N : ℕ => (∑ n ∈ Finset.range N, R n η) / (N : ℝ)) atTop) := by
  intro I R
  filter_upwards [(normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
    p ν β hExp hAbs P ω hl hi).1] with η hη
  let w := gibbsFactor β (fun j => ω j η)
  have hf (n : ℕ) : pointToPlanePartitionFunction p w 0 n (Nat.zero_le _) x ≠ ∞ :=
    (WposFinite p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le n) x).2.mp (hη x n).2.ne
  have hI (n) : 0 ≤ I n η ∧ I n η ≤ 1 := by
    have h := (DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds
      p w 0 (n+1) (Nat.zero_lt_succ _) x (hf n)).2.2.2
    change 0 ≤ (if f : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (n+1) (Nat.zero_lt_succ _) x f else 0) ∧ _
    have he : I n η = predictiveEndpointOverlap p w 0 (n+1) (Nat.zero_lt_succ _) x (hf n) :=
      dite_eq_left (hf n)
    rw [dite_eq_left (hf n),he]
    exact ⟨h.1.le,h.2⟩
  have hR (n) : 0 ≤ R n η ∧ R n η ≤ 1 := by
    have he : R n η = expectedIntervalOverlap p w 0 (n+1) (Nat.zero_le _) x
        (hf (n+1)) (n+1) (n+1) (Nat.zero_le _) le_rfl le_rfl := dite_eq_left (hf (n+1))
    rw [he]
    exact (conditionalOverlap_and_expectedIntervalOverlap_bounds p w 0 (n+1) (Nat.zero_le _)
      x (hf (n+1)) (n+1) (n+1) (Nat.zero_le _) le_rfl le_rfl).2
  let q := ∑' z : LatticeSite d, (p z).toReal ^ 2
  have H (n : ℕ) := predictiveEndpointOverlap_comparison_with_endpointOverlap
    p w 0 n (Nat.zero_le _) x (hf n)
  refine ⟨hI, pos_liminf_endpoints_iff (fun n => I n η) (fun n => R n η) q
    (H 0).1 hI hR ?_⟩
  intro n
  have h := hf (n+1)
  unfold w at h
  simp only [I,R,dite_eq_left h]
  exact (H (n+1)).2

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
