module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitOverlap
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
public section

/-- The real function to integrate. No polymer probability is used when the
partition function is infinite. The finiteness event below holds for all t. -/
@[expose] noncomputable def fullOverlap {d : ℕ+} (p : PMF (LatticeSite d))
    (x : LatticeSite d) (N : ℕ+) (t : ℝ) (z : ℕ+ × LatticeSite d → ℝ) :=
  let w := gibbsFactor t z
  if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
    expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
      1 N (Nat.zero_le _) N.property le_rfl
  else 0

/-- Each sum of squared visit probabilities is bounded by one. This bound
allows integration over the disorder for the finitely many arrival times
and gives continuity of each integral by dominated convergence. -/
theorem overlap_integrals {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (x : LatticeSite d) (N : ℕ+)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : AEMeasurable (fun η j => ω j η) P)
    (hf : ∀ᵐ η ∂P, ∀ t, partition p x N t (fun j => ω j η) ≠ ∞) :
    (∀ t, Integrable (fun η => fullOverlap p x N t (fun j => ω j η)) P) ∧
    Continuous (fun t => ∫ η, fullOverlap p x N t (fun j => ω j η) ∂P) ∧
    ∀ t, (∫ η, fullOverlap p x N t (fun j => ω j η) ∂P) =
      (∑ i : Fin ((N : ℕ) - 0), ∫ η, (∑' y, (visit p x N t i y (fun j => ω j η))^2) ∂P) /
        (N : ℝ) := by
  let z : Ω → (ℕ+ × LatticeSite d → ℝ) := fun η j => ω j η
  let g : Fin ((N : ℕ) - 0) → ℝ → Ω → ℝ := fun i t η =>
    ∑' y, (visit p x N t i y (z η))^2
  have hmeas (i t) : AEStronglyMeasurable (g i t) P := by
    have hm' : Measurable (fun w => ∑' y, (visit p x N t i y w)^2) :=
      Measurable.tsum fun y => (meas_visit p x N t i y).pow_const 2
    exact (hm'.comp_aemeasurable hm).aestronglyMeasurable
  have hb (i t) : ∀ᵐ η ∂P, ‖g i t η‖ ≤ 1 := by
    refine Eventually.of_forall fun η => ?_
    have h : g i t η ∈ Set.Icc (0:ℝ) 1 := square_bounds p x N t (z η) i
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hi (i t) : Integrable (g i t) P := Integrable.of_bound (hmeas i t) 1 (hb i t)
  have hc (i) : Continuous (fun t => ∫ η, g i t η ∂P) :=
    continuous_of_dominated (F := g i) (bound := fun _ => 1)
      (hmeas i) (hb i) (integrable_const 1)
      (hf.mono fun η hη => continuous_square_sum p x N (z η) hη i)
  have heq (t : ℝ) : (fun η => fullOverlap p x N t (z η)) =ᵐ[P]
      fun η => (∑ i, g i t η) / (N : ℝ) := by
    filter_upwards [hf] with η hη
    have h : pointToPlanePartitionFunction p (gibbsFactor t (z η))
        0 N (Nat.zero_le _) x ≠ ∞ := hη t
    simp only [fullOverlap, dite_eq_left h]
    exact overlap_eq p x N (z η) t h
  have havg (t : ℝ) : (∫ η, fullOverlap p x N t (z η) ∂P) =
      (∑ i, ∫ η, g i t η ∂P) / (N : ℝ) := by
    rw [integral_congr_ae (heq t), integral_div,
      integral_finsetSum _ (f := fun i => g i t) (fun i _ => hi i t)]
  refine ⟨fun t => ?_, ?_, havg⟩
  · exact ((integrable_finsetSum _ (f := fun i => g i t) (fun i _ => hi i t)).div_const
      (N : ℝ)).congr (heq t).symm
  · change Continuous (fun t => ∫ η, fullOverlap p x N t (z η) ∂P)
    simp_rw [havg]
    exact (continuous_finsetSum _ fun i _ => hc i).div_const _

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
