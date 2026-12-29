module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.Limits
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

/-- Uniformly bounded errors can be unweighted using positivity alone. -/
lemma remove_weight {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℝ≥0∞) (hm : AEMeasurable W P) (hp : ∀ᵐ η ∂P, 0 < W η)
    (D : ℕ → ℕ → Ω → ℝ≥0∞) (hD : ∀ᵐ η ∂P, ∀ n k, D n k η ≤ 2)
    (g : ℕ → ℝ≥0∞) (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ n k, (∫⁻ η, W η * D n k η ∂P) ≤ g k) :
    Tendsto (fun k => ⨆ n, ∫⁻ η, D n k η ∂P) atTop (𝓝 0) := by
  let Z (r : ℕ) (η : Ω) := if hm.mk W η ≤ (r : ℝ≥0∞)⁻¹ then (2 : ℝ≥0∞) else 0
  have hZ (r : ℕ) : Measurable (Z r) :=
    Measurable.ite (measurableSet_le hm.measurable_mk measurable_const)
      measurable_const measurable_const
  have hz : Tendsto (fun r => ∫⁻ η, Z r η ∂P) atTop (𝓝 0) := by
    have hl : ∀ᵐ η ∂P, Tendsto (fun r => Z r η) atTop (𝓝 0) := by
      filter_upwards [hp, hm.ae_eq_mk] with η he eq
      apply tendsto_const_nhds.congr'
      filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (gt_mem_nhds he)] with r hr
      simp only [Z, ← eq, hr.not_ge, ite_false]
    have hb (r : ℕ) : Z r ≤ᵐ[P] fun _ => (2 : ℝ≥0∞) := by
      refine Eventually.of_forall fun η => ?_
      unfold Z
      split <;> simp
    simpa using
      tendsto_lintegral_of_dominated_convergence (μ := P) (F := Z) (f := fun _ => 0)
        (fun _ => 2) hZ hb (by simp) hl
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hhalf := ENNReal.half_pos hε.ne'
  obtain ⟨r,hr,hr0⟩ := ((ENNReal.tendsto_nhds_zero.mp hz _ hhalf).and
    (eventually_gt_atTop 0)).exists
  have hrt : (r : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top r
  have hrp : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr0.ne'
  have hrg : Tendsto (fun k => (r : ℝ≥0∞) * g k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hg (Or.inr hrt)
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hrg _ hhalf] with k hk
  refine iSup_le fun n => ?_
  calc
    _ ≤ ∫⁻ η, Z r η + (r : ℝ≥0∞) * (W η * D n k η) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hD, hm.ae_eq_mk] with η hd eq
      by_cases ht : W η ≤ (r : ℝ≥0∞)⁻¹
      · exact (hd n k).trans ((show (2 : ℝ≥0∞) = Z r η by simp only [Z, ← eq, ht, ite_true]).le.trans
          le_self_add)
      · refine le_trans ?_ le_add_self
        rw [← mul_assoc]
        exact le_mul_of_one_le_left' ((ENNReal.mul_inv_cancel hrp hrt).symm.le.trans
          (mul_le_mul_right (le_of_not_ge ht) _))
    _ ≤ ε / 2 + ε / 2 := by
      rw [lintegral_add_left (hZ r), lintegral_const_mul' _ _ hrt]
      exact add_le_add hr ((mul_le_mul_right (h n k) _).trans hk)
    _ = ε := ENNReal.add_halves ε

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
