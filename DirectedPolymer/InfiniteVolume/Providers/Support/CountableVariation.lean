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
public import Mathlib.Analysis.Normed.Group.Tannery
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open GibbsOverlap

/-- The full sum of absolute differences equals twice the deficit of the common
mass. The minimum is dominated by the limiting law, including for infinite support. -/
lemma variation_identity {α : Type*} (p q : PMF α) :
    (∑' i, ENNReal.ofReal |(p i).toReal - (q i).toReal|) =
      ENNReal.ofReal (2 - 2 * ∑' i, min (p i).toReal (q i).toReal) := by
  have hs : Summable fun i => min (p i).toReal (q i).toReal :=
    Summable.of_nonneg_of_le (fun _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ => min_le_right _ _) (pmf_real_summable q)
  have he (a b : ℝ) : |a-b| = (a+b) - 2*min a b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _)
    ((pmf_real_summable p).sub (pmf_real_summable q)).abs]
  simp_rw [he]
  rw [Summable.tsum_sub ((pmf_real_summable p).add (pmf_real_summable q)) (hs.mul_left 2),
    Summable.tsum_add (pmf_real_summable p) (pmf_real_summable q), tsum_mul_left,
    pmf_real_sum p, pmf_real_sum q, one_add_one_eq_two]

lemma variation_tendsto {α ι : Type*} {l : Filter ι} (p : ι → PMF α) (q : PMF α)
    (h : ∀ a, Tendsto (fun n => p n a) l (𝓝 (q a))) :
    Tendsto (fun n => ∑' i, ENNReal.ofReal |(p n i).toReal - (q i).toReal|) l (𝓝 0) := by
  have hm : Tendsto (fun n => ∑' i, min (p n i).toReal (q i).toReal) l (𝓝 1) := by
    have hh (a : α) :
        Tendsto (fun n => min (p n a).toReal (q a).toReal) l (𝓝 (q a).toReal) := by
      simpa only [min_self, Function.comp_apply] using
        (((ENNReal.tendsto_toReal (q.apply_ne_top a)).comp (h a)).min
          (tendsto_const_nhds (x := (q a).toReal)))
    have hb : ∀ᶠ n in l, ∀ a, ‖min (p n a).toReal (q a).toReal‖ ≤ (q a).toReal := by
      refine Eventually.of_forall fun n a => ?_
      rw [Real.norm_of_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      exact min_le_right _ _
    have ht := tendsto_tsum_of_dominated_convergence (pmf_real_summable q) hh hb
    rwa [pmf_real_sum q] at ht
  simp_rw [variation_identity]
  have ht : Tendsto (fun n => 2 - 2 * (∑' i, min (p n i).toReal (q i).toReal)) l (𝓝 (2-2*1)) :=
    tendsto_const_nhds.sub (hm.const_mul 2)
  simpa using (ENNReal.tendsto_ofReal ht)

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
