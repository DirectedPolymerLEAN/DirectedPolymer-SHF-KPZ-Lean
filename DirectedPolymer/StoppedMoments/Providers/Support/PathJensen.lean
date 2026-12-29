module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.PolymerComparisons.Providers.Support.RatioJensen
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

open PolymerComparisons.Proofs

lemma path_jensen {ι : Type*} (q Z : ι → ℝ≥0∞) (hq : (∑' i, q i) = 1)
    (hZ : ∀ i, 0 < Z i) (hfin : ∀ i, Z i ≠ ∞)
    (hpos : 0 < ∑' i, q i * Z i) (hS : (∑' i, q i * Z i) ≠ ∞)
    (r : ℝ) (hr : 1 ≤ r) :
    (∑' i, q i * Z i)^r ≤ ∑' i, q i * Z i^r := by
  by_cases hU : (∑' i, q i * Z i^r) = ∞
  · rw [hU]; exact le_top
  have hs : HasSum (fun i => (q i).toReal * (Z i).toReal) (∑' i, q i * Z i).toReal := by
    simpa only [ENNReal.toReal_mul] using ratio_sum_toReal (q := fun i => q i * Z i) hS
  have hu : HasSum (fun i => (q i).toReal * ((Z i).toReal)^r)
      (∑' i, q i * Z i^r).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow] using
      ratio_sum_toReal (q := fun i => q i * Z i^r) hU
  apply (ENNReal.toReal_le_toReal (ENNReal.rpow_lt_top_of_nonneg (by linarith) hS).ne hU).mp
  rw [← ENNReal.toReal_rpow]
  exact ratio_jensen (Y := fun i => (Z i).toReal) (f := fun w => w^r)
    hq (fun i => ENNReal.toReal_pos (hZ i).ne' (hfin i)) (ENNReal.toReal_pos hpos.ne' hS)
    hs ((convexOn_rpow hr).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) hu

lemma site_rpow_finite (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    (r : ℝ) (hr : 1 ≤ r)
    (er : Integrable (fun y : ℝ => Real.exp (r * β * y)) ν) :
    (∫⁻ y, ENNReal.ofReal (normalizedDisorderWeight ν β e y).val ^ r ∂ν) < ∞ := by
  have eq (y : ℝ) : ENNReal.ofReal (normalizedDisorderWeight ν β e y).val ^ r =
      ENNReal.ofReal (Real.exp (r * β * y) * Real.exp (-r * cgf id ν β)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (normalizedDisorderWeight ν β e y).property.le
      (by linarith)]
    simp only [normalizedDisorderWeight, ← Real.exp_mul, ← Real.exp_add]
    ring_nf
  simp_rw [eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (er.mul_const _) (ae_of_all ν fun y => by positivity)]
  exact ENNReal.ofReal_lt_top

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
