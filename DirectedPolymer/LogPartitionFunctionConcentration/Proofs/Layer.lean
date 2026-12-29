/-
Adapted from google-deepmind/formal-papers, commit
91adefe6461210c45db016e24d90cbff62062886,
PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean.
Apache-2.0; see docs/verification/free-energy-v2-reuse/ for the license and
source record. Mathematical argument: Liu–Watbled (2009).
Changes: split into four modules; internal local namespace; expose proof
helpers across those modules; retain the smaller opposite-parameter theorem.
Further adaptation for the full interval uses the existing negative moment
comparison with a new independent-copy calculation.
-/
module

public import DirectedPolymer.FreeEnergy.Proofs.Concentration.SingleSlice
public import DirectedPolymer.LogPartitionFunctionConcentration.Proofs.Symmetrization
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
open DirectedPolymer.Internal.FreeEnergy.Concentration
@[expose] public section

/-- Expression for the coefficient using the two exponential moments. -/
noncomputable abbrev layerCoefficient (ν : Measure ℝ) (β δ : ℝ) : ℝ :=
  ((∫ r, Real.exp (β * r) ∂ν) ^ δ * (∫ r, Real.exp ((-δ * β) * r) ∂ν) - 1) / δ ^ 2

lemma centered_layer_le {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (sites : Finset V) {p : V → ℝ} (hp_nn : ∀ v ∈ sites, 0 ≤ p v) (hp_sum : ∑ v ∈ sites, p v = 1)
    (t : ℝ) (ht : |t| ≤ δ) :
    Integrable (fun ξ : V → ℝ ↦
      Real.exp (t * (sliceLogSumExp sites p β ξ - ∫ ξ', sliceLogSumExp sites p β ξ' ∂(sliceLaw V ν))))
      (sliceLaw V ν) ∧
    ∫ ξ, Real.exp (t * (sliceLogSumExp sites p β ξ -
      ∫ ξ', sliceLogSumExp sites p β ξ' ∂(sliceLaw V ν))) ∂(sliceLaw V ν) ≤
      Real.exp (layerCoefficient ν β δ * t ^ 2) := by
  let F := sliceLogSumExp sites p β
  let P := sliceLaw V ν
  have hi : Integrable F P :=
    (integrable_and_abs_integral_sliceLogSumExp habs_int hνβ sites hp_nn hp_sum).1
  let Z : (V → ℝ) → ℝ := fun ξ ↦ ∑ v ∈ sites, p v * Real.exp (β * ξ v)
  let Zneg : (V → ℝ) → ℝ := fun ξ ↦ ∑ v ∈ sites, p v * Real.exp ((-δ * β) * ξ v)
  obtain ⟨hZ_int, hZ_eq⟩ := integrable_and_integral_sum_sliceLaw hνβ sites hp_sum
  obtain ⟨hZneg_int, hZneg_eq⟩ := integrable_and_integral_sum_sliceLaw hνneg sites hp_sum
  have hZpos (ξ) : 0 < Z ξ := sum_mul_exp_pos sites hp_nn hp_sum fun v ↦ β * ξ v
  have hpEq : (fun ξ => Real.exp (δ * F ξ)) = (fun x : ℝ => x ^ δ) ∘ Z := by
    funext ξ
    change Real.exp (δ * Real.log (Z ξ)) = (Z ξ) ^ δ
    rw [Real.rpow_def_of_pos (hZpos ξ), mul_comm]
  have hp : Integrable (fun ξ => Real.exp (δ * F ξ)) P := by
    refine ((integrable_const 1).add hZ_int).mono' (by fun_prop) (Eventually.of_forall ?_)
    intro ξ
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (congrFun hpEq ξ).trans_le (rpow_le_one_add (hZpos ξ).le hδ0.le hδ1)
  have hne (ξ) : Real.exp (-δ * F ξ) ≤ Zneg ξ := by
    have hlow : ∑ v ∈ sites, p v * (β * ξ v) ≤ sliceLogSumExp sites p β ξ :=
      (log_sum_exp_bounds sites hp_nn hp_sum fun v ↦ β * ξ v).1
    have hnegV : -(δ * sliceLogSumExp sites p β ξ) ≤ ∑ v ∈ sites, p v * ((-δ * β) * ξ v) := by
      have hmul := mul_le_mul_of_nonpos_left hlow (show -δ ≤ 0 by linarith)
      rw [Finset.mul_sum] at hmul
      refine (show -(δ * sliceLogSumExp sites p β ξ) = (-δ) * sliceLogSumExp sites p β ξ by ring).trans_le
        (hmul.trans_eq (Finset.sum_congr rfl fun v _ ↦ by ring))
    have hjen : Real.exp (-(δ * sliceLogSumExp sites p β ξ)) ≤ Zneg ξ :=
      (Real.exp_le_exp.mpr hnegV).trans (by
        simpa [Zneg, smul_eq_mul] using
          convexOn_exp.map_sum_le hp_nn hp_sum (fun v _ ↦ Set.mem_univ ((-δ * β) * ξ v)))
    rw [neg_mul]
    exact hjen
  have hn : Integrable (fun ξ => Real.exp (-δ * F ξ)) P := by
    refine hZneg_int.mono' (by fun_prop) (Eventually.of_forall ?_)
    intro ξ
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hne ξ
  apply centered_exp_le F hi hδ0 hp hn _ t ht
  apply mul_le_mul _ ((integral_mono hn hZneg_int hne).trans_eq hZneg_eq)
    (integral_nonneg fun _ => Real.exp_nonneg _) (by positivity)
  rw [hpEq, ← hZ_eq]
  exact (Real.concaveOn_rpow hδ0.le hδ1).le_map_integral
    (Real.continuous_rpow_const hδ0.le).continuousOn isClosed_Ici
    (Eventually.of_forall fun ξ => (hZpos ξ).le) hZ_int (hpEq ▸ hp)

end
end DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
