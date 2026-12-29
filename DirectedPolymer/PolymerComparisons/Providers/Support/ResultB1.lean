module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartLaw
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem B1 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let μ := normalizedPointToPlanePartitionFunctionLaw p ν β hExp (n - m)
  μ = P.map (fun ζ => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) m n hmn x).toReal) ∧
  IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, 0 < w) ∧
  Integrable (id : ℝ → ℝ) μ ∧ (∫ w, w ∂μ) = 1
) := by
  intro d p ν hν β e Ω mΩ P hP ω hi hl m n hmn x μ
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let U (η : ℕ+ × LatticeSite d → ℝ) :=
    normalizedPointToPlanePartitionFunction p ν β e η 0 (n-m) (Nat.zero_le _) 0
  obtain ⟨hlQ, hiQ⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  have hm : Measurable U ∧ (∫⁻ η, U η ∂Q) = 1 ∧ ∀ᵐ η ∂Q, U η ≠ ∞ :=
    normalizedPointToPlanePartitionFunction_first_moment p ν β e Q
      (fun j η => η j) (fun i => measurable_pi_apply i) hiQ hlQ 0 (n-m) (Nat.zero_le _) 0
  have hr := hm.1.ennreal_toReal
  change Q.map (fun η => (U η).toReal) = _ ∧ _
  constructor
  · have dist := StrongDisorderGap.Proofs.restart_plane_time_law p ν β e P ω hi hl m (n-m) x
    simpa only [Function.comp_def, Nat.add_sub_of_le hmn] using
      (dist.comp ENNReal.measurable_toReal).map_eq.symm
  refine ⟨(Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr (inferInstanceAs (IsProbabilityMeasure Q)), ?_, ?_, ?_⟩
  · apply (ae_map_iff hr.aemeasurable (measurableSet_lt measurable_const measurable_id)).mpr
    filter_upwards [hm.2.2] with η hη
    apply ENNReal.toReal_pos _ hη
    dsimp only [U]
    rw [normalized_pointToPlane_eq]
    exact (pointToPlanePartitionFunction_pos _ _ _ _ _ _).ne'
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable hr.aemeasurable).mpr
      (integrable_toReal_of_lintegral_ne_top hm.1.aemeasurable
        (hm.2.1.trans_lt ENNReal.one_lt_top).ne)
  · change (∫ w, id w ∂(Q.map (fun η => (U η).toReal))) = 1
    rw [integral_map hr.aemeasurable measurable_id.aestronglyMeasurable]
    simp only [id_eq]
    rw [
      integral_toReal hm.1.aemeasurable (hm.2.2.mono fun _ h => lt_top_iff_ne_top.mpr h), hm.2.1, ENNReal.toReal_one]

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
