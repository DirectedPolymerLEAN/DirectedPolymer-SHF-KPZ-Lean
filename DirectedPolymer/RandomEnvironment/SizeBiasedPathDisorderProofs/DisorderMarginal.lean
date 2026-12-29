module

public import DirectedPolymer.RandomEnvironment.SizeBiasedPathDisorderMeasure
import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
Integrating out the reference walk gives the size-biased disorder measure.
We adapt the projection argument from the Path Overlap finite-walk proof to
countably many finite paths and use the library's normalized path product.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedPathDisorder.Proofs
public section

theorem sizeBiasedPathDisorderMeasure_map_snd : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (hMeas : ∀ j, m < j.1.val → j.1.val ≤ N → AEMeasurable (ω j) P),
  Measure.map Prod.snd (sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x) =
    sizeBiasedDisorderMeasure p ν β hExp P ω m N hmN x
) := by
  intro d Ω _ p ν _ β hExp P ω m N hmN x hMeas
  let D (a : PathIncrements d (N - m)) (η : Ω) :=
    unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp (fun j => ω j η))
      m N hmN x a
  have hD (a : PathIncrements d (N - m)) : AEMeasurable (D a) P := by
    unfold D unnormalizedPolymerWeight
    apply AEMeasurable.mul aemeasurable_const
    simp_rw [normalized_pathWeight_eq_prod]
    apply Finset.aemeasurable_fun_prod
    intro j _
    apply (normalized_weight_measurable ν β hExp).comp_aemeasurable
    apply hMeas
    · change m < m + j.val + 1
      omega
    · change m + j.val + 1 ≤ N
      omega
  have hproj (a : PathIncrements d (N - m)) :
      Measure.map Prod.snd (Measure.map (fun η : Ω => (a, η))
        (P.withDensity (D a))) = P.withDensity (D a) := by
    have hinsert : Measurable (fun η : Ω => (a, η)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_map measurable_snd hinsert]
    exact Measure.map_id
  change Measure.map Prod.snd (Measure.sum fun a =>
    Measure.map (fun η : Ω => (a, η)) (P.withDensity (D a))) = _
  rw [Measure.map_sum measurable_snd.aemeasurable]
  simp_rw [hproj]
  apply Measure.ext
  intro A hA
  rw [Measure.sum_apply _ hA, sizeBiasedDisorderMeasure, withDensity_apply _ hA]
  simp_rw [withDensity_apply _ hA, normalized_pointToPlane_eq,
    pointToPlanePartitionFunction_eq_tsum]
  exact (lintegral_tsum (fun a => (hD a).restrict)).symm

end
end DirectedPolymer.Internal.SizeBiasedPathDisorder.Proofs
