module

public import DirectedPolymer.RandomEnvironment.SizeBiasedPathDisorderMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedPathDisorder.Proofs
public section

/-- Integrating out the disorder gives the reference walk law, so the joint measure
is a probability. This finite-horizon formulation is motivated by Junk and Lacoin,
arXiv:2502.04113v2, §3.3. The projection argument extends the Path Overlap proof
to countably many paths with arbitrary increment law. -/
theorem sizeBiasedPathDisorderMeasure_spec : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
  let J : Measure (PathIncrements d (N - m) × Ω) :=
    sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  IsProbabilityMeasure J ∧
    Measure.map Prod.fst J =
      Measure.pi (fun _ : Fin (N - m) => p.toMeasure)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m N hmN x J
  -- As in SizeBiasedDisorder.Proofs.partitionFunction_properties, choose measurable
  -- versions simultaneously on the countable set of time and site coordinates.
  let f (j : ℕ+ × LatticeSite d) := (hLaw j).aemeasurable_fst.mk (ω j)
  have heq (j : ℕ+ × LatticeSite d) : ω j =ᵐ[P] f j :=
    (hLaw j).aemeasurable_fst.ae_eq_mk
  have hMeas (j : ℕ+ × LatticeSite d) : Measurable (f j) :=
    (hLaw j).aemeasurable_fst.measurable_mk
  have hI : iIndepFun f P := (iIndepFun_congr heq).mp hIndep
  have hL (j : ℕ+ × LatticeSite d) : IdentDistrib (f j) id P ν :=
    ((IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (heq j)).symm).trans (hLaw j)
  have hcommon : ∀ᵐ η ∂P, ∀ j, ω j η = f j η := ae_all_iff.mpr heq
  have hmass (a : PathIncrements d (N - m)) :
      (∫⁻ η, unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp
        (fun j => ω j η)) m N hmN x a ∂P) = referencePathProbability p a := by
    refine Eq.trans ?_ (normalized_polymerWeight_lintegral p ν β hExp P f
      hMeas hI hL m N hmN x a)
    apply lintegral_congr_ae
    filter_upwards [hcommon] with η hη
    exact congrArg (fun g => unnormalizedPolymerWeight p
      (normalizedGibbsFactor ν β hExp g) m N hmN x a) (funext hη)
  -- For each fixed path, projection onto the path coordinate gives a point mass.
  have hpath : Measure.map Prod.fst J =
      Measure.pi (fun _ : Fin (N - m) => p.toMeasure) := by
    unfold J sizeBiasedPathDisorderMeasure
    rw [Measure.map_sum measurable_fst.aemeasurable,
      ← Measure.sum_smul_dirac (Measure.pi (fun _ : Fin (N - m) => p.toMeasure))]
    apply congrArg Measure.sum
    funext a
    have hinc : Measurable (fun η : Ω => (a, η)) := measurable_const.prodMk measurable_id
    rw [Measure.map_map measurable_fst hinc]
    change Measure.map (fun _ : Ω => a) (P.withDensity _) = _
    rw [Measure.map_const, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      hmass a, Measure.pi_singleton]
    simp only [referencePathProbability, PMF.toMeasure_apply_singleton, measurableSet_singleton]
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp ?_, hpath⟩
  rw [hpath]
  infer_instance

end
end DirectedPolymer.Internal.SizeBiasedPathDisorder.Proofs
