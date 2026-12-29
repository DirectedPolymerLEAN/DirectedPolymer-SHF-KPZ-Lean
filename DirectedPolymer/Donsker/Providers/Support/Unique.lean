module

public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance

public import DirectedPolymer.Donsker.ReferenceWalkCovariance
public import DirectedPolymer.Donsker.IsBrownianMotionLaw
public import DirectedPolymer.Donsker.Providers.Support.FDD
public import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u v w
namespace DirectedPolymer.Internal.Donsker.Proofs
public section

open DirectedPolymer.Internal.Donsker.WalkLimits
noncomputable section
variable {d : ℕ+} {M : Matrix (Coord d) (Coord d) ℝ}
theorem pathUnique {μ ν : ProbabilityMeasure (Paths d)}
    (hμ : IsBrownianMotionLaw M μ) (hν : IsBrownianMotionLaw M ν) : μ = ν := by
  let ev (y : Paths d) (t : Time) := y t
  have hm : Measurable ev := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  let P (I : Finset Time) := ((μ : Measure (Paths d)).map ev).map I.restrict
  have (I : Finset Time) : IsFiniteMeasure (P I) := by unfold P; infer_instance
  have he : (μ : Measure (Paths d)).map ev = (ν : Measure (Paths d)).map ev := by
    apply IsProjectiveLimit.unique (P := P) (fun _ => rfl)
    intro I
    let t (i : I) := i.val
    let g (z : EuclideanSpace ℝ (I × Coord d)) (i : I) (j : Coord d) := z (i,j)
    have hg : Measurable g := by unfold g; fun_prop
    have eq := congrArg (Measure.map g) ((fdd hν t).2.trans (fdd hμ t).2.symm)
    rw [Measure.map_map hg (observe_cont t).measurable, Measure.map_map hg
      (observe_cont t).measurable] at eq
    unfold P
    rw [Measure.map_map I.measurable_restrict hm, Measure.map_map I.measurable_restrict hm]
    exact eq
  have hc : (ContinuousMap.measurableSpace : MeasurableSpace (Paths d)) =
      MeasurableSpace.comap ev MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    unfold MeasurableSpace.pi
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap ev MeasurableSpace.pi] S := hc ▸ hS
  obtain ⟨T,hT,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS'
  rw [← Measure.map_apply hm hT, ← Measure.map_apply hm hT, he]
end

end
end DirectedPolymer.Internal.Donsker.Proofs
