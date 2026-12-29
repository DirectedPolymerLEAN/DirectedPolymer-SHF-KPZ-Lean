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
public import DirectedPolymer.Donsker.Providers.Support.Existence
public import DirectedPolymer.Donsker.Providers.Support.Unique
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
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
variable {d : ℕ+}
theorem brownianExists (p : PMF (LatticeSite d))
    (h : ∀ i : Coord d, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure) :
    ∃ μ : ProbabilityMeasure (Paths d), IsBrownianMotionLaw (referenceWalkCovariance p h) μ := by
  have mem (n : ℕ) : pathLaw p n ∈ closure (Set.range (pathLaw p)) :=
    subset_closure (Set.mem_range_self n)
  obtain ⟨μ,_,m,hm,hμ⟩ := (pathCompact p h).tendsto_subseq mem
  exact ⟨μ,limitBrownian h hm.tendsto_atTop hμ⟩

theorem pathLimit (p : PMF (LatticeSite d))
    (h : ∀ i : Coord d, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
    (μ : ProbabilityMeasure (Paths d)) (hμ : IsBrownianMotionLaw (referenceWalkCovariance p h) μ) :
    TendstoInDistribution (path p) atTop id (fun _ => Walk p) (μ : Measure (Paths d)) := by
  have hc := pathCompact p h
  have mem (n : ℕ) : pathLaw p n ∈ closure (Set.range (pathLaw p)) :=
    subset_closure (Set.mem_range_self n)
  have ht : Tendsto (pathLaw p) atTop (𝓝 μ) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ν,_,k,hk,hν⟩ := hc.tendsto_subseq (fun i => mem (ns i))
    have hn : IsBrownianMotionLaw (referenceWalkCovariance p h) ν :=
      limitBrownian (m := ns ∘ k) h (hns.comp hk.tendsto_atTop) hν
    obtain rfl := pathUnique hn hμ
    exact ⟨k,hν⟩
  refine ⟨fun n => (DirectedPolymer.Internal.InvariancePrinciple.Proofs.path_measurable
    (mean p) (fun k => Real.sqrt k) n).aemeasurable, measurable_id.aemeasurable, ?_⟩
  rw! [Measure.map_id]
  exact ht
end

end
end DirectedPolymer.Internal.Donsker.Proofs
