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
public import DirectedPolymer.Donsker.Providers.Support.Projected
public import DirectedPolymer.Donsker.Providers.Support.IndepLimit
public import DirectedPolymer.Donsker.Providers.Support.ResultA3
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import DirectedPolymer.InvariancePrinciple.Providers.Support.Interpolation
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
open DirectedPolymer.Internal.Donsker.Scalar
noncomputable section
variable {d : ℕ+}
@[expose] def pathLaw (p : PMF (LatticeSite d)) (n : ℕ) : ProbabilityMeasure (Paths d) :=
  ⟨(Walk p).map (path p n), (Measure.isProbabilityMeasure_map_iff
    (DirectedPolymer.Internal.InvariancePrinciple.Proofs.path_measurable
      (mean p) (fun k => Real.sqrt k) n).aemeasurable).mpr inferInstance⟩

theorem pathCompact (p : PMF (LatticeSite d))
    (h : ∀ i : Coord d, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure) :
    IsCompact (closure (Set.range (pathLaw p))) := by
  apply isCompact_closure_of_isTightMeasureSet
  have hh := A3 p h
  apply hh.subset
  rintro _ ⟨ν, ⟨n,rfl⟩,rfl⟩
  exact ⟨n,rfl⟩

theorem startsAtZero {p : PMF (LatticeSite d)} {m : ℕ → ℕ} {μ : ProbabilityMeasure (Paths d)}
    (ht : TendstoInDistribution (fun n => path p (m n)) atTop id
      (fun _ => Walk p) (μ : Measure _)) :
    ∀ᵐ y ∂(μ : Measure (Paths d)), y ⟨0,le_rfl,zero_le_one⟩ = 0 := by
  let s : Time := ⟨0,le_rfl,zero_le_one⟩
  let f (y : Paths d) := y s
  have hf : Continuous f := by unfold f; fun_prop
  have he (n : ℕ) (b : Path d) : f (path p n b) = 0 := by
    funext i
    change path p n b s i = (0 : ℝ)
    rw [coord_path]
    by_cases hn : n = 0
    · simp [donskerProcess,hn]
    rw [donskerProcess_apply_eq _ _ _ _ hn]
    simp [s]
  have h0 : TendstoInDistribution (fun _ : ℕ => fun _ : Path d => (0 : Direction d))
      atTop f (fun _ => Walk p) (μ : Measure _) :=
    (ht.continuous_comp hf).congr (fun n => .of_forall (he (m n))) (.of_forall fun _ => rfl)
  have hm : (μ : Measure (Paths d)).map f = Measure.dirac (0 : Direction d) := by
    let ν : ProbabilityMeasure (Direction d) :=
      ⟨(Walk p).map (fun _ => (0 : Direction d)),
        (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).mpr inferInstance⟩
    have hh : Tendsto (fun _ : ℕ => ν) atTop (𝓝 ν) := tendsto_const_nhds
    have eq := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h0.tendsto hh)
    change (μ : Measure (Paths d)).map f = (Walk p).map (fun _ => (0 : Direction d)) at eq
    simpa only [Measure.map_const, measure_univ, one_smul] using eq
  change ∀ᵐ y ∂(μ : Measure (Paths d)), f y = 0
  rw [← ae_map_iff hf.measurable.aemeasurable (p := fun x => x = 0) (measurableSet_singleton _), hm]
  simp

theorem limitBrownian {p : PMF (LatticeSite d)} {m : ℕ → ℕ} {μ : ProbabilityMeasure (Paths d)}
    (h : ∀ i : Coord d, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
    (hm : Tendsto m atTop atTop) (ht : Tendsto (pathLaw p ∘ m) atTop (𝓝 μ)) :
    IsBrownianMotionLaw (referenceWalkCovariance p h) μ := by
  have hd : TendstoInDistribution (fun n => path p (m n)) atTop id
      (fun _ => Walk p) (μ : Measure _) := by
    refine ⟨fun n => (DirectedPolymer.Internal.InvariancePrinciple.Proofs.path_measurable
      (mean p) (fun k => Real.sqrt k) (m n)).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw! [Measure.map_id]
    exact ht
  exact ⟨(A1 p h).1, startsAtZero hd, indep_limit hd hm, incrementLaw h hd hm⟩
end

end
end DirectedPolymer.Internal.Donsker.Proofs
