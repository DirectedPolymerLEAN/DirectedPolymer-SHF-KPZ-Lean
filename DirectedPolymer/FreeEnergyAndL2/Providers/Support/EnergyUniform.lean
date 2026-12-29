module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.EnergyFiniteVariation
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Moments
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section


/-- The centered log moment generating function controls variation independently
of the horizon. Compactness then upgrades pointwise to uniform convergence. -/
lemma energyUniformConvergence : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
  (x : LatticeSite d)
  (B : ℝ) (hB : 0 ≤ B)
  (hExpB : Integrable (fun r : ℝ => Real.exp (B * r)) ν),
  let I := Set.Icc 0 B
  let e := fun t : I =>
    integrable_exp_mul_of_nonneg_of_le (X := id) hExpB t.property.1 t.property.2
  let F := fun t : I => normalizedFreeEnergy p ν t (e t) hAbs
  let Fₙ := fun (N : ℕ+) (t : I) =>
    normalizedFiniteFreeEnergy p ν t (e t) hAbs P ω hLaw hIndep x N
  let Λ := fun t : I => cgf id ν t
  (∀ N, Continuous (Fₙ N) ∧ Continuous (fun t => Fₙ N t + Λ t)) ∧
  Continuous F ∧ Continuous (fun t => F t + Λ t) ∧
  TendstoUniformly Fₙ F atTop ∧
  TendstoUniformly (fun N t => Fₙ N t + Λ t) (fun t => F t + Λ t) atTop
) := by
  intro d Ω _ p ν _ hAbs P _ ω hLaw hIndep x B hB eB I e F Fn Λ
  have hΛ : Continuous Λ := continuousOn_iff_continuous_domRestrict.mp
    (PredictiveOverlapAndSecondMoments.continuousOn_cgf_zero_endpoint ν B eB)
  let μ := ∫ z : ℝ, z ∂ν
  let g := fun t : I => Λ t - (t : ℝ) * μ
  have hg : Continuous g := hΛ.sub (continuous_subtype_val.mul continuous_const)
  have hle (N : ℕ+) (s t : I) (hst : s ≤ t) : dist (Fn N s) (Fn N t) ≤ dist (g s) (g t) := by
    have h := finiteVariation p ν hAbs P ω hLaw hIndep x N s t s.property.1 hst (e t)
    have h₁ : 0 ≤ Fn N s - Fn N t := h.1
    have h₂ : Fn N s - Fn N t ≤ Λ t - Λ s - ((t : ℝ) - (s : ℝ)) * μ := h.2
    rw [Real.dist_eq, abs_of_nonneg h₁, dist_comm, Real.dist_eq]
    exact h₂.trans ((show Λ t - Λ s - ((t : ℝ) - (s : ℝ)) * μ = g t - g s by
      dsimp only [g]; ring).le.trans (le_abs_self _))
  have hall (N : ℕ+) (s t : I) : dist (Fn N s) (Fn N t) ≤ dist (g s) (g t) := by
    rcases le_total s t with h | h
    · exact hle N s t h
    · rw [dist_comm, dist_comm (g s)]
      exact hle N t s h
  have heq : Equicontinuous Fn := by
    intro s
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hm⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := s)) ε hε
    exact ⟨δ, hδ, fun t ht N => (hall N s t).trans_lt ((dist_comm _ _).trans_lt (hm ht))⟩
  have hlim : Tendsto Fn atTop (𝓝 F) := by
    apply tendsto_pi_nhds.mpr
    intro t
    exact (normalizedFreeEnergy_characterization p ν t (e t) hAbs P ω hLaw hIndep).1 x
  have hu : TendstoUniformly Fn F atTop :=
    UniformFun.tendsto_iff_tendstoUniformly.mp ((heq.tendsto_uniformFun_iff_pi atTop F).mpr hlim)
  have hc : Continuous F := hu.continuous (Eventually.of_forall heq.continuous).frequently
  refine ⟨fun N => ⟨heq.continuous N, (heq.continuous N).add hΛ⟩, hc, hc.add hΛ, hu, ?_⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with N hN t
  simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hN t

end
end DirectedPolymer.Internal.FreeEnergyAndL2
