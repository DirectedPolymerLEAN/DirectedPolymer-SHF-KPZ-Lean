module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.ThresholdBasic
public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.VarianceOrder
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section



lemma variance_positive (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hn : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c) (t : ℝ) (ht : 0 < t)
    (e : Integrable (fun r : ℝ => Real.exp (t * r)) ν) :
    0 < normalizedDisorderWeightVariance ν t e := by
  have h := (variance_order ν 0 t le_rfl ht.le e).2 hn ht
  rwa [variance_at_zero, imp_iff_right ENNReal.zero_ne_top] at h

lemma below_threshold : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hβ : 0 ≤ β) (hlt : ENNReal.ofReal β < l2CriticalInverseTemperature p ν),
  ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
    normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1
) := by
  intro d p ν _ β hβ hlt
  unfold l2CriticalInverseTemperature at hlt
  obtain ⟨_, ⟨γ, eγ, rfl, hprod⟩, h⟩ := lt_sSup_iff.mp hlt
  have hγ : β < (γ : ℝ) := lt_of_not_ge fun hle =>
    h.not_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle)
  have e := integrable_exp_mul_of_nonneg_of_le (X := id) eγ hβ hγ.le
  refine ⟨e, ?_⟩
  by_cases hc : ∃ c : ℝ, ∀ᵐ r ∂ν, r = c
  · obtain ⟨_,hz⟩ := constant_weight_variance ν hc β
    rw [hz, zero_mul]
    exact zero_lt_one
  have hv := variance_positive ν hc γ (hβ.trans_lt hγ) eγ
  have hp := referenceWalkCollisionGreenFunction_pos p
  have hg : referenceWalkCollisionGreenFunction p ≠ ∞ := by
    intro bad
    rw [bad, ENNReal.mul_top hv.ne'] at hprod
    exact ENNReal.one_lt_top.not_ge hprod
  have hf : normalizedDisorderWeightVariance ν γ eγ < ∞ := by
    by_contra! bad
    rw [top_unique bad, ENNReal.top_mul hp.ne'] at hprod
    exact ENNReal.one_lt_top.not_ge hprod
  obtain ⟨hmono, hstrict⟩ := variance_order ν β γ hβ hγ.le eγ
  apply lt_of_lt_of_le _ hprod
  rw [mul_comm, mul_comm _ (referenceWalkCollisionGreenFunction p)]
  exact ENNReal.mul_lt_mul_right hp.ne' hg (hstrict hc hγ (hmono.trans_lt hf).ne)

lemma threshold_pos_iff : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c),
  0 < l2CriticalInverseTemperature p ν ↔
    referenceWalkCollisionGreenFunction p < ∞ ∧
    ∃ a : ℝ, 0 < a ∧ Integrable (fun r : ℝ => Real.exp (a * r)) ν
) := by
  intro d p ν _ hn
  constructor
  · intro h
    obtain ⟨b,hb,hb'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hb0 : 0 < (b : ℝ) := ENNReal.coe_pos.mp hb
    obtain ⟨e,hsmall⟩ := below_threshold p ν b hb0.le (by simpa using hb')
    refine ⟨?_, b, hb0, e⟩
    by_contra! bad
    rw [top_unique bad, ENNReal.mul_top (variance_positive ν hn b hb0 e).ne'] at hsmall
    exact not_top_lt hsmall
  · rintro ⟨hg,a,ha,e⟩
    exact threshold_pos_of_finite_green p ν hg a ha e

end
end DirectedPolymer.Internal.FreeEnergyAndL2
