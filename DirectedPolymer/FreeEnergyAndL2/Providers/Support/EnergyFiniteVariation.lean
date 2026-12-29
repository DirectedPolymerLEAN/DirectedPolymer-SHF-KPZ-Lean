module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.EnergyConvex
public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.EnergyCanonical
public import DirectedPolymer.Frozen.FreeEnergyLimits.RealizationInvariance
public import DirectedPolymer.FreeEnergy.LimitProofs.Monotonicity.CountablePaths
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section


/-- The sign uses comparison for expected normalized logarithms. The reverse
bound uses convexity of the original free energy after subtracting the linear
term from the mean disorder. -/
lemma finiteVariation : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
  (x : LatticeSite d) (N : ℕ+)
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  let F := fun (β : ℝ) (eβ : Integrable (fun r : ℝ => Real.exp (β * r)) ν) =>
    normalizedFiniteFreeEnergy p ν β eβ hAbs P ω hLaw hIndep x N
  0 ≤ F β₁ hExp₁ - F β₂ hExp₂ ∧
  F β₁ hExp₁ - F β₂ hExp₂ ≤
    cgf id ν β₂ - cgf id ν β₁ - (β₂ - β₁) * (∫ r : ℝ, r ∂ν)
) := by
  intro d Ω _ p ν _ hAbs P _ ω hLaw hIndep x N s t hs hst et es F
  constructor
  · let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let ξ := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
    obtain ⟨hξ, hi⟩ := canonicalEnergyLaw d ν
    have heq (v : ℝ) (ev : Integrable (fun z : ℝ => Real.exp (v * z)) ν) :=
      normalizedFiniteFreeEnergy_eq_of_iid_laws p ν v ev hAbs P ω hLaw hIndep Q ξ hξ hi x x N
    apply sub_nonneg.mpr
    unfold F
    rw [heq s es, heq t et]
    exact div_le_div_of_nonneg_right
      (FreeEnergyLimits.canonical_expected_log_order p ν hAbs s t hs hst es et x N)
      (Nat.cast_nonneg (N : ℕ))
  rcases (hs.trans hst).eq_or_lt with ht | ht
  · have h : s = t := le_antisymm hst (ht.symm.le.trans hs)
    subst s
    simp
  obtain ⟨b, hb, hb', rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ s = (1 - b) * 0 + b * t := by
    exact ⟨s/t, div_nonneg hs ht.le, (div_le_one ht).mpr hst,
      by rw [mul_zero, zero_add, div_mul_cancel₀ _ ht.ne']⟩
  have e₀ : Integrable (fun z : ℝ => Real.exp (0 * z)) ν := by simp
  have hc := originalFiniteConvex p ν hAbs P ω hLaw hIndep x N 0 t e₀ et
    (1 - b) b (sub_nonneg.mpr hb') hb (sub_add_cancel _ _)
  have h0 := (normalizedFiniteFreeEnergy_bounds p ν 0 e₀ hAbs P ω hLaw hIndep x N).2
  have ht' := (normalizedFiniteFreeEnergy_bounds p ν t et hAbs P ω hLaw hIndep x N).1
  have hlow := mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hb')
  have hhigh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb') h0
  dsimp only [F] at hc ⊢
  rw [cgf_zero] at hc
  linarith only [hc, hlow, hhigh]

end
end DirectedPolymer.Internal.FreeEnergyAndL2
