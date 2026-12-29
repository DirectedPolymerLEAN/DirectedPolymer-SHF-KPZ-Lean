module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.UniformOrigin
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

open Reveal

theorem finite_comparison : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (n₀ : ℕ+) (g : ℝ≥0)
  (_hMargin : 1 < normalizedDisorderWeightVariance ν β hExp * (g : ℝ≥0∞)),
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ+) (p : PMF (LatticeSite d))
      (_hfin : p.support.Finite)
      (_hGreen : (g : ℝ≥0∞) ≤ truncatedCollisionGreenFunction p n₀.val 0 0)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m L : ℕ) (x : LatticeSite d),
      (∫⁻ η, normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P) ≤
        ENNReal.ofReal C * (∫⁻ η, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P)
) := by

  intro ν _ β hExp n₀ g hMargin
  obtain ⟨C, hC, hbound⟩ := uniform_origin.{0} ν β hExp n₀ g hMargin
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro d p hp hGreen Ω _ P _ ω hi hl m L x
  have h1 : 1 ≤ ENNReal.ofReal (max 1 C) := by
    simp
  by_cases hL : L = 0
  · subst L
    obtain ⟨_, _, hpt, _, hpl⟩ := A1 p ν β hExp P ω hi hl m 0 x
    simp only [Nat.cast_zero, zero_add] at hpl
    exact hpl.trans (one_le_mul_of_one_le_of_one_le h1 hpt)
  let hd : FiniteWalk d := ⟨p,hp⟩
  have hg : (g : ℝ) ≤ finiteCollisionGreen hd n₀ := by
    have h := finiteWalkGreenKernel_nonneg hd n₀.val 0
    have hb : (g : ℝ≥0∞) ≤ ENNReal.ofReal (finiteCollisionGreen hd n₀) := by
      rw [diagonal_eq]
      exact hGreen
    simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal (show 0 ≤ finiteCollisionGreen hd n₀ from h)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
  obtain ⟨hlQ, hiQ⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  obtain ⟨hpl, hpt, he⟩ := hbound hd hg _ Q X hiQ hlQ ⟨L, Nat.pos_of_ne_zero hL⟩
  have h := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul hC.le, ofReal_integral_eq_lintegral_ofReal hpl
    (Filter.Eventually.of_forall (fun z => normalizedPartitionFunctionMax_nonneg hd ν β hExp z L)),
    ofReal_integral_eq_lintegral_ofReal hpt (Filter.Eventually.of_forall
      (fun z => normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp z L))] at h
  change (∫⁻ z, ENNReal.ofReal (normalizedPartitionFunctionMax hd ν β hExp z L) ∂Q) ≤
    ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (normalizedPointToPointPartitionFunctionMax hd ν β hExp z L) ∂Q at h
  simp only [normalizedPartitionFunctionMax, normalizedPointToPointPartitionFunctionMax,
    ENNReal.ofReal_toReal (planeMax_finite hd ν β hExp _ L),
    ENNReal.ofReal_toReal (pointMax_finite hd ν β hExp _ L)] at h
  rw [(restart_plane_law p ν β hExp P ω hi hl m L x).lintegral_eq,
      (restart_endpoint_law p ν β hExp P ω hi hl m L x).lintegral_eq]
  exact h.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) bot_le)

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
