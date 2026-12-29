module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.PartialComparison
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.LogMoment
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.FreeEnergy.Proofs.Expected.IndependentMixture
public import DirectedPolymer.FreeEnergy.Proofs.Expected.FinitePrefix
public import DirectedPolymer.FiniteVolume.Identities.ZeroDuration
import Mathlib.Tactic

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.FiniteVolume.Overlaps

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
public section

open FreeEnergy MixedSecondMomentsAndOverlap.Proofs
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (he : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (hlg : Integrable (fun r => max 0 (-Real.log (normalizedDisorderWeight ν β he r).val)) ν)
    (hs : normalizedDisorderWeightVariance ν β he * referenceWalkCollisionGreenFunction p < 1)

include hi hl hs in
theorem uniformSecond (x : LatticeSite d) (n : ℕ) :
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β he (fun j => ω j η)
      0 n (Nat.zero_le _) x
    MemLp (fun η => (W η).toReal) 2 P ∧ (∫ η, (W η).toReal ∂P) = 1 ∧
    (∫ η, (W η).toReal ^ 2 ∂P) ≤
      ((1 - normalizedDisorderWeightVariance ν β he * referenceWalkCollisionGreenFunction p)⁻¹).toReal := by
  intro W
  have h := realWeight p ν β he P ω hi hl 0 x (finiteTilt hs) n
  simp only [zero_add] at h
  refine ⟨h.1,h.2,?_⟩
  have hx := normalizedPointToPlane_second_moment_limit_and_criterion p ν β he P ω hi hl 0 x
  have hh := (le_iSup _ n).trans_eq hx.2.1
  simp only [zero_add] at hh
  have hf := weightFacts p ν β he P ω hi hl 0 n (Nat.zero_le _) x
  have hme : AEMeasurable (fun η => W η ^ 2) P := hf.1.pow_const 2
  simp_rw [← ENNReal.toReal_pow]
  rw [integral_toReal hme (hf.2.2.mono (fun _ h => ENNReal.pow_lt_top h.2.1))]
  exact ENNReal.toReal_mono (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hs)).ne hh

theorem scalarBound {χ G : ℝ≥0∞} (hs : χ * G < 1) :
    let B := ((1-χ*G)⁻¹).toReal
    1 ≤ B ∧ B-1 = χ.toReal * G.toReal * B := by
  intro B
  have hv : (χ * G).toReal < (1:ℝ≥0∞).toReal :=
    (ENNReal.toReal_lt_toReal (hs.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hs
  rw [ENNReal.toReal_one, ENNReal.toReal_mul] at hv
  have hb : (1-χ.toReal * G.toReal)*B = 1 := by
    unfold B
    rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hs.le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_mul]
    exact mul_inv_cancel₀ (sub_pos.mpr hv).ne'
  have h0 : 0 ≤ B := ENNReal.toReal_nonneg
  constructor
  · linarith only [hb, show 0 ≤ χ.toReal * G.toReal * B by positivity]
  · linarith only [hb]

theorem logBounds {X : Ω → ℝ} (hX : MemLp X 2 P) (h1 : (∫ z, X z ∂P) = 1)
    (hp : ∀ᵐ z ∂P, 0 < X z) (hlg : Integrable (fun z => Real.log (X z)) P) :
    0 ≤ -(∫ z, Real.log (X z) ∂P) ∧
    ((∫ z, X z ^ 2 ∂P) ≤ 1 → (∫ z, Real.log (X z) ∂P) = 0) := by
  have hI := hX.integrable (by norm_num)
  constructor
  · have H := integral_mono_ae hlg (hI.sub (integrable_const (1:ℝ)))
      (hp.mono fun _ h => Real.log_le_sub_one_of_pos h)
    simp only [Pi.sub_apply, integral_sub hI (integrable_const _), h1,
      integral_const, probReal_univ, one_smul] at H
    linarith
  · intro h
    have he : evariance X P = 0 := by
      rw [← ofReal_variance hX, variance_eq_sub hX, h1, one_pow]
      exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h)
    have ha := (evariance_eq_zero_iff hX.aemeasurable).mp he
    rw [h1] at ha
    exact (integral_congr_ae (ha.mono fun _ h => congrArg Real.log h)).trans (by simp)

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
