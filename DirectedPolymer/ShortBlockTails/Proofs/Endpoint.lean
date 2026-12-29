module

public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Order.Filter.AtTopBot.Basic
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import DirectedPolymer.ShortBlockTails.Proofs.Interpolation
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedPointToPointFirstMoment
public import DirectedPolymer.Frozen.SizeBiasedDisorder.FractionalMomentPolymer
public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.FirstMoment
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

theorem integrate_endpoint {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (V W : Ω → ℝ≥0∞) (hle : ∀ η, V η ≤ W η)
    (hw : ∀ᵐ η ∂P, W η < ⊤) (hi : Integrable (fun η => (W η).toReal ^ (1/2 : ℝ)) P)
    {X R α s L q : ℝ} (hx : 0 < X) (hr : 0 < R)
    (ha : α * L = s) (hl : L * (1-q) = q) (hq : 0 < q) (hq1 : q < 1) :
    (∫⁻ η, V η ^ (q + 1/2 * (1-q)) ∂P) ≤
    ENNReal.ofReal (1 / X ^ 2) * (ENNReal.ofReal (R ^ α) * ∫⁻ η, V η ∂P) +
    ENNReal.ofReal (X ^ (2*L)) * (ENNReal.ofReal (R ^ (-s)) *
      ENNReal.ofReal (∫ η, (W η).toReal ^ (1/2 : ℝ) ∂P)) := by
  let U := fun η => (W η).toReal ^ (1/2 : ℝ)
  have hu : ∀ η, 0 ≤ U η := fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hu),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ (g := fun η => ENNReal.ofReal (X ^ (2*L) * R ^ (-s)) *
      ENNReal.ofReal (U η)) (aemeasurable_const.mul hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  apply lintegral_mono_ae
  filter_upwards [hw] with η hη
  have hv := (hle η).trans_lt hη
  have h := ENNReal.ofReal_le_ofReal (split_at_endpoint ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hη.ne (hle η)) (by positivity) (by positivity) hq hq1
      (split_coefficients hx hr ha hl))
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul
      (show 0 ≤ X ^ (2*L) * R ^ (-s) by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
    ENNReal.ofReal_toReal hv.ne] at h
  exact h

theorem endpoint_estimate {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ) (y : LatticeSite d) {α s L q : ℝ}
    (hn : 0 < (N : ℝ)) (ha : α * L = s) (hl : L * (1-q) = q)
    (hq : 0 < q) (hq1 : q < 1) :
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 N (Nat.zero_le _) 0
    let V := fun η => normalizedPointToPointPartitionFunction p ν β hExp
      (fun j => ω j η) 0 N (Nat.zero_le _) 0 y
    (∫⁻ η, V η ^ (q + 1/2 * (1-q)) ∂P) ≤
    ENNReal.ofReal (1 / (N : ℝ) ^ 2) * (ENNReal.ofReal ((1 + ‖y‖) ^ α) *
      referenceWalkTransitionProbability p 0 N (Nat.zero_le _) 0 y) +
    ENNReal.ofReal ((N : ℝ) ^ (2*L)) * (ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) *
      ENNReal.ofReal (∫ η, (W η).toReal ^ (1/2 : ℝ) ∂P)) := by
  intro W V
  have he : (∫⁻ η, V η ∂P) = referenceWalkTransitionProbability p 0 N (Nat.zero_le _) 0 y := by
    obtain ⟨f, hf, hI, hL, he⟩ := DirectedPolymer.Internal.FreeEnergy.exists_measurable_iid_version
      P ν ω hLaw hIndep
    refine Eq.trans ?_ (normalizedPointToPointPartitionFunction_first_moment p ν β hExp P f
      hf hI hL 0 N (Nat.zero_le _) 0 y).2.1
    apply lintegral_congr_ae
    filter_upwards [he] with η hη
    unfold V
    rw [funext hη]
  have hw := (DirectedPolymer.Internal.SizeBiasedDisorder.Proofs.partitionFunction_properties
    p ν β hExp P ω hIndep hLaw 0 N (Nat.zero_le _) 0).2.2
  have hi := (integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event
    p ν β hExp P ω hIndep hLaw 0 N (Nat.zero_le _) 0 (1/2) (by norm_num) (by norm_num)
      Set.univ MeasurableSet.univ).1
  rw [← he]
  exact integrate_endpoint P V W (fun η => ENNReal.le_tsum
    (f := fun z => normalizedPointToPointPartitionFunction p ν β hExp
      (fun j => ω j η) 0 N (Nat.zero_le _) 0 z) y) hw hi hn (by positivity) ha hl hq hq1

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
