module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Envelope
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

set_option maxHeartbeats 700000 in
theorem normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hNonconstant : ∀ b : ℝ, ¬ (∀ᵐ r ∂ν, r = b))
  (βMin βMax : ℝ) (hPos : 0 < βMin) (hInterval : βMin ≤ βMax)
  (hTwo : Integrable (fun r : ℝ => Real.exp ((2 * βMax) * r)) ν)
  (hNeg : Integrable (fun r : ℝ => (max 0 (-r)) ^ 2) ν),
  ∃ hAbs : Integrable (fun r : ℝ => |r|) ν,
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ β ∈ Set.Icc βMin βMax, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (N : ℕ+),
  let I : ℕ → Ω → ℝ := fun k η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 k (Nat.zero_le k) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (k + 1) (Nat.zero_lt_succ k) x h
    else 0
  let A : ℝ := (∑ k ∈ Finset.range (N : ℕ), ∫ η, I k η ∂P) / (N : ℝ)
  let F := normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N
  (∀ k, Integrable (I k) P) ∧ c * A ≤ -F ∧ -F ≤ C * A
) := by
  intro ν _ hNon l b hl hb ht hn
  let Y := fun t r => Real.exp (t*r - cgf id ν t)
  obtain ⟨U,V,hu,hv,hd⟩ := envelopes ν l b hl hb ht hn
  obtain ⟨a,ha,hmin⟩ := min_excess ν l b hl hb ht hNon U hu (fun t h r => (hd t h r).1)
  let B := max 1 (max (∫ r, U r ∂ν) (∫ r, V r ∂ν))
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨C,hC,hupper⟩ := weightedMean_log_expectation_and_second_moment_le.{u,0} B hB
  have hm (t) : Measurable (Y t) :=
    ((measurable_const.mul measurable_id).sub measurable_const).exp
  have hexp (t : ℝ) (h : t ∈ Set.Icc l b) : Integrable (fun r => Real.exp (t*r)) ν :=
    integrable_exp_mul_of_nonneg_of_le (X := id) ht (hl.le.trans h.1) (by linarith [h.2])
  have hlog (t : ℝ) (h : t ∈ Set.Icc l b) :
      Integrable (fun r => (max 0 (-Real.log (Y t r)))^2) ν := by
    refine hv.mono' ((measurable_const.max (hm t).log.neg).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hd t h r).2
  have hlo : l ∈ Set.Icc l b := ⟨le_rfl,hb⟩
  have habs := abs_moment ν l (hexp l hlo) (Y l) (fun _ => rfl) hl.ne' (hlog l hlo)
  refine ⟨habs,a^2/4,C,by positivity,hC,?_⟩
  intro t h
  have hy2 : Integrable (fun r => Y t r ^ 2) ν := by
    refine hu.mono' ((hm t).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hd t h r).1
  have he := hexp t h
  refine ⟨he, ?_⟩
  exact finite_energy ν t he habs (Y t) (fun _ => rfl) a B C ha hB hy2
    ((integral_mono hy2 hu (fun r => (hd t h r).1)).trans
      ((le_max_left _ _).trans (le_max_right _ _))) (hlog t h)
    ((integral_mono (hlog t h) hv (fun r => (hd t h r).2)).trans
      ((le_max_right _ _).trans (le_max_right _ _))) (hmin t h) hupper

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
