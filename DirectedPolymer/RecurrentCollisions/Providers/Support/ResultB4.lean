module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultB1
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultB2
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultB3
public import DirectedPolymer.RecurrentCollisions.Providers.Support.TiltBound
public import DirectedPolymer.RecurrentCollisions.Providers.Support.Combine
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

theorem B4 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (θ : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1) (a : ℝ) (_ha : 0 ≤ a),
  let W := fun η => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m N hmN x).toReal
  let G := (truncatedCollisionGreenFunction p (N - m) 0 0).toReal
  let Δ := disorderTiltTotalVariationDistance ν β hExp
  let H := referenceWalkCollisionLocalTimeLaplaceTransform p (N - m) (a * Δ)
  let K := Real.exp (θ * a ^ 2 * G / (8 * (1 - θ)))
  Integrable (fun η => Real.rpow (W η) θ) P ∧
  (∫ η, Real.rpow (W η) θ ∂P) ≤ K * Real.rpow H θ ∧
  K * Real.rpow H θ ≤ K / Real.rpow (1 + (1 - Real.exp (-(a * Δ))) * G) θ
) := by
  intro d Ω _ p ν _ β e P _ ω hi hl m N h x θ ht ht1 a ha W G Δ H K
  obtain ⟨_,_,hd,_,_,hB,he,_,_⟩ := B1 ν β e
  let w := fun z : PathIncrements d (N-m) => (referencePathProbability p z).toReal
  let S := spineSites m N h x
  let H' := fun F => ∑' z, partialExp S w (a*Δ) F z
  have hw : HasSum w 1 := walk_mass p _
  have hn : ∀ z, 0 ≤ w z := fun _ => ENNReal.toReal_nonneg
  have hb : 0 ≤ a * Δ := mul_nonneg ha hd
  have hlim : Tendsto H' atTop (𝓝 H) := by
    apply limit_exp S hw hn hb
    refine (laplace_sum p (N-m) (a*Δ)).congr_fun fun z => ?_
    exact congrArg (fun t : ℕ => w z.1 * w z.2 * Real.exp (-(a*Δ) * (t : ℝ)))
      (intersection_time h x z.1 z.2)
  have hF (F) : Integrable (fun η => Real.rpow (W η) θ) P ∧
      (∫ η, Real.rpow (W η) θ ∂P) ≤ K * Real.rpow (H' F) θ := by
    obtain ⟨hfree,hint,hweighted⟩ := tilt_bound p ν β e P ω hi hl m N h x _ hB Δ hd he a ha F
    exact holder_bound P W _ (fun _ => ENNReal.toReal_nonneg) θ ht ht1 a G (H' F)
      hfree hint hweighted
  refine ⟨(hF ∅).1,?_,?_⟩
  · exact ge_of_tendsto ((hlim.rpow_const (Or.inr ht.le)).const_mul K)
      (Eventually.of_forall fun F => (hF F).2)
  · have hu : 0 ≤ 1 - Real.exp (-(a*Δ)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))
    have hg : 0 ≤ G := ENNReal.toReal_nonneg
    have hh : 0 < H := (B2 p _ _).2.1
    have hk : 0 < K := Real.exp_pos _
    have hle := Real.rpow_le_rpow hh.le (B3 p (N-m) (a*Δ) hb).2.2 ht.le
    change H ^ θ ≤ (1 / (1 + (1 - Real.exp (-(a*Δ))) * G)) ^ θ at hle
    rw [Real.div_rpow zero_le_one (by positivity),Real.one_rpow] at hle
    simpa only [Real.rpow_eq_pow,← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hle hk.le

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
