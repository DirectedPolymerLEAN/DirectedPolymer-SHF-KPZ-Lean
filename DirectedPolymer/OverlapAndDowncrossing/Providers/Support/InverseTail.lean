module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.LawBound
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.PairWeight
import Mathlib.Tactic
public import DirectedPolymer.Frozen.NegativeMoments.B2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
public section

open MixedSecondMomentsAndOverlap.Proofs
theorem inverse_tail {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y => Real.exp (β*y)) ν) (q : ℝ) (hq : 0 < q)
    (hneg : Integrable (fun y => (normalizedDisorderWeight ν β e y).val ^ (-q)) ν)
    (hsmall : normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p < 1) :
    ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧ ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ),
      iIndepFun ω P → (∀ j, IdentDistrib (ω j) id P ν) → ∀ (x : LatticeSite d) (t : ℝ), 0 < t →
        let W := fun n : ℕ => fun z => normalizedPointToPlanePartitionFunction p ν β e
          (fun j => ω j z) 0 n (Nat.zero_le _) x
        P {z | (⨅ n, W n z) ≤ ENNReal.ofReal t} ≤ ENNReal.ofReal (D * t ^ r) := by
  obtain ⟨r,L,hr,hi⟩ := NegativeMomentsAndCollisions.Proofs.uniform_real_inverse.{u}
    p ν β e q hq hneg hsmall
  refine ⟨r,max 0 L,hr,le_max_left _ _,?_⟩
  intro Ω m P hP ω hind hl x t ht W
  refine (measure_inf_normalizedPointToPlane_le p ν β e P ω hind hl x r hr t ht).trans ?_
  rw [← (normalizedPointToPlane_negative_moment_limit_and_supremum p ν β e P ω hind hl x r hr).2.1,
    ENNReal.ofReal_rpow_of_nonneg ht.le hr.le,mul_comm (max 0 L),ENNReal.ofReal_mul
      (Real.rpow_nonneg ht.le r)]
  refine mul_le_mul_right (iSup_le fun n => ?_) _
  obtain ⟨hint,hle⟩ := hi P ω hind hl x n
  have hn : 0 ≤ᵐ[P] fun z => (W n z).toReal ^ (-r) :=
    ae_of_all P fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hle.trans (le_max_right _ _)))
  rw [ofReal_integral_eq_lintegral_ofReal hint hn]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [(weightFacts p ν β e P ω hind hl 0 n (Nat.zero_le _) x).2.2] with z hz
  change W n z ^ (-r) = ENNReal.ofReal ((W n z).toReal ^ (-r))
  rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_ne_zero
    hz.1.ne' hz.2.1.ne)]

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
