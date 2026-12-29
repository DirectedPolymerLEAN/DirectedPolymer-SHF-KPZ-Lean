module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultA2
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultB1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

section
variable {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)

lemma plane_law_facts (n : ℕ) :
    let μ := normalizedPointToPlanePartitionFunctionLaw p ν β e n
    IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, 0 < w) ∧
    Integrable (id : ℝ → ℝ) μ ∧ (∫ w, w ∂μ) = 1 := by
  obtain ⟨hl, hi⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  exact (B1 p ν β e _ _ hi hl 0 n (Nat.zero_le n) 0).2

lemma integral_min_plane_law (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    (∫ w, min w a ∂normalizedPointToPlanePartitionFunctionLaw p ν β e n) =
      (∫⁻ η, min (normalizedPointToPlanePartitionFunction p ν β e η 0 n
        (Nat.zero_le n) 0) (ENNReal.ofReal a) ∂P).toReal := by
  intro P
  let W (η : ℕ+ × LatticeSite d → ℝ) :=
    normalizedPointToPlanePartitionFunction p ν β e η 0 n (Nat.zero_le n) 0
  obtain ⟨hl, hi⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  have hm : Measurable W ∧ (∫⁻ η, W η ∂P) = 1 ∧ ∀ᵐ η ∂P, W η ≠ ∞ :=
    normalizedPointToPlanePartitionFunction_first_moment p ν β e P
      (fun j η => η j) (fun i => measurable_pi_apply i) hi hl 0 n (Nat.zero_le _) 0
  have hF : Measurable (fun w : ℝ => min w a) := by fun_prop
  change (∫ w, min w a ∂(P.map (fun η => (W η).toReal))) = _
  rw [integral_map hm.1.ennreal_toReal.aemeasurable hF.aestronglyMeasurable]
  have ht : Measurable (fun η => min (W η) (ENNReal.ofReal a)) := by
    have := hm.1
    fun_prop
  have hf : ∀ᵐ η ∂P, min (W η) (ENNReal.ofReal a) < ∞ :=
    ae_of_all _ fun _ => lt_of_le_of_lt (min_le_right _ _) ENNReal.ofReal_lt_top
  refine Eq.trans ?_ (integral_toReal ht.aemeasurable hf)
  apply integral_congr_ae
  filter_upwards [hm.2.2] with η hη
  change min (W η).toReal a = (min (W η) (ENNReal.ofReal a)).toReal
  rcases le_total (W η) (ENNReal.ofReal a) with h | h
  · have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal ha] at h'
    rw [min_eq_left h, min_eq_left h']
  · have h' := ENNReal.toReal_mono hη h
    rw [ENNReal.toReal_ofReal ha] at h'
    rw [min_eq_right h, min_eq_right h', ENNReal.toReal_ofReal ha]

lemma cap_lintegral_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ≥0∞) (a : ℝ) :
    (∫⁻ η, min (W η) (ENNReal.ofReal a) ∂P) ≠ ∞ := by
  exact ne_of_lt (lt_of_le_of_lt
    (lintegral_mono (g := fun _ => ENNReal.ofReal a) (fun z => min_le_right _ _))
    (by simp))
end

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
