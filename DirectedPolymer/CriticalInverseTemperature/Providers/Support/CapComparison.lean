module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.CapPaths
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature
@[expose] public section


/- For the countable path space, take the supremum over all finite subsets.
Both the minimum and the nonnegative integral commute with that supremum.
No unrestricted path sum needs to be converted to a real number. -/

private lemma cap_lintegral_tsum {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (P : Measure Ω) (f : ι → Ω → ℝ≥0∞) (hm : ∀ i, Measurable (f i)) (a : ℝ≥0∞) :
    (∫⁻ η, min (∑' i, f i η) a ∂P) =
      ⨆ S : Finset ι, ∫⁻ η, min (∑ i ∈ S, f i η) a ∂P := by
  classical
  have heq (η : Ω) : min (∑' i, f i η) a =
      ⨆ S : Finset ι, min (∑ i ∈ S, f i η) a := by
    rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_inf_eq (fun S : Finset ι => ∑ i ∈ S, f i η) a
  simp_rw [heq]
  apply lintegral_iSup_directed_of_measurable
  · intro S
    exact (Finset.measurable_sum S (fun i _ => hm i)).min measurable_const
  · intro S U
    refine ⟨S ∪ U, ?_, ?_⟩
    · exact fun η => min_le_min_right a (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    · exact fun η => min_le_min_right a (Finset.sum_le_sum_of_subset Finset.subset_union_right)

lemma capComparison : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) (a : ℝ≥0∞),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  (∫⁻ ζ, min (normalizedPointToPlanePartitionFunction p ν β₂ hExp₂
    (fun j => ω j ζ) m n hmn x) a ∂P) ≤
    ∫⁻ ζ, min (normalizedPointToPlanePartitionFunction p ν β₁ hExp₁
      (fun j => ω j ζ) m n hmn x) a ∂P
) := by
  intro d Ω _ p ν _ β₁ β₂ h₁ h₁₂ hExp₂ P _ ω hIndep hLaw m n hmn x a hExp₁
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  have hfield : IdentDistrib (fun ζ j => ω j ζ) id P Q := by
    refine ⟨aemeasurable_pi_iff.mpr (fun j => (hLaw j).aemeasurable_fst),
      measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id, hIndep.map_fun_eq_infinitePi_map₀' (fun j => (hLaw j).aemeasurable_fst)]
    apply congrArg Measure.infinitePi
    funext j
    exact (hLaw j).map_eq.trans Measure.map_id
  let X (j : ℕ+ × LatticeSite d) (η : ℕ+ × LatticeSite d → ℝ) := η j
  have hX : ∀ j, m < j.1.val → j.1.val ≤ n → Measurable (X j) :=
    fun j _ _ => measurable_pi_apply j
  have heq (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
      (∫⁻ ζ, min (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j ζ) m n hmn x) a ∂P) =
        ⨆ S : Finset (PathIncrements d (n - m)), ∫⁻ η, min (∑ γ ∈ S,
          unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp η) m n hmn x γ) a ∂Q := by
    have hm : Measurable (fun η =>
        min (normalizedPointToPlanePartitionFunction p ν β hExp η m n hmn x) a) :=
      (normalized_partitionFunctions_measurable p ν β hExp X m n hmn hX x).2.min measurable_const
    refine (hfield.comp hm).lintegral_eq.trans ?_
    simp only [Function.comp_apply, id_eq, normalized_pointToPlane_eq,
      pointToPlanePartitionFunction_eq_tsum]
    exact cap_lintegral_tsum Q
      (fun γ η => unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp η) m n hmn x γ)
      (fun γ => measurable_const.mul (normalized_pathWeight_measurable ν β hExp X m n hmn hX x γ)) a
  rw [heq β₂ hExp₂, heq β₁ hExp₁]
  exact iSup_mono fun S => cap_finite_paths_le p ν β₁ β₂ h₁ h₁₂ hExp₁ hExp₂ m n hmn x S a

end
end DirectedPolymer.Internal.CriticalInverseTemperature
