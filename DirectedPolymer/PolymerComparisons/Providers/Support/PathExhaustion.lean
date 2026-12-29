module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.ComparePaths
public import DirectedPolymer.PolymerComparisons.Providers.Support.PlaneLaw
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

/- Monotone passage from finite paths to countably many paths, adapted from
CriticalInverseTemperature.capComparison and its private truncation lemma. -/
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


lemma finite_path_exhaustion {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) (a : ℝ≥0∞) :
    let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    (∫⁻ η, min (normalizedPointToPlanePartitionFunction p ν β hExp η m n hmn x) a ∂Q) =
      ⨆ S : Finset (PathIncrements d (n - m)), ∫⁻ η, min (∑ γ ∈ S,
        unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp η) m n hmn x γ) a ∂Q := by
  intro Q
  let X (j : ℕ+ × LatticeSite d) (η : ℕ+ × LatticeSite d → ℝ) := η j
  have hX : ∀ j, m < j.1.val → j.1.val ≤ n → Measurable (X j) :=
    fun j _ _ => measurable_pi_apply j
  simp only [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum]
  exact cap_lintegral_tsum Q
    (fun γ η => unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp η) m n hmn x γ)
    (fun γ => measurable_const.mul (normalized_pathWeight_measurable ν β hExp X m n hmn hX x γ)) a

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
