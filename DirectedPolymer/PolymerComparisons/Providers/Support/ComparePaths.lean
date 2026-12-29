module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.SiteComparison
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

open FreeEnergyLimits
/- Adapted from CriticalInverseTemperature.cap_finite_paths_le. The coordinates
here have the laws of the normalized weights, allowing two different disorders. -/
lemma compare_paths {d : ℕ+} (p : PMF (LatticeSite d))
    (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (β₁ β₂ : ℝ)
    (e₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν₁)
    (e₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν₂)
    (h : ConvexOrder (ν₁.map (fun r => (normalizedDisorderWeight ν₁ β₁ e₁ r).val))
      (ν₂.map (fun r => (normalizedDisorderWeight ν₂ β₂ e₂ r).val)))
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (S : Finset (PathIncrements d (n - m))) (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ η, min (∑ γ ∈ S, unnormalizedPolymerWeight p
      (normalizedGibbsFactor ν₂ β₂ e₂ η) m n hmn x γ) (ENNReal.ofReal a)
      ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν₂))) ≤
    ∫⁻ η, min (∑ γ ∈ S, unnormalizedPolymerWeight p
      (normalizedGibbsFactor ν₁ β₁ e₁ η) m n hmn x γ) (ENNReal.ofReal a)
      ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν₁)) := by
  classical
  let g (γ : S) := pathArrival m n hmn x γ.val
  let U := Finset.univ.biUnion (fun γ : S => Finset.univ.image (g γ))
  have hU (γ : S) (i : Fin (n - m)) : g γ i ∈ U :=
    Finset.mem_biUnion.mpr ⟨γ, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let gU (γ : S) (i : Fin (n - m)) : U := ⟨g γ i, hU γ i⟩
  let A (γ : S) := Finset.univ.image (gU γ)
  let w (γ : S) := (referencePathProbability p γ.val).toReal
  have hw (γ : S) : 0 ≤ w γ := ENNReal.toReal_nonneg
  have hw' (γ : S) : ENNReal.ofReal (w γ) = referencePathProbability p γ.val := by
    apply ENNReal.ofReal_toReal
    exact ne_of_lt (lt_of_le_of_lt (ENNReal.le_tsum
      (f := fun γ' : PathIncrements d (n - m) => referencePathProbability p γ') γ.val)
      (by rw [referencePathProbability_total]; exact ENNReal.one_lt_top))
  let F (r : U → ℝ) :=
    min (ENNReal.ofReal (∑ γ : S, w γ * ∏ j ∈ A γ, max (r j) 0)) (ENNReal.ofReal a)
  have hm : Measurable F := by unfold F; fun_prop
  have heq (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
      (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
      (∫⁻ η, min (∑ γ ∈ S, unnormalizedPolymerWeight p
        (normalizedGibbsFactor ν β e η) m n hmn x γ) (ENNReal.ofReal a)
        ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν))) =
        ∫⁻ r, F r ∂(Measure.pi (fun _ : U =>
          ν.map (fun r => (normalizedDisorderWeight ν β e r).val))) := by
    let Z (r : ℝ) := (normalizedDisorderWeight ν β e r).val
    have hmZ : Measurable Z := by unfold Z normalizedDisorderWeight; dsimp; fun_prop
    have hZ (r : ℝ) : 0 ≤ Z r := (normalizedDisorderWeight ν β e r).property.le
    have : IsProbabilityMeasure (ν.map Z) := (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).mpr (inferInstanceAs (IsProbabilityMeasure ν))
    let Y (r : U → ℝ) (j : U) := Z (r j)
    have hmY : Measurable Y := measurable_pi_iff.mpr fun j => hmZ.comp (measurable_pi_apply j)
    have hmap : (Measure.pi (fun _ : U => ν)).map Y = Measure.pi (fun _ : U => ν.map Z) :=
      Measure.pi_map_pi (X := fun _ : U => ℝ) (Y := fun _ : U => ℝ)
        (μ := fun _ => ν) (f := fun _ => Z) (fun _ => hmZ.aemeasurable)
    have hprod (η : ℕ+ × LatticeSite d → ℝ) (γ : S) :
        (∏ j ∈ A γ, max (Y (U.restrict η) j) 0) =
          (pathWeight (normalizedGibbsFactor ν β e η) m n hmn x γ.val).val := by
      have hg : Function.Injective (gU γ) :=
        fun i j h => pathArrival_injective m n hmn x γ.val (congrArg Subtype.val h)
      unfold A Y
      rw [Finset.prod_image (fun i _ j _ h => hg h)]
      simp only [max_eq_left (hZ _)]
      rfl
    change _ = ∫⁻ r, F r ∂Measure.pi (fun _ : U => ν.map Z)
    rw [← hmap, lintegral_map hm hmY,
      ← lintegral_restrict_infinitePi (fun _ : ℕ+ × LatticeSite d => ν) (show Measurable (fun r => F (Y r)) from hm.comp hmY)]
    apply lintegral_congr
    intro η
    unfold F
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun γ _ => mul_nonneg (hw γ) (Finset.prod_nonneg fun j _ => le_max_right _ _))]
    simp_rw [ENNReal.ofReal_mul (hw _), hw', hprod η]
    exact congrArg (fun z => min z (ENNReal.ofReal a)) (Finset.sum_coe_sort S
      (unnormalizedPolymerWeight p (normalizedGibbsFactor ν β e η) m n hmn x)).symm
  have hpos (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
      (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
      ∀ᵐ x ∂ν.map (fun r => (normalizedDisorderWeight ν β e r).val), 0 ≤ x := by
    rw [ae_map_iff (by unfold normalizedDisorderWeight; dsimp; fun_prop) (by measurability)]
    exact ae_of_all _ fun r => (normalizedDisorderWeight ν β e r).property.le
  rw [heq ν₂ β₂ e₂, heq ν₁ β₁ e₁]
  exact site_comparison h (hpos ν₁ β₁ e₁) (hpos ν₂ β₂ e₂) w A hw a ha

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
