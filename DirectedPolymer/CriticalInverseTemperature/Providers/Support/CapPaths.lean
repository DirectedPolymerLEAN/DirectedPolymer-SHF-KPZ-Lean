module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.CapCoordinates
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature
@[expose] public section


open FreeEnergyLimits

/- Restrict the product environment to the union of the arrival coordinates
of these paths, as in the library's finite-path log comparison. Here each
path keeps its actual mass, including zero, on the actual interval (m,n]. -/

lemma cap_finite_paths_le {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
    (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
    (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (S : Finset (PathIncrements d (n - m))) (a : ℝ≥0∞) :
    (∫⁻ η, min (∑ γ ∈ S, unnormalizedPolymerWeight p
      (normalizedGibbsFactor ν β₂ hExp₂ η) m n hmn x γ) a
      ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν))) ≤
    ∫⁻ η, min (∑ γ ∈ S, unnormalizedPolymerWeight p
      (normalizedGibbsFactor ν β₁ hExp₁ η) m n hmn x γ) a
      ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) := by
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
      (f := fun δ : PathIncrements d (n - m) => referencePathProbability p δ) γ.val)
      (by rw [referencePathProbability_total]; exact ENNReal.one_lt_top))
  let F (β : ℝ) (r : U → ℝ) :=
    min (ENNReal.ofReal (∑ γ : S, w γ * coordinateProduct ν (fun _ => β) r (A γ))) a
  have hm (β : ℝ) : Measurable (F β) := by
    unfold F coordinateProduct
    fun_prop
  have hprod (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (η : ℕ+ × LatticeSite d → ℝ) (γ : S) :
      coordinateProduct ν (fun _ => β) (U.restrict η) (A γ) =
        (pathWeight (normalizedGibbsFactor ν β hExp η) m n hmn x γ.val).val := by
    have hg : Function.Injective (gU γ) :=
      fun i j h => pathArrival_injective m n hmn x γ.val (congrArg Subtype.val h)
    unfold coordinateProduct A
    rw [Finset.prod_image (fun i _ j _ h => hg h)]
    rfl
  have heq (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
      (∫⁻ η, min (∑ γ ∈ S, unnormalizedPolymerWeight p
        (normalizedGibbsFactor ν β hExp η) m n hmn x γ) a
        ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν))) =
        ∫⁻ r, F β r ∂(Measure.pi (fun _ : U => ν)) := by
    rw [← lintegral_restrict_infinitePi (fun _ : ℕ+ × LatticeSite d => ν) (hm β)]
    apply lintegral_congr
    intro η
    unfold F
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun γ _ => mul_nonneg (hw γ) (coordinateProduct_pos ν _ _ _).le)]
    simp_rw [ENNReal.ofReal_mul (hw _), hw', hprod β hExp]
    exact congrArg (fun z => min z a) (Finset.sum_coe_sort S
      (unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp η) m n hmn x)).symm
  rw [heq β₂ hExp₂, heq β₁ hExp₁]
  exact cap_coordinates_le ν w A hw β₁ β₂ h₁ h₁₂ hExp₁ hExp₂ a

end
end DirectedPolymer.Internal.CriticalInverseTemperature
