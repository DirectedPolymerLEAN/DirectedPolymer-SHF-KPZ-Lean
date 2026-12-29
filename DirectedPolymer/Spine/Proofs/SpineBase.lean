module

public import DirectedPolymer.SizeBiasedPathDisorder
public import DirectedPolymer.RandomEnvironment.PathTiltedDisorderMeasure
public import DirectedPolymer.RandomEnvironment.SpineSites
public import DirectedPolymer.EnvironmentTilts
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.Spine.Proofs
public section

/-- The joint mass splits into countably many weighted sections. The embedding
of each section permits arbitrary events, including null-measurable ones. -/
theorem sizeBiasedPathDisorderMeasure_apply_sum {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (E : Set (PathIncrements d (N - m) × Ω)) :
    sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x E =
      ∑' a, referencePathProbability p a *
        pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a (Prod.mk a ⁻¹' E) := by
  unfold sizeBiasedPathDisorderMeasure
  rw [Measure.sum_apply_of_countable]
  apply tsum_congr
  intro a
  rw [(measurableEmbedding_prodMk_left a).map_apply]
  have hp : referencePathProbability p a ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ => p.apply_ne_top (a i)
  let f := fun η => ENNReal.ofReal
    (pathWeight (normalizedGibbsFactor ν β hExp (fun j => ω j η)) m N hmN x a).val
  change (P.withDensity (referencePathProbability p a • f)) (Prod.mk a ⁻¹' E) = _
  rw [withDensity_smul' _ _ hp, Measure.smul_apply]
  rfl

/-- For a single increment sequence only the corresponding section contributes. -/
theorem sizeBiasedPathDisorderMeasure_apply_singleton_prod : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (a : PathIncrements d (N - m)) (E : Set Ω) (hE : MeasurableSet E),
  sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x ({a} ×ˢ E) =
    referencePathProbability p a *
      pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a E
) := by
  intro d Ω _ p ν _ β hExp P ω m N hmN x a E hE
  rw [sizeBiasedPathDisorderMeasure_apply_sum, tsum_eq_single a]
  · have he : Prod.mk a ⁻¹' ({a} ×ˢ E) = E := by ext η; simp
    rw [he]
  · intro b hba
    have he : Prod.mk b ⁻¹' ({a} ×ˢ E) = ∅ := by ext η; simp [hba]
    rw [he, measure_empty, mul_zero]

/-- A path visits one site at each arrival time, so the product of normalized
Gibbs factors is a finite coordinate tilt without repeated indices. -/
theorem pathTiltedDisorderMeasure_spec : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (a : PathIncrements d (N - m)),
  let T := pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a
  IsProbabilityMeasure T ∧ iIndepFun ω T ∧
    ∀ j, IdentDistrib (ω j) id T
      (if j ∈ spineSites m N hmN x a then ν.tilted (fun r => β * r) else ν)
) := by
  intro d Ω _ ν _ β hExp P _ ω hIndep hLaw m N hmN x a T
  let A := spineSites m N hmN x a
  have hA : ∀ _j ∈ A, Integrable (fun r : ℝ => Real.exp (β * r)) ν := fun _ _ => hExp
  obtain ⟨_, hp, htilt⟩ := finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure
    (fun _ => ν) A (fun _ => β) hA P ω hIndep hLaw
  have hcoord := iIndepFun_and_identDistrib_finite_environment_tilt
    (fun _ => ν) A (fun _ => β) hA P ω hIndep hLaw
  have hdensity (η : Ω) :
      finiteEnvironmentTiltDensity (fun _ => ν) A (fun _ => β) hA (fun j => ω j η) =
      (pathWeight (normalizedGibbsFactor ν β hExp (fun j => ω j η)) m N hmN x a).val := by
    unfold finiteEnvironmentTiltDensity A spineSites
    rw [Finset.prod_image]
    · rfl
    · intro i _ j _ hij
      have htime : m + i.val + 1 = m + j.val + 1 :=
        congrArg (fun t : ℕ+ × LatticeSite d => t.1.val) hij
      exact Fin.ext (by omega)
  have heq : P.tilted (fun η => ∑ j ∈ A, β * ω j η) = T := by
    rw [htilt]
    exact congrArg (fun f => P.withDensity f)
      (funext fun η => congrArg ENNReal.ofReal (hdensity η))
  rw [← heq]
  refine ⟨hp, hcoord.1, fun j => ?_⟩
  by_cases hj : j ∈ spineSites m N hmN x a <;> simpa [A, hj] using hcoord.2 j

end
end DirectedPolymer.Internal.Spine.Proofs
