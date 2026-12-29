module

public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
public import DirectedPolymer.Frozen.TiltedBlocksAndDisorder.FixedPathBlock
public import DirectedPolymer.Frozen.Spine.PathTiltedDisorderMeasureSpec
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
Integrate out the disorder conditional on a path, retaining countable path sums.
The density computation follows the library's disorder marginal. The finite-block
comparison and probability assertion use the previously proved path tilt laws.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer.Internal.PathTiltAndSingleCell.Proofs
public section

theorem lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω)
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (hMeas : ∀ j, m < j.1.val → j.1.val ≤ n → AEMeasurable (ω j) P)
  (g : Ω → ℝ≥0∞) (hg : AEMeasurable g P),
  (∫⁻ η, g η * normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x ∂P) =
    ∑' a : PathIncrements d (n - m), referencePathProbability p a *
      (∫⁻ η, g η ∂(pathTiltedDisorderMeasure ν β hExp P ω m n hmn x a))
) := by
  intro d Ω _ p ν _ β hExp P ω m n hmn x hMeas g hg
  let D (a : PathIncrements d (n - m)) (η : Ω) := ENNReal.ofReal
    (pathWeight (normalizedGibbsFactor ν β hExp (fun j => ω j η)) m n hmn x a).val
  have hD (a : PathIncrements d (n - m)) : AEMeasurable (D a) P := by
    unfold D
    simp_rw [normalized_pathWeight_eq_prod]
    apply Finset.aemeasurable_fun_prod
    intro j _
    apply (normalized_weight_measurable ν β hExp).comp_aemeasurable
    apply hMeas
    · change m < m + j.val + 1
      omega
    · change m + j.val + 1 ≤ n
      omega
  let H (a : PathIncrements d (n - m)) (η : Ω) :=
    referencePathProbability p a * (D a η * g η)
  have hH (a) : AEMeasurable (H a) P :=
    aemeasurable_const.mul ((hD a).mul hg)
  calc
    _ = ∫⁻ η, ∑' a, H a η ∂P := by
      apply lintegral_congr
      intro η
      rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => ?_
      change g η * (referencePathProbability p a * D a η) = _
      exact (mul_comm _ _).trans (mul_assoc _ _ _)
    _ = ∑' a, ∫⁻ η, H a η ∂P := lintegral_tsum hH
    _ = _ := by
      refine tsum_congr fun a => ?_
      change (∫⁻ η, referencePathProbability p a * (D a η * g η) ∂P) =
        referencePathProbability p a * ∫⁻ η, g η ∂P.withDensity (D a)
      exact (lintegral_const_mul'' (referencePathProbability p a) ((hD a).mul hg)).trans
        (congrArg (referencePathProbability p a * ·)
          (lintegral_withDensity_eq_lintegral_mul₀ (hD a) hg).symm)

theorem lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (a : PathIncrements d (n - m)) (B : Finset (ℕ+ × LatticeSite d))
  (g : (↥B → ℝ) → ℝ≥0∞) (hg : Measurable g),
  let X := fun η (j : ↥B) => ω j.val η
  let Pblock := P.withDensity (fun η => ENNReal.ofReal
    (finiteEnvironmentTiltDensity (fun _ : ↥B => ν)
      (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m n hmn x a))
      (fun _ => β) (fun _ _ => hExp) (X η)))
  (∫⁻ η, g (X η) ∂(pathTiltedDisorderMeasure ν β hExp P ω m n hmn x a)) =
    ∫⁻ η, g (X η) ∂Pblock
) := by
  intro d Ω _ ν _ β hExp P _ ω hIndep hLaw m n hmn x a B g hg X Pblock
  have h := identDistrib_block_pathTiltedDisorderMeasure ν β hExp P ω
    hIndep hLaw m n hmn x a B
  exact (h.2.2.comp hg).lintegral_eq

theorem lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (g : Ω → ℝ≥0∞) (hg : AEMeasurable g P)
  (G : Set (PathIncrements d (n - m))) (M δ : ℝ≥0∞)
  (hM : ∀ᵐ η ∂P, g η ≤ M)
  (hGood : ∀ a ∈ G,
    (∫⁻ η, g η ∂(pathTiltedDisorderMeasure ν β hExp P ω m n hmn x a)) ≤ δ),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  (∫⁻ η, g η * normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x ∂P) ≤ δ * μ G + M * μ Gᶜ
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m n hmn x g hg G M δ hM hGood μ
  let T := pathTiltedDisorderMeasure ν β hExp P ω m n hmn x
  let H := fun a => ∫⁻ η, g η ∂T a
  have hbound (a) : H a ≤ M := by
    have ht : IsProbabilityMeasure (T a) := (pathTiltedDisorderMeasure_spec ν β hExp P ω
      hIndep hLaw m n hmn x a).1
    have hac : T a ≪ P := withDensity_absolutelyContinuous _ _
    have hle : ∀ᵐ η ∂T a, g η ≤ M := hM.filter_mono hac.ae_le
    exact (lintegral_mono_ae hle).trans (by rw [lintegral_const, measure_univ, mul_one])
  have hG : MeasurableSet G := (Set.to_countable G).measurableSet
  rw [lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure
    p ν β hExp P ω m n hmn x (fun j _ _ => (hLaw j).aemeasurable_fst) g hg]
  calc
    _ = ∫⁻ a, H a ∂μ := by
      rw [lintegral_countable']
      refine tsum_congr fun a => ?_
      rw [mul_comm, show μ {a} = referencePathProbability p a by
        simp only [μ, Measure.pi_singleton, referencePathProbability,
          PMF.toMeasure_apply_singleton, measurableSet_singleton]]
    _ = (∫⁻ a in G, H a ∂μ) + ∫⁻ a in Gᶜ, H a ∂μ := (lintegral_add_compl H hG).symm
    _ ≤ _ := by
      rw [← setLIntegral_const, ← setLIntegral_const]
      exact add_le_add (setLIntegral_mono' hG hGood)
        (setLIntegral_mono' hG.compl (fun a _ => hbound a))

end
end DirectedPolymer.Internal.PathTiltAndSingleCell.Proofs
