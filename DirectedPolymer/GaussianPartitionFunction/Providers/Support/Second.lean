module

public import DirectedPolymer.Frozen.CollisionSecondMoments.NormalizedDisorderWeightVariance
public import DirectedPolymer.Frozen.CollisionSecondMoments.PartitionFunctionSecondMoment
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianPartitionFunction
public section

/-- Cauchy–Schwarz bounds every mixed term by the same second moment bound.
No independence among the starting points is used. -/
theorem mixture_square {ι : Type} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} (π : PMF ι) (Z : ι → Ω → ℝ≥0∞) (hm : ∀ x, Measurable (Z x))
    (B : ℝ≥0∞) (hb : ∀ x, (∫⁻ η, Z x η ^ 2 ∂P) ≤ B) :
    (∫⁻ η, (∑' x, π x * Z x η) ^ 2 ∂P) ≤ B := by
  have hcross (x y : ι) : (∫⁻ η, Z x η * Z y η ∂P) ≤ B := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
      (hm x).aemeasurable (hm y).aemeasurable
    simp only [Pi.mul_apply, ENNReal.rpow_two] at h
    refine h.trans ((mul_le_mul' (ENNReal.rpow_le_rpow (hb x) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (ENNReal.rpow_le_rpow (hb y) (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans ?_)
    rw [← sq, ← ENNReal.rpow_mul_natCast]
    norm_num
  simp_rw [pow_two, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (f := fun x η => ∑' y, π x * Z x η * (π y * Z y η)) (by fun_prop)]
  have hB : (∑' x, ∑' y, π x * π y * B) = B := by
    simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, π.tsum_coe, mul_one, one_mul]
  refine le_trans ?_ hB.le
  apply ENNReal.tsum_le_tsum
  intro x
  rw [lintegral_tsum (f := fun y η => π x * Z x η * (π y * Z y η)) (by fun_prop)]
  apply ENNReal.tsum_le_tsum
  intro y
  simp_rw [mul_mul_mul_comm (π x) _ (π y)]
  rw [lintegral_const_mul _ (show Measurable (fun η => Z x η * Z y η) by fun_prop)]
  exact mul_le_mul_right (hcross x y) _

/-- A pair can collide at most once per arrival time. -/
theorem point_square {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : (ℕ+ × LatticeSite d) → Ω → ℝ) (hf : ∀ j, Measurable (f j))
    (hi : iIndepFun f P) (hl : ∀ j, IdentDistrib (f j) id P ν)
    (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) :
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => f j η) m n hmn x) ^ 2 ∂P) ≤
      (1 + normalizedDisorderWeightVariance ν β hExp) ^ (n - m) := by
  rw [normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment
    p ν β hExp P f hf hi hl m n hmn x]
  let C := 1 + normalizedDisorderWeightVariance ν β hExp
  have ht : (∑' a : PathIncrements d (n - m), ∑' b : PathIncrements d (n - m),
      referencePathProbability p a * referencePathProbability p b * C ^ (n - m)) =
        C ^ (n - m) := by
    simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, referencePathProbability_total,
      mul_one, one_mul]
  refine le_trans ?_ ht.le
  apply ENNReal.tsum_le_tsum
  intro a
  apply ENNReal.tsum_le_tsum
  intro b
  have hlen : pathCollisionLocalTime (n - m) a b ≤ n - m := by
    unfold pathCollisionLocalTime
    refine le_trans (b := ∑ _ : Fin (n - m), (1 : ℕ)) ?_ (by simp)
    apply Finset.sum_le_sum
    intro i _
    split <;> simp
  exact mul_le_mul_right (pow_le_pow_right₀ (show 1 ≤ C by unfold C; simp) hlen) _

/-- Uniform second moment for a countable mixture. The extended-real bound
is one for an empty interval even if the one-site second moment is infinite. -/
theorem averaged_square {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p π : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m n : ℕ) (hmn : m ≤ n)
    (h2 : m = n ∨ Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν) :
    let W : Ω → ℝ≥0∞ := fun η =>
      ∑' x : LatticeSite d, π x * normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) m n hmn x
    Integrable (fun η => (W η).toReal ^ 2) P ∧
    (∫ η, (W η).toReal ^ 2 ∂P) ≤
      ((1 + normalizedDisorderWeightVariance ν β hExp) ^ (n - m)).toReal := by
  let W := fun (f : (ℕ+ × LatticeSite d) → Ω → ℝ) (η : Ω) =>
    ∑' x, π x * normalizedPointToPlanePartitionFunction p ν β hExp (fun j => f j η) m n hmn x
  obtain ⟨f, hf, hi, hl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hLaw hIndep
  have heq : W ω =ᵐ[P] W f := by
    filter_upwards [he] with η hη
    unfold W
    rw [show (fun j => ω j η) = fun j => f j η from funext hη]
  let B := (1 + normalizedDisorderWeightVariance ν β hExp) ^ (n - m)
  have hB : B ≠ ⊤ := by
    rcases h2 with he' | ht
    · simp [B, he']
    · have hχ := (normalizedDisorderWeight_second_moment_and_variance ν β hExp).2.1.mpr ht
      exact ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hχ⟩)
  let Z := fun (x : LatticeSite d) η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => f j η) m n hmn x
  have hz (x) : Measurable (Z x) :=
    (normalizedPointToPlanePartitionFunction_first_moment p ν β hExp P f hf hi hl m n hmn x).1
  have hm : Measurable (W f) :=
    Measurable.tsum (fun x => measurable_const.mul (hz x))
  have hme : AEMeasurable (fun η => W ω η ^ 2) P :=
    (hm.aemeasurable.congr heq.symm).pow_const _
  have hle : (∫⁻ η, W ω η ^ 2 ∂P) ≤ B :=
    (lintegral_congr_ae (heq.pow_const 2)).le.trans
      (mixture_square π Z hz B (point_square p ν β hExp P f hf hi hl m n hmn))
  have ht := ne_top_of_le_ne_top hB hle
  have hfin : ∀ᵐ η ∂P, W ω η ^ 2 < ⊤ := ae_lt_top' hme ht
  change Integrable (fun η => (W ω η).toReal ^ 2) P ∧
    (∫ η, (W ω η).toReal ^ 2 ∂P) ≤ B.toReal
  simp_rw [← ENNReal.toReal_pow]
  exact ⟨integrable_toReal_of_lintegral_ne_top hme ht,
    (integral_toReal hme hfin).le.trans (ENNReal.toReal_mono hB hle)⟩

end
end DirectedPolymer.Internal.GaussianPartitionFunction
