module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section


/-- The pointwise square inequality proves the needed form of Cauchy–Schwarz
for the lower integral without a separate measurability premise. -/
private theorem firstMoment_le_of_secondMoment {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) (t : ℝ) (ht : 0 < t)
    (h : (∫⁻ η, ENNReal.ofReal (f η ^ 2) ∂P) ≤ ENNReal.ofReal (t ^ 2)) :
    (∫⁻ η, ENNReal.ofReal |f η| ∂P) ≤ ENNReal.ofReal t := by
  have ht' : 0 < 2 * t := by positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr ht')
    ENNReal.ofReal_ne_top).mp
  have hpoint (η : Ω) :
      ENNReal.ofReal (2 * t) * ENNReal.ofReal |f η| ≤
        ENNReal.ofReal (f η ^ 2) + ENNReal.ofReal (t ^ 2) := by
    rw [← ENNReal.ofReal_mul ht'.le, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (|f η| - t), sq_abs (f η)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add h le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul ht'.le,
    show t ^ 2 + t ^ 2 = 2 * t * t by ring]

theorem C1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν),
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1 →
  ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (x : LatticeSite d),
      let W := fun (n : ℕ) η =>
        (normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
      let Wlim := fun η =>
        (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
      ∀ m : ℕ+, (∫⁻ η, ENNReal.ofReal |W (m : ℕ) η - Wlim η| ∂P) ≤
          ENNReal.ofReal (C * Real.rpow (m : ℝ) (-(1 / 4 : ℝ)))
) := by
  intro d p h₂ ν _ β hExp hsmall
  rcases eq_or_lt_of_le (bot_le : 0 ≤ normalizedDisorderWeightVariance ν β hExp) with hz | hv
  · -- Constant weights. This case includes recurrent walks.
    have hMeas : Measurable (fun y => (normalizedDisorderWeight ν β hExp y).val) := by
      simp only [normalizedDisorderWeight]
      fun_prop
    have hone : ∀ᵐ y ∂ν, (normalizedDisorderWeight ν β hExp y).val = 1 := by
      have hs := (lintegral_eq_zero_iff
        (((hMeas.sub_const 1).pow_const 2).ennreal_ofReal)).mp hz.symm
      filter_upwards [hs] with y hy
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (ENNReal.ofReal_eq_zero.mp hy) (sq_nonneg _)))
    refine ⟨1, one_pos, ?_⟩
    intro Ω _ P _ ω hIndep hLaw x W Wlim m
    have hall : ∀ᵐ η ∂P, ∀ j, (normalizedDisorderWeight ν β hExp (ω j η)).val = 1 := by
      rw [ae_all_iff]
      intro j
      exact (hLaw j).symm.ae_snd (p := fun y => (normalizedDisorderWeight ν β hExp y).val = 1)
        (measurableSet_eq_fun hMeas measurable_const) hone
    have hintegral : (∫⁻ η, ENNReal.ofReal |W (m : ℕ) η - Wlim η| ∂P) = 0 := by
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
      filter_upwards [hall, weightedPathExpectation_one_and_polymerExpectation_cylinder
        p ν β hExp P ω hIndep hLaw x] with η hη hW
      have heq (n : ℕ) : normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j η) 0 n (Nat.zero_le _) x = 1 := by
        have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
          unfold referenceWalkIncrementLaw
          infer_instance
        rw [← (hW n).2.1]
        simp only [weightedPathExpectation, normalizedGibbsFactor, hη, Finset.prod_const_one,
          mul_one, integral_const, probReal_univ, one_smul, ENNReal.ofReal_one]
      simp only [W, Wlim, normalizedPointToPlanePartitionFunctionLowerLimit, heq, liminf_const,
        sub_self, abs_zero, ENNReal.ofReal_zero]
    exact hintegral.le.trans bot_le
  · -- Positive variance forces finite collision Green function and affine dimension at least 3.
    have hd : 3 ≤ stepDistributionSupportAffineDimension p := by
      by_contra! h
      have hg := (referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp p h₂).mpr
        (Nat.le_of_lt_succ h)
      rw [hg, ENNReal.mul_top hv.ne'] at hsmall
      exact not_top_lt hsmall
    obtain ⟨_, C, _, hC, hbound⟩ :=
      normalizedPointToPlane_mean_square_error_two_sided_of_memLp.{u} p h₂ ν β hExp hv hsmall
    refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
    intro Ω _ P _ ω hIndep hLaw x W Wlim m
    have hm : 1 ≤ (m : ℝ) := by exact_mod_cast m.pos
    have hmp : 0 < (m : ℝ) := zero_lt_one.trans_le hm
    have hd' : (3 : ℝ) ≤ (stepDistributionSupportAffineDimension p : ℝ) := by exact_mod_cast hd
    simp_rw [abs_sub_comm (W (m : ℕ) _) _]
    refine firstMoment_le_of_secondMoment P (fun η => Wlim η - W (m : ℕ) η) _
      (mul_pos (Real.sqrt_pos.2 hC) (Real.rpow_pos_of_pos hmp _)) ?_
    have hb := (hbound P ω hIndep hLaw 0 x m).2
    simp only [Nat.zero_add, fun ξ => (environmentShift_zero_and_comp (d := d) ξ).1] at hb
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, Real.sq_sqrt hC.le]
    apply mul_le_mul_of_nonneg_left _ hC.le
    change (m : ℝ) ^ (1 - (stepDistributionSupportAffineDimension p : ℝ) / 2) ≤
      ((m : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2
    rw [← Real.rpow_mul_natCast hmp.le]
    apply Real.rpow_le_rpow_of_exponent_le hm
    norm_num
    linarith

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
