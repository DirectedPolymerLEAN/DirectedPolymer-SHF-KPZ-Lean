module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.PathJensen
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (r : ℝ) (hr : 1 ≤ r)
  (hExpR : Integrable (fun y : ℝ => Real.exp ((r * β) * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (N : ℕ),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let M := ∫⁻ y, (ENNReal.ofReal (normalizedDisorderWeight ν β hExp y).val) ^ r ∂ν
  M < ∞ ∧ (∫⁻ ζ, (W N ζ) ^ r ∂P) ≤ M ^ N
) := by
  intro d p ν hν β e r hr er Ω m P hP ω hi hl x N W M
  refine ⟨site_rpow_finite ν β e r hr er, ?_⟩
  obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let Z (a : PathIncrements d (N-0)) (ζ : Ω) := ENNReal.ofReal
    (pathWeight (normalizedGibbsFactor ν β e (fun i => f i ζ)) 0 N (Nat.zero_le _) x a).val
  let q : PathIncrements d (N-0) → ℝ≥0∞ := referencePathProbability p
  let g := fun y => ENNReal.ofReal (normalizedDisorderWeight ν β e y).val ^ r
  have hg : Measurable g := (normalized_weight_measurable ν β e).pow_const _
  have hp (a) : Measurable (fun ζ => Z a ζ ^ r) ∧ (∫⁻ ζ, Z a ζ ^ r ∂P) = M ^ N := by
    let j := pathArrival 0 N (Nat.zero_le _) x a
    let U := fun i ζ => g (f (j i) ζ)
    have hU (i) : Measurable (U i) := hg.comp (hm _)
    have hind : iIndepFun U P :=
      (hf.precomp (pathArrival_injective 0 N (Nat.zero_le _) x a)).comp (fun _ => g) (fun _ => hg)
    have hprod (ζ) : Z a ζ ^ r = ∏ i, U i ζ := by
      dsimp only [Z]
      rw [normalized_pathWeight_eq_prod, ← ENNReal.prod_rpow_of_nonneg (zero_le_one.trans hr)]
    simp_rw [hprod]
    refine ⟨Finset.measurable_prod _ (fun i _ => hU i), ?_⟩
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ U hind hU]
    have hmean (i) : (∫⁻ ζ, U i ζ ∂P) = M := ((hνf (j i)).comp hg).lintegral_eq
    simp [hmean]
  have hq : (∑' a, q a) = 1 := referencePathProbability_total p _
  have hsum (ζ) : normalizedPointToPlanePartitionFunction p ν β e (fun i => f i ζ)
      0 N (Nat.zero_le _) x = ∑' a, q a * Z a ζ := by
    rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum]
    rfl
  calc
    _ ≤ ∫⁻ ζ, ∑' a, q a * Z a ζ ^ r ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [he, (pointToPlane_first_moment p ν β e P f hm hf hνf 0 N
        (Nat.zero_le _) x).2.2] with ζ hz hfin
      simp only [W,hz,hsum]
      refine path_jensen q (fun a => Z a ζ) hq (fun a => ENNReal.ofReal_pos.mpr
        (Subtype.property _)) (fun _ => ENNReal.ofReal_ne_top) ?_ ((hsum ζ).symm.trans_ne hfin) r hr
      rw [← hsum, normalized_pointToPlane_eq]
      exact pointToPlanePartitionFunction_pos _ _ _ _ _ _
    _ = M^N := by
      rw [lintegral_tsum (f := fun a ζ => q a * Z a ζ ^ r) (fun a => (measurable_const.mul (hp a).1).aemeasurable)]
      have heq (a) : (∫⁻ ζ, q a * Z a ζ ^ r ∂P) = q a * M^N := by
        rw [lintegral_const_mul _ (hp a).1, (hp a).2]
      simp_rw [heq]
      rw [ENNReal.tsum_mul_right, hq, one_mul]

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
