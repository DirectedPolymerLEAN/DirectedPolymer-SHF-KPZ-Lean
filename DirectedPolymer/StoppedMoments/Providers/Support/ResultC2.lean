module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultC1
public import DirectedPolymer.StoppedMoments.Providers.Support.CrossingValue
public import DirectedPolymer.StoppedMoments.Providers.Support.Interpolate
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

theorem C2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExpTwo : Integrable (fun y : ℝ => Real.exp ((2 * β) * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (A D : ℝ) (hA : 1 < A) (hD : 1 ≤ D),
  let hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν :=
    (le_total 0 β).elim
      (fun h => integrable_exp_mul_of_nonneg_of_le (X := id) hExpTwo h
        ((le_add_of_nonneg_right h).trans (two_mul β).symm.le))
      (fun h => integrable_exp_mul_of_nonpos_of_ge (X := id) hExpTwo h
        ((two_mul β).le.trans (add_le_of_nonpos_right h)))
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let H := valueAtFirstCrossing W (ENNReal.ofReal A)
  let r := 1 + 1 / (4 * D)
  (∫⁻ ζ, H ζ ∂P) ≤ 1 / 2 →
  (∫⁻ ζ, (H ζ)^2 ∂P) ≤ ENNReal.ofReal D →
  1 < r ∧ r < 2 ∧ (∫⁻ ζ, (H ζ) ^ r ∂P) ≤ 3 / 4 ∧
    (⨆ N : ℕ, ∫⁻ ζ, (W N ζ) ^ r ∂P) ≤ 4 * (ENNReal.ofReal A) ^ r
) := by
  intro d p ν hν β h₂ Ω m P hP ω hi hl x A D hA hD e W H r hmean hsec
  have hmeas (n : ℕ) : AEMeasurable (W n) P := by
    obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
    have ha := normalizedPointToPlanePartitionFunction_first_moment
      p ν β e P f hm hf hνf 0 n (Nat.zero_le _) x
    apply ha.1.aemeasurable.congr
    filter_upwards [he] with ζ hz
    simp only [W, hz]
  obtain ⟨hr, hr', ht⟩ := crossing_interpolation P H
    (crossing_aemeasurable P W hmeas _) D hD hmean hsec
  have he : Integrable (fun y : ℝ => Real.exp ((r * β) * y)) ν := by
    rcases le_total 0 β with hp | hn
    · exact integrable_exp_mul_of_nonneg_of_le (X := id) h₂
        (mul_nonneg (zero_le_one.trans hr.le) hp) (mul_le_mul_of_nonneg_right hr'.le hp)
    · exact integrable_exp_mul_of_nonpos_of_ge (X := id) h₂
        (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hr.le) hn)
        (mul_le_mul_of_nonpos_right hr'.le hn)
  have hq : (3:ℝ≥0∞) / 4 < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  refine ⟨hr, hr', ht, (C1 p ν β e r hr he P ω hi hl x A hA (ht.trans_lt hq)).trans ?_⟩
  rw [div_eq_mul_inv, mul_comm 4]
  apply mul_le_mul_right
  have hle := ENNReal.inv_le_inv.mpr (tsub_le_tsub_left ht (1:ℝ≥0∞))
  refine hle.trans ?_
  have hpos : (0:ℝ≥0∞) < 1 - 3 / 4 := tsub_pos_iff_lt.mpr hq
  apply (ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr hpos.ne') (by finiteness)).mp
  rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hq.le (by finiteness)]
  norm_num [ENNReal.toReal_div]

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
