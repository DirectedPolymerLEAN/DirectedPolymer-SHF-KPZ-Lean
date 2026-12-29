module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.Maximum
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB4
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultC2
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
public import DirectedPolymer.Frozen.HigherMoments.WeakDisorderCriterion
import Mathlib.Tactic
public import DirectedPolymer.Frozen.PolymerComparisons.C4
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

theorem C3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExpTwo : Integrable (fun y : ℝ => Real.exp ((2 * β) * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν :=
    (le_total 0 β).elim
      (fun h => integrable_exp_mul_of_nonneg_of_le (X := id) hExpTwo h
        ((le_add_of_nonneg_right h).trans (two_mul β).symm.le))
      (fun h => integrable_exp_mul_of_nonpos_of_ge (X := id) hExpTwo h
        ((two_mul β).le.trans (add_le_of_nonpos_right h)))
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  WeakDisorder p ν β hExp P ω x ↔
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ (⨆ N : ℕ, ∫⁻ ζ, (W N ζ) ^ r ∂P) < ∞
) := by
  intro d p ν hν β h₂ Ω m P hP ω hi hl x e W
  constructor
  · intro hw
    have hmax := (weakDisorder_iff_lintegral_iSup_lt_top p ν β e P ω hi hl x).mp hw
    have hmeas (n : ℕ) : AEMeasurable (W n) P := by
      obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
      have ha := normalizedPointToPlanePartitionFunction_first_moment
        p ν β e P f hm hf hνf 0 n (Nat.zero_le _) x
      apply ha.1.aemeasurable.congr
      filter_upwards [he] with ζ hz
      simp only [W, hz]
    obtain ⟨A, hA, hsmall⟩ := small_crossing_mean P W hmeas hmax
    obtain ⟨C, hC, hb⟩ := B4 ν β h₂
    have hD := one_le_mul_of_one_le_of_one_le hC hA.le
    obtain ⟨hr, hr', _, hbound⟩ := C2 p ν β h₂ P ω hi hl x A (C*A) hA hD
      hsmall (hb p P ω hi hl x A hA).2
    exact ⟨_, hr, hr', hbound.trans_lt (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))⟩
  · rintro ⟨r, hr, _, h⟩
    exact weakDisorder_of_uniform_rpow_moment_bound p ν β e P ω hi hl x r hr _
      h.ne (fun n => le_iSup (fun j => ∫⁻ ζ, W j ζ ^ r ∂P) n)

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
