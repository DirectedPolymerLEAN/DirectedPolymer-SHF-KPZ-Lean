module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Green
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

variable {d : ℕ+}

lemma criterion_algebra (p : PMF (LatticeSite d)) (V : ℝ≥0∞)
    (h : V = 0 → referenceWalkMeetingProbability p < 1) :
    V * referenceWalkCollisionGreenFunction p < 1 ↔
      (1 + V) * referenceWalkMeetingProbability p < 1 := by
  have hp := C3 p
  have ne := (hp.2.1.trans_lt ENNReal.one_lt_top).ne
  rw [(C7 p).1, ← mul_div_assoc]
  have hn : 1 - referenceWalkMeetingProbability p ≠ 0 ∨ V * referenceWalkMeetingProbability p ≠ 0 := by
    by_cases e : V = 0
    · exact Or.inl (tsub_pos_of_lt (h e)).ne'
    exact Or.inr (mul_ne_zero e hp.1.ne')
  have hf : 1 - referenceWalkMeetingProbability p ≠ ∞ :=
    (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  rw [ENNReal.div_lt_iff hn (.inl hf),one_mul,← ENNReal.add_lt_add_iff_right ne,
    tsub_add_cancel_of_le hp.2.1, add_mul,one_mul,add_comm (referenceWalkMeetingProbability p)]

theorem C8 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x) ^ 2 ∂P
  let V := normalizedDisorderWeightVariance ν β hExp
  (⨆ n : ℕ, M n) < ∞ ↔ V = 0 ∨ (1 + V) * referenceWalkMeetingProbability p < 1
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m x
  dsimp only
  rw [(normalizedPointToPlane_second_moment_limit_and_criterion p ν β hExp P ω hIndep hLaw m x).2.2.2]
  by_cases h : normalizedDisorderWeightVariance ν β hExp = 0
  · simp [h]
  rw [or_iff_right h]
  exact criterion_algebra p _ fun e => (h e).elim

theorem C9 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hExpTwo : Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hTransient : referenceWalkMeetingProbability p < 1)
  (m : ℕ) (x : LatticeSite d),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x) ^ 2 ∂P
  let V := normalizedDisorderWeightVariance ν β hExp
  ((⨆ n : ℕ, M n) < ∞ ↔ V * referenceWalkCollisionGreenFunction p < 1) ∧
  (V * referenceWalkCollisionGreenFunction p < 1 ↔
    Real.exp (cgf id ν (2 * β) - 2 * cgf id ν β) *
      (referenceWalkMeetingProbability p).toReal < 1)
) := by
  intro d Ω _ p ν _ β hExp hExpTwo P _ ω hIndep hLaw hTransient m x
  dsimp only
  refine ⟨(normalizedPointToPlane_second_moment_limit_and_criterion p ν β hExp P ω hIndep hLaw m x).2.2.2,?_⟩
  rw [criterion_algebra p _ (fun _ => hTransient),
      (normalizedDisorderWeight_second_moment_and_variance ν β hExp).2.2 hExpTwo]
  let c := Real.exp (cgf id ν (2 * β) - 2 * cgf id ν β)
  have ne := (hTransient.trans ENNReal.one_lt_top).ne
  rcases le_total c 1 with hc | hc
  · have he : ENNReal.ofReal (c - 1) = 0 := ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hc)
    have hl : (referenceWalkMeetingProbability p).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal ne ENNReal.one_ne_top).mpr hTransient
    apply iff_of_true
    · rw [he,add_zero,one_mul]
      exact hTransient
    exact lt_of_le_of_lt (mul_le_of_le_one_left ENNReal.toReal_nonneg hc) hl
  · have he : 1 + ENNReal.ofReal (c-1) = ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr hc),
        add_sub_cancel]
    rw [he, ← ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ne) ENNReal.one_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by unfold c; positivity),ENNReal.toReal_one]

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
