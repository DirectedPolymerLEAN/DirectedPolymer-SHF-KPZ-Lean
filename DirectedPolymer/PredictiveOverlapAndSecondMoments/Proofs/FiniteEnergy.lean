module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.OneStep
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Layer
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

theorem finite_energy (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (Y : ℝ → ℝ) (hY : ∀ r, Y r = (normalizedDisorderWeight ν β hExp r).val)
    (a B C : ℝ) (ha : 0 < a) (hB : 1 ≤ B)
    (hy2 : Integrable (fun r => Y r ^ 2) ν) (hb : (∫ r, Y r ^ 2 ∂ν) ≤ B)
    (hl2 : Integrable (fun r => (max 0 (-Real.log (Y r))) ^ 2) ν)
    (hlb : (∫ r, (max 0 (-Real.log (Y r))) ^ 2 ∂ν) ≤ B)
    (haY : a ≤ ∫ r, max 0 (Y r - 1) ∂ν)
    (hu : ∀ {ι : Type} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (Y : ι → Ω → ℝ) (hIndep : iIndepFun Y P)
  (hPos : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
  (hInt : ∀ i, Integrable (Y i) P) (hMean : ∀ i, (∫ η, Y i η ∂P) = 1)
  (hY2 : ∀ i, Integrable (fun η => Y i η ^ 2) P)
  (hB2 : ∀ i, (∫ η, Y i η ^ 2 ∂P) ≤ B)
  (hLog2 : ∀ i, Integrable (fun η => (max 0 (-Real.log (Y i η))) ^ 2) P)
  (hBL : ∀ i, (∫ η, (max 0 (-Real.log (Y i η))) ^ 2 ∂P) ≤ B),
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  (∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η) ∧
  Integrable (fun η => Real.log (Z η)) P ∧
  Integrable (fun η => (Real.log (Z η)) ^ 2) P ∧
  -(∫ η, Real.log (Z η) ∂P) ≤ C * ∑' i, π i ^ 2 ∧
  (∫ η, (Real.log (Z η)) ^ 2 ∂P) ≤ C * ∑' i, π i ^ 2) :
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (N : ℕ+),
  let I : ℕ → Ω → ℝ := fun k η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 k (Nat.zero_le k) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (k + 1) (Nat.zero_lt_succ k) x h
    else 0
  let A : ℝ := (∑ k ∈ Finset.range (N : ℕ), ∫ η, I k η ∂P) / (N : ℝ)
  let F := normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N
  (∀ k, Integrable (I k) P) ∧ (a^2 / 4) * A ≤ -F ∧ -F ≤ C * A := by
  intro d Ω _ p P _ ω hi hl x N I A F
  let L := fun n => ∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 n (Nat.zero_le _) x).toReal) ∂P
  have h0 : L 0 = 0 := by
    dsimp only [L]
    simp [DisorderPhases.normalizedPointToPlane_eq_scalar, pointToPlanePartitionFunction_zero_duration]
  have h (k) : Integrable (I k) P ∧ (a^2/4) * (∫ η, I k η ∂P) ≤ L k - L (k+1) ∧
      L k - L (k+1) ≤ C * (∫ η, I k η ∂P) :=
    one_step p ν β hExp hAbs Y hY P ω hi hl x k (a^2/4) C
      (layer_log ν β hExp Y hY a B C ha hB hy2 hb hl2 hlb haY hu P ω hi hl k)
  have hlo := Finset.sum_le_sum (s := Finset.range N.val) (fun k _ => (h k).2.1)
  have hhi := Finset.sum_le_sum (s := Finset.range N.val) (fun k _ => (h k).2.2)
  rw [Finset.sum_range_sub',h0,zero_sub, ← Finset.mul_sum] at hlo hhi
  have hn : 0 ≤ (N:ℝ) := by positivity
  have hF : F = L N.val / (N:ℝ) := rfl
  refine ⟨fun k => (h k).1, ?_, ?_⟩
  · dsimp only [A]
    rw [hF,← neg_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlo hn
  · dsimp only [A]
    rw [hF,← neg_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hhi hn

theorem excess_positive (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) (Y : ℝ → ℝ) (hY : ∀ r, Y r = (normalizedDisorderWeight ν β hExp r).val)
    (h : ¬ (∀ᵐ r ∂ν, Y r = 1)) :
    0 < ∫ r, max 0 (Y r - 1) ∂ν := by
  have hh : Integrable Y ν ∧ (∫ r, Y r ∂ν) = 1 := by
    rw [funext hY]; exact (normalizedDisorderWeight_mean_one ν β hExp).2
  have hp (r) : 0 < Y r := by rw [hY]; exact Subtype.property _
  have he : Integrable (fun r => max 0 (Y r - 1)) ν := by
    apply hh.1.mono' (aemeasurable_const.max (hh.1.aemeasurable.sub aemeasurable_const)).aestronglyMeasurable
    exact Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (hp r).le (sub_le_self _ zero_le_one)
  by_contra! hn
  have heq : (∫ r, max 0 (Y r - 1) ∂ν) = 0 :=
    le_antisymm hn (integral_nonneg fun _ => le_max_left _ _)
  have hle := (integral_eq_zero_iff_of_nonneg (fun r => le_max_left _ _) he).mp heq
  have hnn : 0 ≤ᵐ[ν] fun r => 1 - Y r := by
    filter_upwards [hle] with r hr
    change max 0 (Y r - 1) = 0 at hr
    change 0 ≤ 1 - Y r
    linarith [le_max_right (0:ℝ) (Y r - 1)]
  have hzero : (∫ r, 1 - Y r ∂ν) = 0 := by
    rw [integral_sub (integrable_const _) hh.1,hh.2,integral_const]; simp
  apply h
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const _).sub hh.1)).mp hzero]
    with r hr
  exact (sub_eq_zero.mp hr).symm

theorem abs_moment (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) (Y : ℝ → ℝ) (hY : ∀ r, Y r = (normalizedDisorderWeight ν β hExp r).val)
    (hne : β ≠ 0) (hl : Integrable (fun r => (max 0 (-Real.log (Y r))) ^ 2) ν) :
    Integrable (fun r : ℝ => |r|) ν := by
  have hi : Integrable Y ν := by
    rw [funext hY]; exact (normalizedDisorderWeight_mean_one ν β hExp).2.1
  have hn := ((memLp_two_iff_integrable_sq
    (aemeasurable_const.max hi.aemeasurable.log.neg).aestronglyMeasurable).mpr hl).integrable
    (by norm_num)
  have hlog : Integrable (fun r => Real.log (Y r)) ν := by
    apply (hi.add hn).mono' hi.aemeasurable.log.aestronglyMeasurable
    refine Eventually.of_forall fun r => ?_
    have hp : 0 < Y r := by rw [hY]; exact Subtype.property _
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply,Pi.neg_apply]
    exact abs_le.mpr ⟨by linarith [le_max_right (0:ℝ) (-Real.log (Y r))],
      (Real.log_le_self hp.le).trans (le_add_of_nonneg_right (le_max_left _ _))⟩
  have ht := ((hlog.add (integrable_const (cgf id ν β))).const_mul β⁻¹).abs
  refine ht.congr (Eventually.of_forall fun r => ?_)
  simp only [Pi.add_apply,hY,normalizedDisorderWeight,Real.log_exp,sub_add_cancel,
    inv_mul_cancel_left₀ hne]

theorem normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  Integrable (fun r => Y r ^ 2) ν →
  Integrable (fun r => (max 0 (-Real.log (Y r))) ^ 2) ν →
  ∃ hAbs : Integrable (fun r : ℝ => |r|) ν,
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (N : ℕ+),
  let I : ℕ → Ω → ℝ := fun k η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 k (Nat.zero_le k) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (k + 1) (Nat.zero_lt_succ k) x h
    else 0
  let A : ℝ := (∑ k ∈ Finset.range (N : ℕ), ∫ η, I k η ∂P) / (N : ℝ)
  let F := normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N
  (∀ k, Integrable (I k) P) ∧ c * A ≤ -F ∧ -F ≤ C * A
) := by
  intro ν _ β hExp Y hne hy2 hl2
  have hb : β ≠ 0 := by
    intro he; apply hne; subst β
    exact Eventually.of_forall fun r => by simp [Y,normalizedDisorderWeight]
  have hy : ∀ r, Y r = (normalizedDisorderWeight ν β hExp r).val := fun r => rfl
  have hAbs := abs_moment ν β hExp Y hy hb hl2
  let B := max 1 (max (∫ r, Y r^2 ∂ν) (∫ r, (max 0 (-Real.log (Y r)))^2 ∂ν))
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨C,hC,hu⟩ := weightedMean_log_expectation_and_second_moment_le.{u,0} B hB
  have ha := excess_positive ν β hExp Y hy hne
  refine ⟨hAbs,(∫ r, max 0 (Y r - 1) ∂ν)^2/4,C,div_pos (pow_pos ha 2) (by norm_num),hC,?_⟩
  exact finite_energy ν β hExp hAbs Y hy _ B C ha hB hy2
    ((le_max_left _ _).trans (le_max_right _ _)) hl2
    ((le_max_right _ _).trans (le_max_right _ _)) le_rfl hu

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
