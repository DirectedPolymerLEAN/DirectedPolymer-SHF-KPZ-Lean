module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.AverageInterval
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.GaussianInterval
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPlanePartitionFunctionZeroDuration
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

/-- Averaging an inequality for one time in the fixed horizon leaves the
additive error unchanged. -/
theorem average_time_inequality (n : ℕ+) (D ε C : ℝ)
    (q : ↥(Finset.Icc 1 (n : ℕ)) → ℝ) (h : ∀ i, D ≤ ε + C * q i) :
    D ≤ ε + C * ((∑ i, q i) / (n : ℝ)) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr n.property
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    Finset.card_univ, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, nsmul_eq_mul] at hs
  have hd := div_le_div_of_nonneg_right hs hn.le
  rw [mul_div_cancel_left₀ _ hn.ne', add_div, mul_div_cancel_left₀ _ hn.ne',
    mul_div_assoc] at hd
  exact hd

/-- Sum the losses in expected logarithms over successive terminal times.
At time zero the normalized partition function is one. -/
theorem average_horizon_inequality (N : ℕ+) (ε C : ℝ) (L : ℕ → ℝ) (r : ℕ+ → ℝ)
    (h0 : L 0 = 0) (h : ∀ n : ℕ+, L ((n : ℕ) - 1) - L n ≤ ε + C * r n) :
    -(L N / (N : ℝ)) ≤ ε + C / (N : ℝ) *
      (∑ i ∈ Finset.range (N : ℕ), r ⟨i + 1, Nat.succ_pos i⟩) := by
  have hstep (i : ℕ) :
      L i - L (i + 1) ≤ ε + C * r ⟨i + 1, Nat.succ_pos i⟩ :=
    h ⟨i + 1, Nat.succ_pos i⟩
  have hs := Finset.sum_le_sum (s := Finset.range (N : ℕ)) (fun i _ => hstep i)
  rw [Finset.sum_range_sub', h0, zero_sub, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr N.property
  have hd := div_le_div_of_nonneg_right hs hn.le
  rw [neg_div, add_div, mul_div_cancel_left₀ _ hn.ne', mul_div_right_comm] at hd
  exact hd

/-- The input is the full one-step estimate. The same constant is used for
all sites, times and terminal horizons, and for every β in the interval. -/
theorem average_full_path_overlap_from_increments
    (hIncrement : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 < b)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (hB : Integrable (fun r : ℝ => Real.exp (b * r)) ν)
  (ε : ℝ) (hε : 0 ≤ ε)
  (hTwo : ε = 0 → Integrable (fun r : ℝ => Real.exp ((2 * b) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ β ∈ Set.Icc (0 : ℝ) b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (m n : ℕ) (k : ℕ+) (hmk : m < (k : ℕ)) (hkn : (k : ℕ) ≤ n),
  let hmn := hmk.le.trans hkn
  let hPrev := Nat.le_sub_one_of_lt (hmk.trans_le hkn)
  let W : ∀ l : ℕ, m ≤ l → Ω → ℝ≥0∞ := fun l h η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m l h x
  let U : Ω → ℝ≥0∞ := fun η =>
    pointToPlanePartitionFunction p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp (fun j => ω j η)) k)
      m n hmn x
  let R : Ω → ℝ := fun η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w m n hmn x ≠ ∞ then
      expectedIntervalOverlap p w m n hmn x h k k hmk.le le_rfl hkn
    else 0
  let L := ∫ η, Real.log (W n hmn η).toReal ∂P
  let Lprev := ∫ η, Real.log (W (n - 1) hPrev η).toReal ∂P
  let Ldel := ∫ η, Real.log (U η).toReal ∂P
  (∀ᵐ η ∂P, pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
    m n hmn x ≠ ∞) ∧
  Integrable R P ∧
  0 ≤ Lprev - L ∧ Lprev - L ≤ Ldel - L ∧ Ldel - L ≤ ε + C * (∫ η, R η ∂P)
)) : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 < b)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (hB : Integrable (fun r : ℝ => Real.exp (b * r)) ν)
  (ε : ℝ) (hε : 0 ≤ ε)
  (hTwo : ε = 0 → Integrable (fun r : ℝ => Real.exp ((2 * b) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ β ∈ Set.Icc (0 : ℝ) b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (N : ℕ+),
  let R : ℕ+ → Ω → ℝ := fun N η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  let F := normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ n : ℕ+, Integrable (R n) P) ∧
  -F ≤ ε + C / (N : ℝ) *
    (∑ i ∈ Finset.range (N : ℕ), ∫ η, R ⟨i + 1, Nat.succ_pos i⟩ η ∂P)
) := by
  intro ν instν b hb hAbs hB ε hε hTwo
  obtain ⟨C, hC, hall⟩ := hIncrement ν b hb hAbs hB ε hε hTwo
  refine ⟨C, hC, ?_⟩
  intro β hβ
  obtain ⟨hExp, hincr⟩ := hall β hβ
  refine ⟨hExp, ?_⟩
  intro d Ω instΩ p P instP ω hIndep hLaw x N R F
  let L := fun n => ∫ η, Real.log (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 n (Nat.zero_le _) x).toReal ∂P
  have h0 : L 0 = 0 := by
    simp only [L, DisorderPhases.normalizedPointToPlane_eq_scalar,
      pointToPlanePartitionFunction_zero_duration, Nat.sub_self, Nat.cast_zero, neg_zero,
      zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one, ENNReal.toReal_one,
      Real.log_one, integral_zero]
  have hf (n : ℕ+) : ∀ᵐ η ∂P, pointToPlanePartitionFunction p
      (gibbsFactor β (fun j => ω j η)) 0 n (Nat.zero_le _) x ≠ ∞ :=
    (hincr p P ω hIndep hLaw x 0 n n n.property le_rfl).1
  have hR (n : ℕ+) : Integrable (R n) P :=
    integrable_interval_overlap p P (fun η => gibbsFactor β (fun j => ω j η))
      (fun j => ((hLaw j).aemeasurable_fst.const_mul β).exp)
      0 n (Nat.zero_le _) x 1 n (Nat.zero_le _) n.property le_rfl
  refine ⟨ae_all_iff.mpr hf, hR, ?_⟩
  refine average_horizon_inequality N ε C L (fun n => ∫ η, R n η ∂P) h0 ?_
  intro n
  let q (i : ↥(Finset.Icc 1 (n : ℕ))) (η : Ω) :=
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 n (Nat.zero_le _) x h i.val i.val
        (Nat.zero_le _) le_rfl (Finset.mem_Icc.mp i.property).2
    else 0
  have hq (i : ↥(Finset.Icc 1 (n : ℕ))) :
      Integrable (q i) P ∧ L ((n : ℕ) - 1) - L n ≤ ε + C * (∫ η, q i η ∂P) := by
    obtain ⟨hi, hin⟩ := Finset.mem_Icc.mp i.property
    obtain ⟨_, hint, _, hleft, hright⟩ :=
      hincr p P ω hIndep hLaw x 0 n ⟨i.val, hi⟩ hi hin
    exact ⟨hint, hleft.trans hright⟩
  have he : R n =ᵐ[P] fun η => (∑ i, q i η) / (n : ℝ) := by
    filter_upwards [hf n] with η hη
    simp only [R, q, dite_eq_left hη]
    conv_lhs => unfold expectedIntervalOverlap
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ =>
      (singleton_interval_overlap_eq p (gibbsFactor β (fun j => ω j η)) 0 n
        (Nat.zero_le _) x hη i.val (Nat.zero_le _) (Finset.mem_Icc.mp i.property).2).symm)
  rw [integral_congr_ae he, integral_div,
    integral_finsetSum _ (f := q) (fun i _ => (hq i).1)]
  exact average_time_inequality n _ ε C (fun i => ∫ η, q i η ∂P) (fun i => (hq i).2)

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
