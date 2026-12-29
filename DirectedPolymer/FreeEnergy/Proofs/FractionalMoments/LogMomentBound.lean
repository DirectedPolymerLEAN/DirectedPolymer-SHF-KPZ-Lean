module

public import DirectedPolymer.FreeEnergy.Proofs.ExpectedLogBounds
public import DirectedPolymer.FreeEnergy.Proofs.FractionalMoments.BlockMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology

namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- A positive nonnegative random variable has a positive positive-order moment. -/
theorem lintegral_rpow_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ≥0∞)
    (hm : AEMeasurable W P) (hp : ∀ᵐ η ∂P, 0 < W η)
    (q : ℝ) (hq : 0 < q) : 0 < ∫⁻ η, (W η) ^ q ∂P := by
  by_contra hn
  have hz : (∫⁻ η, (W η) ^ q ∂P) = 0 := le_antisymm (le_of_not_gt hn) bot_le
  have hae := (lintegral_eq_zero_iff' (hm.pow_const q)).mp hz
  obtain ⟨η, hηz, hηp⟩ := (hae.and hp).exists
  exact (ENNReal.rpow_pos_of_nonneg hηp hq.le).ne' hηz

/-- Jensen's logarithmic moment bound, with the finite upper bound kept in extended reals. -/
theorem expected_log_le_log_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ≥0∞)
    (hm : AEMeasurable W P) (hp : ∀ᵐ η ∂P, 0 < W η)
    (hf : ∀ᵐ η ∂P, W η ≠ ⊤)
    (hi : Integrable (fun η => Real.log (W η).toReal) P)
    (q : ℝ) (hq : 0 < q) (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hb : (∫⁻ η, (W η) ^ q ∂P) ≤ M) :
    q * (∫ η, Real.log (W η).toReal ∂P) ≤ Real.log M.toReal := by
  have hpos := (lintegral_rpow_pos P W hm hp q hq).trans_le hb
  have hT : 0 < M.toReal := ENNReal.toReal_pos hpos.ne' hM
  have hX : Integrable (fun η => ((W η) ^ q).toReal) P :=
    integrable_toReal_of_lintegral_ne_top (hm.pow_const q)
      (ne_of_lt (hb.trans_lt (lt_top_iff_ne_top.mpr hM)))
  have hMean : (∫ η, ((W η) ^ q).toReal ∂P) ≤ M.toReal := by
    rw [integral_toReal (hm.pow_const q)
      (hf.mono (fun η hη => ENNReal.rpow_lt_top_of_nonneg hq.le hη))]
    exact ENNReal.toReal_mono hM hb
  have hPoint : ∀ᵐ η ∂P, q * Real.log (W η).toReal ≤
      ((W η) ^ q).toReal / M.toReal - 1 + Real.log M.toReal := by
    filter_upwards [hp, hf] with η hηp hηf
    have hW : 0 < (W η).toReal := ENNReal.toReal_pos hηp.ne' hηf
    have hpow : 0 < ((W η) ^ q).toReal := by
      rw [← ENNReal.toReal_rpow]
      exact Real.rpow_pos_of_pos hW q
    have hh := Real.log_le_sub_one_of_pos (div_pos hpow hT)
    rw [Real.log_div hpow.ne' hT.ne', ← ENNReal.toReal_rpow, Real.log_rpow hW] at hh
    rw [ENNReal.toReal_rpow] at hh
    linarith only [hh]
  have hInt := integral_mono_ae (hi.const_mul q)
    (((hX.div_const M.toReal).sub (integrable_const 1)).add
      (integrable_const (Real.log M.toReal))) hPoint
  simp only [Pi.add_apply, Pi.sub_apply] at hInt
  rw [integral_const_mul,
    integral_add (f := fun η => ((W η) ^ q).toReal / M.toReal - 1)
      (g := fun _ => Real.log M.toReal)
      ((hX.div_const M.toReal).sub (integrable_const 1)) (integrable_const _),
    integral_sub (f := fun η => ((W η) ^ q).toReal / M.toReal) (g := fun _ => 1)
      (hX.div_const M.toReal) (integrable_const 1), integral_div] at hInt
  simp only [integral_const, probReal_univ, one_smul] at hInt
  have hratio : (∫ η, ((W η) ^ q).toReal ∂P) / M.toReal ≤ 1 :=
    (div_le_one hT).mpr hMean
  linarith only [hInt, hratio]

/-- A bound along positive block multiples bounds the limit of the full sequence. -/
theorem le_of_tendsto_pnat_block_multiples (f : ℕ+ → ℝ) (F C : ℝ) (N : ℕ+)
    (hF : Tendsto f atTop (nhds F)) (hb : ∀ k : ℕ+, f (k * N) ≤ C) : F ≤ C := by
  have ht : Tendsto (fun k : ℕ+ => k * N) atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ+ => k) _ tendsto_id
    intro k
    change (k : ℕ) ≤ (k : ℕ) * (N : ℕ)
    exact Nat.le_mul_of_pos_right _ N.pos
  exact le_of_tendsto (hF.comp ht) (Eventually.of_forall hb)

variable {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)

include hAbs hIndep

/-- The endpoint moment sum is strictly positive, even when it is infinite. -/
theorem endpoint_moment_sum_pos (x : LatticeSite d) (n : ℕ)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    0 < normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw x n q hq := by
  have ht := ae_pos_finite_and_integrable_log p ν β hExp hAbs P ω hLaw hIndep
  have hm := (normalized_partition_integrable_mean_one p ν β hExp P ω hLaw hIndep
    0 n (Nat.zero_le _) x).1
  have hp := lintegral_rpow_pos P _ hm (ht.1.mono (fun η hη => (hη x n).1)) q hq
  have hb := plane_block_multiples_moment_le_ae p ν β hExp P ω hIndep hLaw n 1 x q hq hq1
  simp only [Nat.one_mul, pow_one] at hb
  exact hp.trans_le hb

/-- Expected free energy at each block multiple is bounded by the one-block endpoint criterion. -/
theorem finite_free_energy_block_bound (x : LatticeSite d) (N k : ℕ+)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hA : normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw x N q hq < 1) :
    normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x (k * N) ≤
      Real.log (normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw x N q hq).toReal /
        (q * (N : ℝ)) := by
  let A := normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw x N q hq
  have hAf : A ≠ ⊤ := (hA.trans ENNReal.one_lt_top).ne
  have ht := ae_pos_finite_and_integrable_log p ν β hExp hAbs P ω hLaw hIndep
  let W (η : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 ((k : ℕ) * (N : ℕ)) (Nat.zero_le _) x
  have hm := (normalized_partition_integrable_mean_one p ν β hExp P ω hLaw hIndep
    0 ((k : ℕ) * (N : ℕ)) (Nat.zero_le _) x).1
  have hb := expected_log_le_log_moment_bound P W hm
    (ht.1.mono (fun η hη => (hη x _).1))
    (ht.1.mono (fun η hη => (hη x _).2.ne)) (ht.2 x _) q hq (A ^ (k : ℕ))
    (ENNReal.pow_ne_top hAf)
    (plane_block_multiples_moment_le_ae p ν β hExp P ω hIndep hLaw N k x q hq hq1)
  rw [ENNReal.toReal_pow, Real.log_pow] at hb
  unfold normalizedFiniteFreeEnergy
  simp only [PNat.mul_coe, Nat.cast_mul]
  change (∫ η, Real.log (W η).toReal ∂P) / ((k : ℝ) * (N : ℝ)) ≤ _
  apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr k.pos) (Nat.cast_pos.mpr N.pos))).mpr
  have heq : Real.log A.toReal / (q * (N : ℝ)) * ((k : ℝ) * (N : ℝ)) =
      ((k : ℝ) * Real.log A.toReal) / q := by
    field_simp [hq.ne', (show (N : ℝ) ≠ 0 from (Nat.cast_pos.mpr N.pos).ne')]
  rw [heq]
  exact (le_div_iff₀ hq).mpr (by simpa only [mul_comm] using hb)

end
end DirectedPolymer.Internal.FreeEnergy
