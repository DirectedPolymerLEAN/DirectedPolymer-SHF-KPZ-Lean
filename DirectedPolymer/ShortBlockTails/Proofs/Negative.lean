module

public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Order.Filter.AtTopBot.Basic
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import DirectedPolymer.ShortBlockTails.Proofs.Sum
public import DirectedPolymer.ShortBlockTails.Proofs.Threshold
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

theorem small_moment_sum {M L S : ℝ} {I : ℕ → ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ) ^ (2*L) * I N) atTop (𝓝 0)) :
    ∃ N : ℕ, 0 < N ∧ 1 / (N : ℝ)^2 * (1 + (N : ℝ)*M) +
      (N : ℝ) ^ (2*L) * (S * I N) < 1 := by
  have ht : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := ((ht.mul ht).add (ht.mul_const M)).add (h.const_mul S)
  simp only [mul_zero, zero_mul, add_zero] at hu
  obtain ⟨N, hN, hn⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hu.eventually (gt_mem_nhds zero_lt_one))).exists
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  refine ⟨N, hN, ?_⟩
  convert hn using 1
  field_simp

theorem normalizedFreeEnergy_neg_of_logarithmic_short_block_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure)
  (htail : HasLogarithmicShortBlockTail p ν β hExp P ω)
  (hAbs : Integrable (fun r : ℝ => |r|) ν),
  normalizedFreeEnergy p ν β hExp hAbs < 0
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw hStep htail hAbs
  obtain ⟨δ, hd, hδ⟩ := hStep
  let α := min δ 1
  let s := ((d : ℕ) : ℝ) + 2
  let L := s / α
  let q := L / (1 + L)
  have ha : 0 < α := lt_min hd zero_lt_one
  have hs : 0 < s := by unfold s; positivity
  have hL : 0 < L := div_pos hs ha
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := by unfold q; rw [div_lt_one (by positivity)]; linarith
  have hl : L * (1-q) = q := by unfold q; field_simp; ring
  have has : α * L = s := by unfold L; field_simp
  have hγ : 0 < q + 1/2 * (1-q) := by linarith
  have hγ1 : q + 1/2 * (1-q) < 1 := by linarith
  let S := ∑' y : LatticeSite d, (1 + ‖y‖) ^ (-s)
  let M := ∫ z, 1 + ‖z‖ ^ δ ∂p.toMeasure
  let I := fun N : ℕ => ∫ η, (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 N (Nat.zero_le _) 0).toReal ^ (1/2 : ℝ) ∂P
  have h := tendsto_mul_integral_rpow_of_logarithmic_short_block_tail p ν β hExp P ω
    hIndep hLaw ⟨δ, hd, hδ⟩ htail (1/2) (2*L) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨N, hN, hn⟩ := small_moment_sum (M := M) (S := S) (L := L) (I := I) h
  have hm := moment_sum_bound p ν β hExp P ω hIndep hLaw N (by positivity) δ α s L q
    ha (min_le_right _ _) (min_le_left _ _) hδ rfl has hl hq hq1 hγ
  have hsmall := hm.trans_lt (ENNReal.ofReal_lt_one.mpr hn)
  obtain ⟨F, hF, _, hf⟩ := normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one
    p ν β hExp hAbs P ω hLaw hIndep 0 ⟨N, hN⟩ _ hγ hγ1 hsmall
  have hlim := (normalizedFreeEnergy_characterization p ν β hExp hAbs P ω hLaw hIndep).1
  rwa [← tendsto_nhds_unique (hF 0) (hlim 0)]

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
