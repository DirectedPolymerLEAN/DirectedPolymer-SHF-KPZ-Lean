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
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

/-- A deliberately nonoptimal exponent suffices. Count an entire cube for each shell. -/
theorem summable_spatial_weight (d : ℕ+) :
    Summable (fun z : LatticeSite d => (1 + ‖z‖) ^ (-(((d : ℕ) : ℝ) + 2))) := by
  let f (n : ℕ) := 3 ^ (d : ℕ) * (1 / |(n : ℝ) + 1| ^ (2 : ℝ))
  have hf : Summable f := ((Real.summable_one_div_nat_add_rpow 1 2).mpr
    (by norm_num)).mul_left _
  let g (z : LatticeSite d) := ⌊‖z‖⌋₊
  apply summable_of_sum_le (c := ∑' n, f n) (fun z => by dsimp; positivity)
  intro S
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image g)
    (g := g) (fun i hi => Finset.mem_image_of_mem g hi)]
  refine le_trans ?_ (hf.sum_le_tsum (S.image g) (fun i _ => by unfold f; positivity))
  refine Finset.sum_le_sum (fun n _ => ?_)
  let I := Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
  let B := S.filter (fun z => g z = n)
  have hcard : (B.card : ℝ) ≤ (3 * ((n : ℝ) + 1)) ^ (d : ℕ) := by
    have hi : I.card = 2*n+3 := by
      unfold I
      rw [Int.card_Icc]
      omega
    have hs : B ⊆ Fintype.piFinset (fun _ : Fin (d : ℕ) => I) := by
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ?_)
      have h := (norm_le_pi_norm z i).trans (Nat.lt_floor_add_one ‖z‖).le
      change ‖z i‖ ≤ (g z : ℝ) + 1 at h
      rw [hz', Int.norm_eq_abs] at h
      exact_mod_cast abs_le.mp h
    have hc := Finset.card_le_card hs
    rw [Fintype.card_piFinset] at hc
    simp only [hi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
    refine (Nat.cast_le.mpr hc).trans ?_
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hp : 0 < (n : ℝ) + 1 := by positivity
  calc
    _ ≤ ∑ _z ∈ B, ((n : ℝ) + 1) ^ (-(((d : ℕ) : ℝ) + 2)) := by
      refine Finset.sum_le_sum fun z hz => Real.rpow_le_rpow_of_nonpos hp ?_ (neg_nonpos.mpr (by positivity))
      have hz' := (Finset.mem_filter.mp hz).2
      rw [← hz', add_comm]
      exact add_le_add le_rfl (Nat.floor_le (norm_nonneg z))
    _ ≤ (3 * ((n : ℝ) + 1)) ^ (d : ℕ) * ((n : ℝ) + 1) ^ (-(((d : ℕ) : ℝ) + 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = f n := by
      unfold f
      rw [abs_of_pos hp, Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_natCast,
        mul_pow, Real.rpow_two]
      field_simp

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
