module

public import DirectedPolymer.EnvironmentTilts.Proofs.LocalCumulants.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local cost for an arbitrary fixed negative density power. The first
derivative of the cumulant function cancels, so the disorder need not be
centered. The radius controls both the tilt and its multiple by that power. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace DirectedPolymer.Internal.EnvironmentTilts.LocalCumulants
public section

theorem exists_small_negative_power_cost_bound (ν : Measure ℝ)
    [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (q : ℝ) (hq : q < 0) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ t : ℝ, |t| ≤ r →
      Integrable (fun x : ℝ => Real.exp (t * x)) ν ∧
      Integrable (fun x : ℝ => Real.exp ((q * t) * x)) ν ∧
      cgf id ν (q * t) - q * cgf id ν t ≤ K * t ^ 2 := by
  obtain ⟨ρ, B, hρ, hB, hlocal⟩ := exists_near_zero_linear_quadratic_bound ν hexp
  let r : ℝ := min (ρ / 2) (ρ / (2 * (|q| + 1)))
  let K : ℝ := B * (q ^ 2 - q)
  have hden : 0 < 2 * (|q| + 1) := by positivity
  have hr : 0 < r := lt_min (half_pos hρ) (div_pos hρ hden)
  have hK : 0 < K := mul_pos hB (sub_pos.mpr (hq.trans_le (sq_nonneg q)))
  refine ⟨r, K, hr, hK, fun t ht => ?_⟩
  have htρ : |t| < ρ :=
    (ht.trans (min_le_left (ρ / 2) (ρ / (2 * (|q| + 1))))).trans_lt
      (half_lt_self hρ)
  have htdiv : |t| ≤ ρ / (2 * (|q| + 1)) :=
    ht.trans (min_le_right (ρ / 2) (ρ / (2 * (|q| + 1))))
  have hmul : |t| * (2 * (|q| + 1)) ≤ ρ := (le_div_iff₀ hden).mp htdiv
  have hhalf : |q| * |t| ≤ ρ / 2 := by
    nlinarith only [hmul, abs_nonneg t]
  have hqtρ : |q * t| < ρ := by
    rw [abs_mul]
    exact hhalf.trans_lt (half_lt_self hρ)
  obtain ⟨hint, hlin⟩ := hlocal t htρ
  obtain ⟨hiq, hlinq⟩ := hlocal (q * t) hqtρ
  refine ⟨hint, hiq, ?_⟩
  calc
    cgf id ν (q * t) - q * cgf id ν t ≤
        (deriv (cgf id ν) 0 * (q * t) + B * (q * t) ^ 2) -
          q * (deriv (cgf id ν) 0 * t + B * t ^ 2) :=
      sub_le_sub hlinq (mul_le_mul_of_nonpos_left hlin hq.le)
    _ = K * t ^ 2 := by dsimp only [K]; ring

end
end DirectedPolymer.Internal.EnvironmentTilts.LocalCumulants
