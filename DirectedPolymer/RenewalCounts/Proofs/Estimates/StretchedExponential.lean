module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial factors are dominated by a stretched exponential.
Adapted from the author’s Path Overlap Internal/StretchedExponential.lean;
only the needed limit is retained. Mathlib supplies the scalar exponential limit. -/

open Filter
open scoped Topology

namespace DirectedPolymer.Internal.RenewalCounts.Estimates

public section

theorem tendsto_rpow_mul_exp_neg_rpow (a p s : ℝ) (ha : 0 < a) (hp : 0 < p) :
    Tendsto (fun x : ℝ => x ^ s * Real.exp (-a * x ^ p)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / p) a ha).comp
    (tendsto_rpow_atTop hp)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change (x ^ p) ^ (s / p) * Real.exp (-a * x ^ p) = _
  rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hp.ne']

end
end DirectedPolymer.Internal.RenewalCounts.Estimates
