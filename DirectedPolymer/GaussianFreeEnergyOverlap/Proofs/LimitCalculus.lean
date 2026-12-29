module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
public section

/-- The integral is oriented, so the same proof covers both signs of the endpoint. -/
theorem integral_of_overlap_derivative (F g : ℝ → ℝ) (hzero : F 0 = 0)
    (hg : Continuous g) (hderiv : ∀ t, HasDerivAt F (-(g t)) t) (β : ℝ) :
    IntervalIntegrable g volume 0 β ∧ -F β = ∫ t in (0 : ℝ)..β, g t := by
  have hi := hg.intervalIntegrable 0 β (μ := volume)
  have hd (t : ℝ) : HasDerivAt (fun u => -F u) (g t) t := by
    have h := (hderiv t).neg
    rw [neg_neg] at h
    exact h
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  simp only [hzero, neg_zero, sub_zero]

/-- Griffiths' lemma for real functions on the whole line. We use the two
secant inequalities in Mathlib and one-sided neighborhoods of the point.
Compare Matteo Cipollina's more general result in SpinGlass,
Common/Mathlib/Analysis/Convex/GriffithsLemma.lean, revision
dc1d3820af6e443c09bd1177ec3e409cf0640d5c. -/
theorem slope_limit_of_convex {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ}
    {g : ℝ → ℝ} {β d : ℝ} {values : ι → ℝ}
    (hc : ∀ i, ConvexOn ℝ univ (f i))
    (ht : ∀ t, Tendsto (fun i => f i t) l (𝓝 (g t)))
    (hd : ∀ i, HasDerivAt (f i) (values i) β)
    (hg : HasDerivAt g d β) :
    Tendsto values l (𝓝 d) := by
  have hs (x y : ℝ) : Tendsto (fun i => slope (f i) x y) l (𝓝 (slope g x y)) := by
    simp only [slope_def_field]
    exact ((ht y).sub (ht x)).div_const _
  have hsβ := hasDerivAt_iff_tendsto_slope.mp hg
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    have hleft := hsβ.mono_left (nhdsLT_le_nhdsNE β)
    obtain ⟨x, hxr, hx⟩ := ((hleft.eventually (lt_mem_nhds hr)).and self_mem_nhdsWithin).exists
    rw [slope_comm] at hxr
    filter_upwards [(hs x β).eventually (lt_mem_nhds hxr)] with i hi
    exact lt_of_lt_of_le hi ((hc i).slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) hx (hd i))
  · intro r hr
    have hright := hsβ.mono_left (nhdsGT_le_nhdsNE β)
    obtain ⟨y, hyr, hy⟩ := ((hright.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
    filter_upwards [(hs β y).eventually (gt_mem_nhds hyr)] with i hi
    exact lt_of_le_of_lt ((hc i).le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hy (hd i)) hi

/-- Adding the same smooth normalization to every function restores convexity.
Subtract its derivative only after passing to the limit. -/
theorem normalized_derivative_limit {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℝ} {F A : ℝ → ℝ} {β c : ℝ} {R : ι → ℝ}
    (hc : ∀ i, ConvexOn ℝ univ (fun t => f i t + A t))
    (ht : ∀ t, Tendsto (fun i => f i t) l (𝓝 (F t)))
    (hd : ∀ i, HasDerivAt (f i) (-c * R i) β)
    (ha : DifferentiableAt ℝ A β) (hg : DifferentiableAt ℝ F β)
    (h : c ≠ 0) :
    Tendsto R l (𝓝 (-deriv F β / c)) := by
  have hlim : Tendsto (fun i => -c * R i + deriv A β) l (𝓝 (deriv F β + deriv A β)) :=
    slope_limit_of_convex hc (fun t => (ht t).add_const (A t))
      (fun i => (hd i).add ha.hasDerivAt) (hg.hasDerivAt.add ha.hasDerivAt)
  have hfinal := ((hlim.sub_const (deriv A β)).neg).div_const c
  simp only [add_sub_cancel_right, neg_mul, neg_neg, mul_div_cancel_left₀ _ h] at hfinal
  exact hfinal

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
