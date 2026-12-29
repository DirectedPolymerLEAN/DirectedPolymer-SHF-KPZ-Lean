module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartOrth
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


/-- Summation by parts in a form covering both bounded and divergent
cumulative overlaps. The premise concerns only the ordered partial sums. -/
theorem normalized_sum_bound (I X : ℕ → ℝ) (hn : ∀ n, 0 ≤ I n) (L : ℝ)
    (ht : Tendsto (fun N => ∑ n ∈ Finset.range N,
      (1 + ∑ i ∈ Finset.range (n+1), I i)⁻¹ * X n) atTop (𝓝 L))
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ N in atTop, |∑ n ∈ Finset.range N, X n| ≤
      K + 2 * ε * (1 + ∑ i ∈ Finset.range N, I i) := by
  let d := fun (n : ℕ) => 1 + ∑ i ∈ Finset.range n, I i
  let r := fun (n : ℕ) => (∑ i ∈ Finset.range n, (d (i+1))⁻¹ * X i) - L
  let T := fun (n : ℕ) => (∑ i ∈ Finset.range n, X i) - d n * r n
  have hd n : 0 < d n := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hn i)
  have hstep (n) : T (n+1) = T n - I n * r n := by
    have hr : r (n+1) = r n + (d (n+1))⁻¹ * X n := by
      dsimp only [r]
      rw [Finset.sum_range_succ]; ring
    have hd' : d (n+1) = d n + I n := by dsimp only [d]; rw [Finset.sum_range_succ,add_assoc]
    dsimp only [T]
    rw [Finset.sum_range_succ,hr,mul_add,mul_inv_cancel_left₀ (hd _).ne',hd']
    ring
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht ε he)
  have hb (n) (h : m ≤ n) : |r n| ≤ ε := by
    have h' := hm n h
    rw [Real.dist_eq] at h'
    exact h'.le
  have hT (n) (h : m ≤ n) : |T n| ≤ |T m| + ε * d n := by
    induction n, h using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (mul_pos he (hd m)).le
    | succ i hi ih =>
      rw [hstep]
      have hdi : d (i+1) = d i + I i := by dsimp only [d]; rw [Finset.sum_range_succ,add_assoc]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (hn i),hdi]
      linarith only [ih,mul_le_mul_of_nonneg_left (hb i hi) (hn i)]
  refine ⟨|T m|,eventually_atTop.2 ⟨m,?_⟩⟩
  intro N hN
  change |∑ n ∈ Finset.range N, X n| ≤ |T m| + 2 * ε * d N
  rw [show (∑ n ∈ Finset.range N, X n) = T N + d N * r N from (sub_add_cancel _ _).symm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (hd N)]
  linarith only [hT N hN, mul_le_mul_of_nonneg_left (hb N hN) (hd N).le]


/-- On finite cumulative overlap the weights stay bounded away from zero.
Undo the normalization in the squares by comparison. -/
theorem remove_normalization (I X : ℕ → ℝ) (hn : ∀ n, 0 ≤ I n) (hi : Summable I)
    (hs : Summable (fun n => ((1 + ∑ i ∈ Finset.range (n+1), I i)⁻¹ * X n)^2)) :
    Summable (fun n => X n^2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _
    (hs.mul_left ((1 + ∑' i, I i) ^ 2))
  intro n
  let d := 1 + ∑ i ∈ Finset.range (n+1), I i
  have hd : 0 < d := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hn i)
  have hle : d ≤ 1 + ∑' i, I i := add_le_add_right
    (hi.sum_le_tsum _ (fun i _ => hn i)) _
  calc
    _ = d^2 * (d⁻¹ * X n)^2 := by rw [← mul_pow,mul_inv_cancel_left₀ hd.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hle _) (sq_nonneg _)

/-- A bounded cumulative variance and the bounded partial sums of the
relative increments prevent a positive product from tending to zero. -/
theorem product_not_zero (I W : ℕ → ℝ) (hn : ∀ n, 0 ≤ I n) (hp : ∀ n, 0 < W n)
    (hi : Summable I)
    (h : let X := fun n => W (n+1) / W n - 1
      Summable (fun n => ((1 + ∑ i ∈ Finset.range (n+1), I i)⁻¹ * X n)^2) ∧
        ∃ L : ℝ, Tendsto (fun N => ∑ n ∈ Finset.range N,
          (1 + ∑ i ∈ Finset.range (n+1), I i)⁻¹ * X n) atTop (𝓝 L)) :
    ¬ Tendsto W atTop (𝓝 0) := by
  let X := fun n => W (n+1) / W n - 1
  have hs := remove_normalization I X hn hi h.1
  obtain ⟨L,hL⟩ := h.2
  obtain ⟨K,hK⟩ := normalized_sum_bound I X hn L hL (ε := 1) one_pos
  let T := fun (n : ℕ) => ∑ i ∈ Finset.range n, X i
  let V := fun (n : ℕ) => ∑ i ∈ Finset.range n, X i ^ 2
  have hb : ∀ᶠ n in atTop, X n ^ 2 < 1/4 := hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num))
  obtain ⟨m,hm⟩ := eventually_atTop.1 hb
  let c := Real.log (W m) - T m + V m
  have hc (n) (h' : m ≤ n) : c ≤ Real.log (W n) - T n + V n := by
    induction n, h' using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi' ih =>
      have ht : -X i ≤ 1/2 := by nlinarith only [hm i hi']
      have hg := PredictiveOverlapAndSecondMoments.log_one_sub ht
      rw [show 1 - -X i = W (i+1) / W i by dsimp [X]; ring,
        Real.log_div (hp _).ne' (hp _).ne'] at hg
      have h₁ : T (i+1) = T i + X i := Finset.sum_range_succ _ _
      have h₂ : V (i+1) = V i + X i ^ 2 := Finset.sum_range_succ _ _
      rw [h₁,h₂]
      linarith only [ih,hg]
  let b := c - (K + 2 * 1 * (1 + ∑' i, I i)) - (∑' i, X i ^ 2)
  intro hw
  obtain ⟨n,⟨h1,h2⟩,h3⟩ := ((hK.and (eventually_ge_atTop m)).and
    (hw.eventually (gt_mem_nhds (Real.exp_pos b)))).exists
  have hv : V n ≤ ∑' i, X i ^ 2 := hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have ht : -(K + 2 * 1 * (1 + ∑ i ∈ Finset.range n, I i)) ≤ T n := (abs_le.mp h1).1
  have hlt : Real.log (W n) < b := (Real.log_lt_iff_lt_exp (hp n)).mpr h3
  dsimp only [b] at hlt
  linarith only [hlt,ht,hv,hc n h2,hi.sum_le_tsum (Finset.range n) (fun i _ => hn i)]

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
