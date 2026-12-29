module
/- Adapted from The Formal Papers Authors, PaperLib/Probability/ConvexOrder/CallOption.lean,
Google DeepMind formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819.
Apache-2.0. See docs/review-packets/polymer-comparisons-v1-2026-12-18/PaperLib-LICENSE.txt.
Selected real-law proof dependencies, local namespace and import, mesh variable renamed,
and the NNReal norm spelling for Mathlib 4.35. -/

public import DirectedPolymer.PolymerComparisons.Providers.Support.OrderBasic

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace DirectedPolymer.Internal.PolymerComparisons.Order

/-! ### Stop-loss call payoff, call-option price transform, and potential function -/

section CallPayoffAndPotential

/-- Stop-loss call payoff `(y - x)⁺ = max (y - x) 0` at strike `x` and state `y`. -/
def callPayoff (x y : ℝ) : ℝ := max (y - x) 0

/-- Definitional unfolding of `DirectedPolymer.Internal.PolymerComparisons.Order.callPayoff`. -/
lemma callPayoff_def (x : ℝ) : callPayoff x = fun y ↦ max (y - x) 0 := by rfl

/-- Evaluation formula for `DirectedPolymer.Internal.PolymerComparisons.Order.callPayoff`. -/
@[simp, grind =]
lemma callPayoff_apply (x y : ℝ) : callPayoff x y = max (y - x) 0 := by rfl

/-- For all `x, y : ℝ`, the stop-loss call payoff `callPayoff x y` is nonnegative. -/
lemma callPayoff_nonneg (x y : ℝ) : 0 ≤ callPayoff x y := le_max_right (y - x) 0

/-- At strike equal to state, `callPayoff x x = 0`. -/
lemma callPayoff_self (x : ℝ) : callPayoff x x = 0 := by simp [callPayoff_apply]

/-- When `y ≤ x`, the stop-loss call payoff `callPayoff x y` vanishes. -/
lemma callPayoff_of_le {x y : ℝ} (h : y ≤ x) : callPayoff x y = 0 :=
  max_eq_right (sub_nonpos.mpr h)

/-- When `x ≤ y`, the stop-loss call payoff `callPayoff x y` equals `y - x`. -/
lemma callPayoff_of_ge {x y : ℝ} (h : x ≤ y) : callPayoff x y = y - x :=
  max_eq_left (sub_nonneg.mpr h)

/-- For all `x, y : ℝ`, `y - x ≤ callPayoff x y`. -/
lemma sub_le_callPayoff (x y : ℝ) : y - x ≤ callPayoff x y := le_max_left (y - x) 0

/-- Pointwise affine decomposition `|y - x| = x - y + 2 * callPayoff x y` for all `x, y : ℝ`. -/
theorem abs_sub_eq_add_two_mul_callPayoff (x y : ℝ) :
    |y - x| = x - y + 2 * callPayoff x y := by
  rcases le_total y x with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), callPayoff_of_le h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), callPayoff_of_ge h]; ring

/-- Pointwise representation `callPayoff x y = (|y - x| + (y - x)) / 2` for all `x, y : ℝ`. -/
theorem callPayoff_eq_half_abs_sub_add_sub (x y : ℝ) :
    callPayoff x y = (|y - x| + (y - x)) / 2 := by
  linarith [abs_sub_eq_add_two_mul_callPayoff x y]

/-- For fixed state `y : ℝ`, the strike map `x ↦ callPayoff x y` is `1`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_one_callPayoff_left (y : ℝ) : LipschitzWith 1 (fun x ↦ callPayoff x y) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  simp only [callPayoff_apply, NNReal.coe_one, one_mul, Real.dist_eq]
  have hsub : (y - x₁) - (y - x₂) = -(x₁ - x₂) := by ring
  exact (abs_max_sub_max_le_abs (y - x₁) (y - x₂) 0).trans_eq (by rw [hsub, abs_neg])

/-- For fixed strike `x : ℝ`, the state map `y ↦ callPayoff x y` is `1`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_one_callPayoff_right (x : ℝ) : LipschitzWith 1 (callPayoff x) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simp only [callPayoff_apply, NNReal.coe_one, one_mul, Real.dist_eq]
  have hsub : (y₁ - x) - (y₂ - x) = y₁ - y₂ := by ring
  exact (abs_max_sub_max_le_abs (y₁ - x) (y₂ - x) 0).trans_eq (by rw [hsub])

/-- For fixed `y : ℝ`, the distance map `x ↦ |y - x|` is `1`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_one_abs_sub_left (y : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ |y - x|) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hsub : (y - x₁) - (y - x₂) = -(x₁ - x₂) := by ring
  exact (abs_abs_sub_abs_le_abs_sub (y - x₁) (y - x₂)).trans_eq (by rw [hsub, abs_neg])

/-- For fixed `x : ℝ`, the distance map `y ↦ |y - x|` is `1`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_one_abs_sub_right (x : ℝ) : LipschitzWith 1 (fun y : ℝ ↦ |y - x|) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hsub : (y₁ - x) - (y₂ - x) = y₁ - y₂ := by ring
  exact (abs_abs_sub_abs_le_abs_sub (y₁ - x) (y₂ - x)).trans_eq (by rw [hsub])

/-- For fixed state `y : ℝ`, the strike map `x ↦ callPayoff x y` is convex on `Set.univ`. -/
lemma convexOn_callPayoff_left (y : ℝ) : ConvexOn ℝ Set.univ (fun x ↦ callPayoff x y) :=
  ((convexOn_const y convex_univ).sub (concaveOn_id convex_univ)).sup (convexOn_const 0 convex_univ)

/-- For fixed strike `x : ℝ`, the state map `y ↦ callPayoff x y` is convex on `Set.univ`. -/
lemma convexOn_callPayoff_right (x : ℝ) : ConvexOn ℝ Set.univ (callPayoff x) :=
  ((convexOn_id convex_univ).sub (concaveOn_const x convex_univ)).sup (convexOn_const 0 convex_univ)

/-- For fixed `y : ℝ`, the map `x ↦ |y - x|` is convex on `Set.univ`. -/
lemma convexOn_abs_sub_left (y : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |y - x|) := by
  have heq : (fun x : ℝ ↦ |y - x|) = fun x ↦ max (y - x) (x - y) := by
    ext x; rw [abs_eq_max_neg, neg_sub]
  rw [heq]
  exact ((convexOn_const y convex_univ).sub (concaveOn_id convex_univ)).sup
    ((convexOn_id convex_univ).sub (concaveOn_const y convex_univ))

/-- For fixed `x : ℝ`, the map `y ↦ |y - x|` is convex on `Set.univ`. -/
lemma convexOn_abs_sub_right (x : ℝ) : ConvexOn ℝ Set.univ (fun y : ℝ ↦ |y - x|) := by
  have heq : (fun y : ℝ ↦ |y - x|) = fun y ↦ max (y - x) (x - y) := by
    ext y; rw [abs_eq_max_neg, neg_sub]
  rw [heq]
  exact ((convexOn_id convex_univ).sub (concaveOn_const x convex_univ)).sup
    ((convexOn_const x convex_univ).sub (concaveOn_id convex_univ))

/-- Under any finite Borel measure `μ` on `ℝ` with integrable identity, `callPayoff x` is
`μ`-integrable for every strike `x : ℝ`. -/
lemma integrable_callPayoff_of_integrable_id {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) : Integrable (callPayoff x) μ :=
  integrable_of_lipschitzWith_of_integrable_id hμ (lipschitzWith_one_callPayoff_right x)

/-- Under any finite Borel measure `μ` on `ℝ` with integrable identity, `y ↦ |y - x|` is
`μ`-integrable for every `x : ℝ`. -/
lemma integrable_abs_sub_of_integrable_id {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) : Integrable (fun y ↦ |y - x|) μ :=
  integrable_of_lipschitzWith_of_integrable_id hμ (lipschitzWith_one_abs_sub_right x)

/-- Call-option price transform `C_μ(x) = ∫ y, callPayoff x y ∂μ` at strike `x`. -/
noncomputable def callPriceMeasure (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ y, callPayoff x y ∂μ

/-- Definitional unfolding of `DirectedPolymer.Internal.PolymerComparisons.Order.callPriceMeasure`. -/
lemma callPriceMeasure_def (μ : Measure ℝ) :
    callPriceMeasure μ = fun x ↦ ∫ y, callPayoff x y ∂μ := by rfl

/-- Evaluation formula for `DirectedPolymer.Internal.PolymerComparisons.Order.callPriceMeasure`. -/
@[simp, grind =]
lemma callPriceMeasure_apply (μ : Measure ℝ) (x : ℝ) :
    callPriceMeasure μ x = ∫ y, callPayoff x y ∂μ := by rfl

end CallPayoffAndPotential

/-! ### Call-option convex order and forward implications -/

section CallConvexOrder

/-- Two Borel measures `μ` and `ν` on `ℝ` stand in the **call-option convex order**
(`IsCallConvexOrder μ ν`) if the identity map and all stop-loss call payoffs `callPayoff K`
(`K : ℝ`) are integrable under both `μ` and `ν`, `∫ y, y ∂μ = ∫ y, y ∂ν`, and
`callPriceMeasure μ K ≤ callPriceMeasure ν K` holds for every `K : ℝ`. -/
def IsCallConvexOrder (μ ν : Measure ℝ) : Prop :=
  Integrable id μ ∧ Integrable id ν ∧
    (∀ K : ℝ, Integrable (callPayoff K) μ) ∧ (∀ K : ℝ, Integrable (callPayoff K) ν) ∧
    (∫ y, y ∂μ = ∫ y, y ∂ν) ∧ ∀ K : ℝ, callPriceMeasure μ K ≤ callPriceMeasure ν K

/-- Unfolding characterization of `DirectedPolymer.Internal.PolymerComparisons.Order.IsCallConvexOrder` on `Measure ℝ`. -/
@[grind =]
lemma isCallConvexOrder_def {μ ν : Measure ℝ} :
    IsCallConvexOrder μ ν ↔
      Integrable id μ ∧ Integrable id ν ∧
        (∀ K : ℝ, Integrable (callPayoff K) μ) ∧ (∀ K : ℝ, Integrable (callPayoff K) ν) ∧
        (∫ y, y ∂μ = ∫ y, y ∂ν) ∧ ∀ K : ℝ, callPriceMeasure μ K ≤ callPriceMeasure ν K := by
  rfl

/-- The left measure in `IsCallConvexOrder μ ν` has integrable identity map. -/
lemma IsCallConvexOrder.integrable_left {μ ν : Measure ℝ} (h : IsCallConvexOrder μ ν) :
    Integrable id μ := h.1

/-- The right measure in `IsCallConvexOrder μ ν` has integrable identity map. -/
lemma IsCallConvexOrder.integrable_right {μ ν : Measure ℝ} (h : IsCallConvexOrder μ ν) :
    Integrable id ν := h.2.1

/-- Every call payoff `callPayoff K` is integrable under the left measure in
`IsCallConvexOrder μ ν`. -/
lemma IsCallConvexOrder.integrable_callPayoff_left {μ ν : Measure ℝ}
    (h : IsCallConvexOrder μ ν) (K : ℝ) : Integrable (callPayoff K) μ := h.2.2.1 K

/-- Every call payoff `callPayoff K` is integrable under the right measure in
`IsCallConvexOrder μ ν`. -/
lemma IsCallConvexOrder.integrable_callPayoff_right {μ ν : Measure ℝ}
    (h : IsCallConvexOrder μ ν) (K : ℝ) : Integrable (callPayoff K) ν := h.2.2.2.1 K

/-- Measures related by `IsCallConvexOrder μ ν` have equal first moments. -/
lemma IsCallConvexOrder.integral_id_eq {μ ν : Measure ℝ} (h : IsCallConvexOrder μ ν) :
    ∫ y, y ∂μ = ∫ y, y ∂ν := h.2.2.2.2.1

/-- Pointwise dominance of call-price transforms under `IsCallConvexOrder μ ν`. -/
lemma IsCallConvexOrder.callPriceMeasure_le {μ ν : Measure ℝ} (h : IsCallConvexOrder μ ν)
    (K : ℝ) : callPriceMeasure μ K ≤ callPriceMeasure ν K := h.2.2.2.2.2 K

/-- For finite Borel measures `μ` and `ν` on `ℝ`, `IsCallConvexOrder μ ν` holds iff both measures
have integrable identity, equal means, and `callPriceMeasure μ K ≤ callPriceMeasure ν K`. -/
@[simp, grind =]
theorem isCallConvexOrder_iff {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsCallConvexOrder μ ν ↔
      Integrable id μ ∧ Integrable id ν ∧ (∫ y, y ∂μ = ∫ y, y ∂ν) ∧
        ∀ K : ℝ, callPriceMeasure μ K ≤ callPriceMeasure ν K :=
  ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, h.integral_id_eq, h.callPriceMeasure_le⟩,
    fun ⟨hμ, hν, hm, hc⟩ ↦ isCallConvexOrder_def.mpr
      ⟨hμ, hν, integrable_callPayoff_of_integrable_id hμ,
        integrable_callPayoff_of_integrable_id hν, hm, hc⟩⟩

theorem IsConvexOrderLe.callPriceMeasure_le {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : IsConvexOrderLe μ ν) (K : ℝ) :
    callPriceMeasure μ K ≤ callPriceMeasure ν K :=
  h.integral_le (convexOn_callPayoff_right K)
    (integrable_callPayoff_of_integrable_id h.integrable_left K)
    (integrable_callPayoff_of_integrable_id h.integrable_right K)
theorem IsConvexOrderLe.isCallConvexOrder {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : IsConvexOrderLe μ ν) : IsCallConvexOrder μ ν :=
  isCallConvexOrder_iff.mpr
    ⟨h.integrable_left, h.integrable_right, h.integral_id_eq, h.callPriceMeasure_le⟩

end CallConvexOrder

/-! ### Uniform-mesh secant envelopes and call-hinge approximations -/

section SecantCallHinge

/-- Uniform mesh node `x_k = x₀ + k * hstep` at index `k : ℕ`. -/
def secantNode (x₀ hstep : ℝ) (k : ℕ) : ℝ := x₀ + (k : ℝ) * hstep

/-- Definitional unfolding of `DirectedPolymer.Internal.PolymerComparisons.Order.secantNode`. -/
lemma secantNode_def (x₀ hstep : ℝ) : secantNode x₀ hstep = fun k : ℕ ↦ x₀ + (k : ℝ) * hstep := by rfl

/-- Evaluation formula for `DirectedPolymer.Internal.PolymerComparisons.Order.secantNode`. -/
@[simp, grind =]
lemma secantNode_apply (x₀ hstep : ℝ) (k : ℕ) : secantNode x₀ hstep k = x₀ + (k : ℝ) * hstep := by rfl

/-- Forward difference slope `(f (x_{k+1}) - f (x_k)) / hstep` on `[x_k, x_{k+1}]` (`0` if `hstep = 0`). -/
noncomputable def secantSlope (f : ℝ → ℝ) (x₀ hstep : ℝ) (k : ℕ) : ℝ :=
  (f (secantNode x₀ hstep (k + 1)) - f (secantNode x₀ hstep k)) / hstep

/-- Definitional unfolding of `DirectedPolymer.Internal.PolymerComparisons.Order.secantSlope`. -/
lemma secantSlope_def (f : ℝ → ℝ) (x₀ hstep : ℝ) :
    secantSlope f x₀ hstep =
      fun k : ℕ ↦ (f (secantNode x₀ hstep (k + 1)) - f (secantNode x₀ hstep k)) / hstep := by rfl

/-- Evaluation formula for `DirectedPolymer.Internal.PolymerComparisons.Order.secantSlope`. -/
@[simp, grind =]
lemma secantSlope_apply (f : ℝ → ℝ) (x₀ hstep : ℝ) (k : ℕ) :
    secantSlope f x₀ hstep k = (f (secantNode x₀ hstep (k + 1)) - f (secantNode x₀ hstep k)) / hstep := by rfl

/-- The `k`-th secant line `ℓ_k(y) = f(x_k) + s_k * (y - x_k)` of `f` on `x_k = x₀ + k * hstep`. -/
noncomputable def secantLine (f : ℝ → ℝ) (x₀ hstep : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  f (secantNode x₀ hstep k) + secantSlope f x₀ hstep k * (y - secantNode x₀ hstep k)

/-- Definitional unfolding of `DirectedPolymer.Internal.PolymerComparisons.Order.secantLine`. -/
lemma secantLine_def (f : ℝ → ℝ) (x₀ hstep : ℝ) (k : ℕ) :
    secantLine f x₀ hstep k =
      fun y ↦ f (secantNode x₀ hstep k) + secantSlope f x₀ hstep k * (y - secantNode x₀ hstep k) := by rfl

/-- Evaluation formula for `DirectedPolymer.Internal.PolymerComparisons.Order.secantLine`. -/
@[simp, grind =]
lemma secantLine_apply (f : ℝ → ℝ) (x₀ hstep : ℝ) (k : ℕ) (y : ℝ) :
    secantLine f x₀ hstep k y =
      f (secantNode x₀ hstep k) + secantSlope f x₀ hstep k * (y - secantNode x₀ hstep k) := by rfl

/-- Pointwise envelope `M_N(y) = max_{0 ≤ j ≤ N} ℓ_j(y)` of the first `N + 1` secant lines of `f`.
-/
noncomputable def secantMax (f : ℝ → ℝ) (x₀ hstep : ℝ) : ℕ → ℝ → ℝ
  | 0, y => secantLine f x₀ hstep 0 y
  | m + 1, y => max (secantMax f x₀ hstep m y) (secantLine f x₀ hstep (m + 1) y)

/-- Recursive characterization of `DirectedPolymer.Internal.PolymerComparisons.Order.secantMax`. -/
lemma secantMax_def (f : ℝ → ℝ) (x₀ hstep : ℝ) :
    secantMax f x₀ hstep = Nat.rec (fun y ↦ secantLine f x₀ hstep 0 y)
      (fun m ih y ↦ max (ih y) (secantLine f x₀ hstep (m + 1) y)) := by
  ext N y; induction N with
  | zero => rfl
  | succ m ih => exact congrArg (max · (secantLine f x₀ hstep (m + 1) y)) ih

/-- Base case `secantMax f x₀ hstep 0 y = secantLine f x₀ hstep 0 y`. -/
@[simp, grind =]
lemma secantMax_zero (f : ℝ → ℝ) (x₀ hstep y : ℝ) :
    secantMax f x₀ hstep 0 y = secantLine f x₀ hstep 0 y := by rfl

/-- Inductive step for `DirectedPolymer.Internal.PolymerComparisons.Order.secantMax`. -/
@[simp, grind =]
lemma secantMax_succ (f : ℝ → ℝ) (x₀ hstep : ℝ) (m : ℕ) (y : ℝ) :
    secantMax f x₀ hstep (m + 1) y = max (secantMax f x₀ hstep m y) (secantLine f x₀ hstep (m + 1) y) := by rfl

/-- Call-hinge expansion `h_N(y) = ℓ₀(y) + ∑ k ∈ range N, (s_{k+1} - s_k) * callPayoff x_{k+1} y`.
-/
noncomputable def callHingeApprox (f : ℝ → ℝ) (x₀ hstep : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  secantLine f x₀ hstep 0 y + ∑ k ∈ Finset.range N,
    (secantSlope f x₀ hstep (k + 1) - secantSlope f x₀ hstep k) * callPayoff (secantNode x₀ hstep (k + 1)) y

/-- Definitional unfolding of `DirectedPolymer.Internal.PolymerComparisons.Order.callHingeApprox`. -/
lemma callHingeApprox_def (f : ℝ → ℝ) (x₀ hstep : ℝ) (N : ℕ) :
    callHingeApprox f x₀ hstep N = fun y ↦ secantLine f x₀ hstep 0 y + ∑ k ∈ Finset.range N,
      (secantSlope f x₀ hstep (k + 1) - secantSlope f x₀ hstep k) *
        callPayoff (secantNode x₀ hstep (k + 1)) y := by rfl

/-- Evaluation formula for `DirectedPolymer.Internal.PolymerComparisons.Order.callHingeApprox`. -/
@[simp, grind =]
lemma callHingeApprox_apply (f : ℝ → ℝ) (x₀ hstep : ℝ) (N : ℕ) (y : ℝ) :
    callHingeApprox f x₀ hstep N y = secantLine f x₀ hstep 0 y + ∑ k ∈ Finset.range N,
      (secantSlope f x₀ hstep (k + 1) - secantSlope f x₀ hstep k) *
        callPayoff (secantNode x₀ hstep (k + 1)) y := by rfl

private lemma secantNode_mono {x₀ hstep : ℝ} (hhstep : 0 ≤ hstep) {j k : ℕ} (hjk : j ≤ k) :
    secantNode x₀ hstep j ≤ secantNode x₀ hstep k := by
  rw [secantNode_apply, secantNode_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hhstep) x₀

private lemma secantNode_succ_sub (x₀ hstep : ℝ) (k : ℕ) :
    secantNode x₀ hstep (k + 1) - secantNode x₀ hstep k = hstep := by
  rw [secantNode_apply, secantNode_apply]; push_cast; ring

private lemma secantLine_succ_sub (f : ℝ → ℝ) (x₀ : ℝ) {hstep : ℝ} (hhstep : hstep ≠ 0) (k : ℕ) (y : ℝ) :
    secantLine f x₀ hstep (k + 1) y - secantLine f x₀ hstep k y =
      (secantSlope f x₀ hstep (k + 1) - secantSlope f x₀ hstep k) * (y - secantNode x₀ hstep (k + 1)) := by
  have hfk1 : f (secantNode x₀ hstep (k + 1)) - f (secantNode x₀ hstep k) = secantSlope f x₀ hstep k * hstep := by
    rw [secantSlope_apply]; exact (div_mul_cancel₀ _ hhstep).symm
  rw [secantLine_apply, secantLine_apply]
  calc (f (secantNode x₀ hstep (k + 1)) + secantSlope f x₀ hstep (k + 1) * (y - secantNode x₀ hstep (k + 1))) -
        (f (secantNode x₀ hstep k) + secantSlope f x₀ hstep k * (y - secantNode x₀ hstep k))
      = (f (secantNode x₀ hstep (k + 1)) - f (secantNode x₀ hstep k)) -
          secantSlope f x₀ hstep k * (secantNode x₀ hstep (k + 1) - secantNode x₀ hstep k) +
          (secantSlope f x₀ hstep (k + 1) - secantSlope f x₀ hstep k) * (y - secantNode x₀ hstep (k + 1)) := by
        ring
    _ = (secantSlope f x₀ hstep (k + 1) - secantSlope f x₀ hstep k) * (y - secantNode x₀ hstep (k + 1)) := by
        rw [hfk1, secantNode_succ_sub]; ring

private lemma secantSlope_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x₀ : ℝ) {hstep : ℝ}
    (hhstep : 0 < hstep) (k : ℕ) :
    secantSlope f x₀ hstep k ≤ secantSlope f x₀ hstep (k + 1) := by
  have hx0 : secantNode x₀ hstep k < secantNode x₀ hstep (k + 1) := by linarith [secantNode_succ_sub x₀ hstep k]
  have hx1 : secantNode x₀ hstep (k + 1) < secantNode x₀ hstep (k + 2) := by
    linarith [secantNode_succ_sub x₀ hstep (k + 1)]
  have hsec := hf.secant_mono (a := secantNode x₀ hstep (k + 1)) (x := secantNode x₀ hstep k)
    (y := secantNode x₀ hstep (k + 2)) trivial trivial trivial hx0.ne hx1.ne' (hx0.le.trans hx1.le)
  have hd1 : secantNode x₀ hstep k - secantNode x₀ hstep (k + 1) = -hstep := by
    linarith [secantNode_succ_sub x₀ hstep k]
  rw [hd1, secantNode_succ_sub x₀ hstep (k + 1), div_neg, ← neg_div, neg_sub] at hsec
  rwa [secantSlope_apply, secantSlope_apply]

private lemma secantMax_eq_secantLine_of_node_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x₀ hstep : ℝ} (hhstep : 0 < hstep) :
    ∀ (m : ℕ) {y : ℝ}, secantNode x₀ hstep m ≤ y → secantMax f x₀ hstep m y = secantLine f x₀ hstep m y
  | 0, _, _ => rfl
  | m + 1, y, hy => by
    rw [secantMax_succ, secantMax_eq_secantLine_of_node_le hf hhstep m
      ((secantNode_mono hhstep.le (Nat.le_succ m)).trans hy)]
    have hdiff := secantLine_succ_sub f x₀ hhstep.ne' m y
    have hnn := mul_nonneg (sub_nonneg.mpr (secantSlope_mono hf x₀ hhstep m)) (sub_nonneg.mpr hy)
    exact max_eq_right (by linarith)

/-- For any convex function `f : ℝ → ℝ` on `Set.univ` and positive step `hstep > 0`, the call-hinge
expansion `callHingeApprox f x₀ hstep N` coincides pointwise with `secantMax f x₀ hstep N`. -/
theorem callHingeApprox_eq_secantMax {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x₀ hstep : ℝ} (hhstep : 0 < hstep) :
    ∀ (N : ℕ) (y : ℝ), callHingeApprox f x₀ hstep N y = secantMax f x₀ hstep N y
  | 0, y => by simp [callHingeApprox_apply]
  | m + 1, y => by
    have hrec : callHingeApprox f x₀ hstep (m + 1) y = callHingeApprox f x₀ hstep m y +
        (secantSlope f x₀ hstep (m + 1) - secantSlope f x₀ hstep m) *
          callPayoff (secantNode x₀ hstep (m + 1)) y := by
      simp [callHingeApprox_apply, Finset.sum_range_succ, add_assoc]
    rw [hrec, callHingeApprox_eq_secantMax hf hhstep m y, secantMax_succ]
    have hslope : 0 ≤ secantSlope f x₀ hstep (m + 1) - secantSlope f x₀ hstep m :=
      sub_nonneg.mpr (secantSlope_mono hf x₀ hhstep m)
    have hdiff := secantLine_succ_sub f x₀ hhstep.ne' m y
    rcases le_total y (secantNode x₀ hstep (m + 1)) with hy | hy
    · rw [callPayoff_of_le hy, mul_zero, add_zero, eq_comm]
      have hself : secantLine f x₀ hstep m y ≤ secantMax f x₀ hstep m y := by
        cases m with | zero => exact le_rfl | succ _ => exact le_max_right _ _
      have hnp := mul_nonpos_of_nonneg_of_nonpos hslope (sub_nonpos.mpr hy)
      exact max_eq_left ((by linarith : secantLine f x₀ hstep (m + 1) y ≤ secantLine f x₀ hstep m y).trans
        hself)
    · rw [secantMax_eq_secantLine_of_node_le hf hhstep m
        ((secantNode_mono hhstep.le (Nat.le_succ m)).trans hy),
        callPayoff_of_ge hy, ← hdiff]
      have hnn := mul_nonneg hslope (sub_nonneg.mpr hy)
      rw [max_eq_right (by linarith : secantLine f x₀ hstep m y ≤ secantLine f x₀ hstep (m + 1) y)]; ring

private lemma lipschitzWith_secantLine {f : ℝ → ℝ} {K : ℝ≥0} (hlip : LipschitzWith K f)
    (x₀ : ℝ) {hstep : ℝ} (hhstep : 0 < hstep) (k : ℕ) : LipschitzWith K (secantLine f x₀ hstep k) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  have hf_lip : |f (secantNode x₀ hstep (k + 1)) - f (secantNode x₀ hstep k)| ≤ (K : ℝ) * hstep := by
    simpa only [Real.dist_eq, secantNode_succ_sub, abs_of_pos hhstep] using
      hlip.dist_le_mul (secantNode x₀ hstep (k + 1)) (secantNode x₀ hstep k)
  have hslope_le : |secantSlope f x₀ hstep k| ≤ K := by
    rw [secantSlope_apply, abs_div, abs_of_pos hhstep, div_le_iff₀ hhstep]; exact hf_lip
  simp only [Real.dist_eq, secantLine_apply]
  have hsub : (f (secantNode x₀ hstep k) + secantSlope f x₀ hstep k * (y₁ - secantNode x₀ hstep k)) -
      (f (secantNode x₀ hstep k) + secantSlope f x₀ hstep k * (y₂ - secantNode x₀ hstep k)) =
      secantSlope f x₀ hstep k * (y₁ - y₂) := by ring
  rw [hsub, abs_mul]; exact mul_le_mul_of_nonneg_right hslope_le (abs_nonneg _)

/-- For any `K`-Lipschitz convex function `f : ℝ → ℝ` on `Set.univ` and positive step `hstep > 0`, the
call-hinge approximation `callHingeApprox f x₀ hstep N` is `K`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_callHingeApprox {f : ℝ → ℝ} {K : ℝ≥0} (hf : ConvexOn ℝ Set.univ f)
    (hlip : LipschitzWith K f) {x₀ hstep : ℝ} (hhstep : 0 < hstep) (N : ℕ) :
    LipschitzWith K (callHingeApprox f x₀ hstep N) := by
  have hmax : ∀ m : ℕ, LipschitzWith K (secantMax f x₀ hstep m) := fun m ↦ by
    induction m with
    | zero => exact lipschitzWith_secantLine hlip x₀ hhstep 0
    | succ j ih =>
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      have h1 := ih.dist_le_mul y₁ y₂
      have h2 := (lipschitzWith_secantLine hlip x₀ hhstep (j + 1)).dist_le_mul y₁ y₂
      simp only [Real.dist_eq, secantMax_succ] at h1 h2 ⊢
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)
  rw [funext (callHingeApprox_eq_secantMax hf hhstep N)]; exact hmax N

private lemma secantMax_eq_secantLine_of_mem {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x₀ hstep : ℝ} (hhstep : 0 < hstep) {k : ℕ} {y : ℝ}
    (hy_lo : secantNode x₀ hstep k ≤ y) (hy_hi : y ≤ secantNode x₀ hstep (k + 1)) :
    ∀ {N : ℕ}, k ≤ N → secantMax f x₀ hstep N y = secantLine f x₀ hstep k y
  | 0, hk => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | m + 1, hk => by
    rcases Nat.of_le_succ hk with hkm | rfl
    · have hym : y ≤ secantNode x₀ hstep (m + 1) :=
        hy_hi.trans (secantNode_mono hhstep.le (Nat.add_le_add_right hkm 1))
      have hself : secantLine f x₀ hstep m y ≤ secantMax f x₀ hstep m y := by
        cases m with | zero => exact le_rfl | succ _ => exact le_max_right _ _
      have hdiff := secantLine_succ_sub f x₀ hhstep.ne' m y
      have hnp := mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (secantSlope_mono hf x₀ hhstep m)) (sub_nonpos.mpr hym)
      rw [secantMax_succ, max_eq_left
        ((by linarith : secantLine f x₀ hstep (m + 1) y ≤ secantLine f x₀ hstep m y).trans hself)]
      exact secantMax_eq_secantLine_of_mem hf hhstep hy_lo hy_hi hkm
    · exact secantMax_eq_secantLine_of_node_le hf hhstep (m + 1) hy_lo

/-- On the `k`-th mesh cell `[secantNode x₀ hstep k, secantNode x₀ hstep (k + 1)]` with `k ≤ N`,
`callHingeApprox f x₀ hstep N y` coincides with `secantLine f x₀ hstep k y`. -/
theorem callHingeApprox_eq_secantLine_of_mem {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x₀ hstep : ℝ} (hhstep : 0 < hstep) {k N : ℕ} (hk : k ≤ N) {y : ℝ}
    (hy_lo : secantNode x₀ hstep k ≤ y) (hy_hi : y ≤ secantNode x₀ hstep (k + 1)) :
    callHingeApprox f x₀ hstep N y = secantLine f x₀ hstep k y :=
  (callHingeApprox_eq_secantMax hf hhstep N y).trans
    (secantMax_eq_secantLine_of_mem hf hhstep hy_lo hy_hi hk)

/-- Uniform approximation bound on `[x₀, x_{N+1}]`: for any `K`-Lipschitz convex function
`f : ℝ → ℝ` on `Set.univ`, step `hstep > 0`, `N : ℕ`, and `y ∈ [x₀, secantNode x₀ hstep (N + 1)]`,
`|callHingeApprox f x₀ hstep N y - f y| ≤ 2 * K * hstep`. -/
theorem abs_callHingeApprox_sub_le {f : ℝ → ℝ} {K : ℝ≥0} (hf : ConvexOn ℝ Set.univ f)
    (hlip : LipschitzWith K f) {x₀ hstep : ℝ} (hhstep : 0 < hstep) {N : ℕ} {y : ℝ}
    (hy_lo : x₀ ≤ y) (hy_hi : y ≤ secantNode x₀ hstep (N + 1)) :
    |callHingeApprox f x₀ hstep N y - f y| ≤ 2 * (K : ℝ) * hstep := by
  let k : ℕ := min N ⌊(y - x₀) / hstep⌋₊
  have hy_ge_k : secantNode x₀ hstep k ≤ y := by
    rw [secantNode_apply]
    have hfl : (k : ℝ) ≤ (y - x₀) / hstep :=
      (Nat.cast_le.mpr (min_le_right N _)).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy_lo) hhstep.le))
    have hmul := mul_le_mul_of_nonneg_right hfl hhstep.le
    rwa [div_mul_cancel₀ _ hhstep.ne', le_sub_iff_add_le'] at hmul
  have hy_lt_succ : y ≤ secantNode x₀ hstep (k + 1) := by
    rcases le_or_gt N ⌊(y - x₀) / hstep⌋₊ with hN | hN
    · rwa [show k = N from min_eq_left hN]
    · rw [secantNode_apply, show k = ⌊(y - x₀) / hstep⌋₊ from min_eq_right hN.le]
      have hmul := (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((y - x₀) / hstep)) hhstep).le
      rw [div_mul_cancel₀ _ hhstep.ne', sub_le_iff_le_add'] at hmul
      push_cast; linarith
  rw [callHingeApprox_eq_secantLine_of_mem hf hhstep (min_le_left N _) hy_ge_k hy_lt_succ]
  have hdist : |y - secantNode x₀ hstep k| ≤ hstep :=
    abs_le.mpr ⟨by linarith [secantNode_succ_sub x₀ hstep k], by linarith [secantNode_succ_sub x₀ hstep k]⟩
  have h1 : |secantLine f x₀ hstep k y - f (secantNode x₀ hstep k)| ≤ (K : ℝ) * hstep := by
    have hl := (lipschitzWith_secantLine hlip x₀ hhstep k).dist_le_mul y (secantNode x₀ hstep k)
    have hnode : secantLine f x₀ hstep k (secantNode x₀ hstep k) = f (secantNode x₀ hstep k) := by
      simp [secantLine_apply]
    rw [Real.dist_eq, Real.dist_eq, hnode] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg K))
  have h2 : |f (secantNode x₀ hstep k) - f y| ≤ (K : ℝ) * hstep := by
    have hl := hlip.dist_le_mul (secantNode x₀ hstep k) y
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (secantNode x₀ hstep k) y] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg K))
  calc |secantLine f x₀ hstep k y - f y|
      = |(secantLine f x₀ hstep k y - f (secantNode x₀ hstep k)) + (f (secantNode x₀ hstep k) - f y)| := by
        ring_nf
    _ ≤ |secantLine f x₀ hstep k y - f (secantNode x₀ hstep k)| + |f (secantNode x₀ hstep k) - f y| :=
        abs_add_le _ _
    _ ≤ 2 * (K : ℝ) * hstep := by linarith

/-- Along the expanding mesh `x₀^{(n)} = -(n + 1)`, `hstep_n = 1 / (n + 1)`, and
`N_n = 2 * (n + 1) ^ 2`, the call-hinge approximations
`callHingeApprox f (-(n + 1)) (1 / (n + 1)) (2 * (n + 1) ^ 2) y` of any `K`-Lipschitz convex
function `f : ℝ → ℝ` converge to `f y` as `n → ∞`. -/
theorem tendsto_callHingeApprox {f : ℝ → ℝ} {K : ℝ≥0} (hf : ConvexOn ℝ Set.univ f)
    (hlip : LipschitzWith K f) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ callHingeApprox f (-(n + 1 : ℝ)) (1 / (n + 1 : ℝ)) (2 * (n + 1) ^ 2) y)
      atTop (𝓝 (f y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (max |y| (2 * (K : ℝ) / ε))
  refine ⟨M, fun n hn ↦ ?_⟩
  have hM_le : (M : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hy_abs : |y| < (n : ℝ) + 1 := (le_max_left |y| _).trans_lt (hM.trans_le (by linarith))
  have hhstep_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hy_hi : y ≤ secantNode (-((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) (2 * (n + 1) ^ 2 + 1) := by
    have hmid : (n : ℝ) + 1 =
        secantNode (-((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) (2 * (n + 1) ^ 2) := by
      rw [secantNode_apply]; push_cast; field_simp; ring
    exact (abs_lt.mp hy_abs).2.le.trans
      (hmid.trans_le (secantNode_mono hhstep_pos.le (Nat.le_succ _)))
  rw [Real.dist_eq]
  have herr := abs_callHingeApprox_sub_le hf hlip hhstep_pos (by linarith [(abs_lt.mp hy_abs).1]) hy_hi
  have hkε : 2 * (K : ℝ) / ε < (n : ℝ) + 1 :=
    (le_max_right |y| _).trans_lt (hM.trans_le (by linarith))
  rw [div_lt_iff₀ hε] at hkε
  exact herr.trans_lt (by rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith)

/-- If Borel probability measures `μ` and `ν` on `ℝ` satisfy `IsCallConvexOrder μ ν`, then
`∫ y, callHingeApprox f x₀ hstep N y ∂μ ≤ ∫ y, callHingeApprox f x₀ hstep N y ∂ν` holds for every convex
function `f : ℝ → ℝ` on `Set.univ`, initial node `x₀ : ℝ`, positive step `hstep > 0`, and `N : ℕ`. -/
theorem integral_callHingeApprox_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : IsCallConvexOrder μ ν)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ hstep : ℝ} (hhstep : 0 < hstep) (N : ℕ) :
    ∫ y, callHingeApprox f x₀ hstep N y ∂μ ≤ ∫ y, callHingeApprox f x₀ hstep N y ∂ν := by
  have hμ_id : Integrable (fun y : ℝ ↦ y) μ := h.integrable_left
  have hν_id : Integrable (fun y : ℝ ↦ y) ν := h.integrable_right
  have hint_line : ∀ η : Measure ℝ, [IsProbabilityMeasure η] → Integrable (fun y : ℝ ↦ y) η →
      Integrable (secantLine f x₀ hstep 0) η := fun η _ hη ↦
    (integrable_const _).add ((hη.sub (integrable_const _)).const_mul _)
  have hμ_sum : Integrable (fun y ↦ ∑ k ∈ Finset.range N,
      (secantSlope f x₀ hstep (k + 1) - secantSlope f x₀ hstep k) *
        callPayoff (secantNode x₀ hstep (k + 1)) y) μ :=
    integrable_finsetSum _ fun k _ ↦ (h.integrable_callPayoff_left _).const_mul _
  have hν_sum : Integrable (fun y ↦ ∑ k ∈ Finset.range N,
      (secantSlope f x₀ hstep (k + 1) - secantSlope f x₀ hstep k) *
        callPayoff (secantNode x₀ hstep (k + 1)) y) ν :=
    integrable_finsetSum _ fun k _ ↦ (h.integrable_callPayoff_right _).const_mul _
  simp only [callHingeApprox_apply]
  rw [integral_add (hint_line μ hμ_id) hμ_sum, integral_add (hint_line ν hν_id) hν_sum]
  have hline_eq : ∫ y, secantLine f x₀ hstep 0 y ∂μ = ∫ y, secantLine f x₀ hstep 0 y ∂ν := by
    simp only [secantLine_apply]
    rw [integral_add (f := fun _ ↦ f (secantNode x₀ hstep 0))
        (g := fun y ↦ secantSlope f x₀ hstep 0 * (y - secantNode x₀ hstep 0))
        (integrable_const _) ((hμ_id.sub (integrable_const _)).const_mul _),
      integral_add (f := fun _ ↦ f (secantNode x₀ hstep 0))
        (g := fun y ↦ secantSlope f x₀ hstep 0 * (y - secantNode x₀ hstep 0))
        (integrable_const _) ((hν_id.sub (integrable_const _)).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_sub (f := fun y ↦ y) (g := fun _ ↦ secantNode x₀ hstep 0) hμ_id (integrable_const _),
      integral_sub (f := fun y ↦ y) (g := fun _ ↦ secantNode x₀ hstep 0) hν_id (integrable_const _),
      integral_const, integral_const, integral_const, integral_const, probReal_univ, probReal_univ,
      h.integral_id_eq]
  rw [hline_eq,
    integral_finsetSum _ (fun k _ ↦ (h.integrable_callPayoff_left _).const_mul _),
    integral_finsetSum _ (fun k _ ↦ (h.integrable_callPayoff_right _).const_mul _)]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [integral_const_mul, integral_const_mul, ← callPriceMeasure_apply, ← callPriceMeasure_apply]
  exact mul_le_mul_of_nonneg_left (h.callPriceMeasure_le _)
    (sub_nonneg.mpr (secantSlope_mono hf x₀ hhstep k))

end SecantCallHinge

/-! ### Four-way equivalence on `ℝ` and witnesses -/

section FourWayEquivalenceAndWitnesses

/-- Converse call-option characterization: for Borel probability measures `μ` and `ν` on `ℝ`,
`IsCallConvexOrder μ ν` implies `IsConvexOrderLe μ ν`. -/
theorem IsCallConvexOrder.isConvexOrderLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : IsCallConvexOrder μ ν) :
    IsConvexOrderLe μ ν := by
  rw [isConvexOrderLe_iff_forall_lipschitz]
  refine ⟨h.integrable_left, h.integrable_right, fun K f hf hlip ↦ ?_⟩
  let hfn : ℕ → ℝ → ℝ := fun n ↦
    callHingeApprox f (-(n + 1 : ℝ)) (1 / (n + 1 : ℝ)) (2 * (n + 1) ^ 2)
  let g : ℕ → ℝ → ℝ := fun n y ↦ hfn n y - hfn n 0
  have hhstep : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1 : ℝ) := fun n ↦ by positivity
  have hg_lip : ∀ n : ℕ, LipschitzWith K (g n) := fun n ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simpa only [g, Real.dist_eq, sub_sub_sub_cancel_right] using
        (lipschitzWith_callHingeApprox (x₀ := -(n + 1 : ℝ)) hf hlip
          (hhstep n) (2 * (n + 1) ^ 2)).dist_le_mul y₁ y₂
  have hg_bound : ∀ n y, ‖g n y‖ ≤ (K : ℝ) * ‖y‖ := fun n y ↦ by
    simpa [Real.dist_eq, show g n 0 = 0 from sub_self _] using (hg_lip n).dist_le_mul y 0
  have hg_tend : ∀ y, Tendsto (fun n ↦ g n y) atTop (𝓝 (f y - f 0)) := fun y ↦
    (tendsto_callHingeApprox hf hlip y).sub (tendsto_callHingeApprox hf hlip 0)
  have hμ_tend := tendsto_integral_of_dominated_convergence (fun y ↦ (K : ℝ) * ‖y‖)
    (fun n ↦ (hg_lip n).continuous.aestronglyMeasurable) (h.integrable_left.norm.const_mul _)
    (fun n ↦ ae_of_all _ (hg_bound n)) (ae_of_all _ hg_tend)
  have hν_tend := tendsto_integral_of_dominated_convergence (fun y ↦ (K : ℝ) * ‖y‖)
    (fun n ↦ (hg_lip n).continuous.aestronglyMeasurable) (h.integrable_right.norm.const_mul _)
    (fun n ↦ ae_of_all _ (hg_bound n)) (ae_of_all _ hg_tend)
  have hgn_le : ∀ n, ∫ y, g n y ∂μ ≤ ∫ y, g n y ∂ν := fun n ↦ by
    have hlip_n :=
      lipschitzWith_callHingeApprox (x₀ := -(n + 1 : ℝ)) hf hlip (hhstep n) (2 * (n + 1) ^ 2)
    have hμ_int := integrable_of_lipschitzWith_of_integrable_id h.integrable_left hlip_n
    have hν_int := integrable_of_lipschitzWith_of_integrable_id h.integrable_right hlip_n
    simp only [g]
    rw [integral_sub hμ_int (integrable_const _), integral_sub hν_int (integrable_const _),
      integral_const, integral_const, probReal_univ, probReal_univ]
    exact sub_le_sub_right
      (integral_callHingeApprox_le (x₀ := -(n + 1 : ℝ)) h hf (hhstep n) (2 * (n + 1) ^ 2)) _
  have hlim_le := le_of_tendsto_of_tendsto hμ_tend hν_tend (Eventually.of_forall hgn_le)
  have hfμ : Integrable f μ := integrable_of_lipschitzWith_of_integrable_id h.integrable_left hlip
  have hfν : Integrable f ν := integrable_of_lipschitzWith_of_integrable_id h.integrable_right hlip
  rw [integral_sub hfμ (integrable_const _), integral_sub hfν (integrable_const _),
    integral_const, integral_const, probReal_univ, probReal_univ] at hlim_le
  linarith

/-- Equivalence between `DirectedPolymer.Internal.PolymerComparisons.Order.IsConvexOrderLe` and
`DirectedPolymer.Internal.PolymerComparisons.Order.IsCallConvexOrder` for Borel probability measures on `ℝ`. -/
theorem isConvexOrderLe_iff_isCallConvexOrder {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsConvexOrderLe μ ν ↔ IsCallConvexOrder μ ν :=
  ⟨IsConvexOrderLe.isCallConvexOrder, IsCallConvexOrder.isConvexOrderLe⟩

end FourWayEquivalenceAndWitnesses

end DirectedPolymer.Internal.PolymerComparisons.Order
end
