module
/- Adapted from The Formal Papers Authors, PaperLib/Probability/ConvexOrder/Basic.lean,
Google DeepMind formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819.
Apache-2.0. See docs/review-packets/polymer-comparisons-v1-2026-12-18/PaperLib-LICENSE.txt.
Selected real-law proof dependencies, local namespace and import, mesh variable renamed,
and the NNReal norm spelling for Mathlib 4.35. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DirectedPolymer.Internal.PolymerComparisons.Order

/-! ### Lipschitz integrability and finite suprema of continuous affine functionals -/

section LipschitzAffineHelpers

/-- Every `K`-Lipschitz function `f : E → ℝ` on a normed additive group `E` with open-set
measurability is integrable with respect to any finite measure `μ` under which the identity map is
integrable. -/
theorem integrable_of_lipschitzWith_of_integrable_id
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {K : ℝ≥0} {f : E → ℝ}
    (hμ : Integrable (id : E → E) μ) (hlip : LipschitzWith K f) : Integrable f μ := by
  refine ((integrable_const ‖f 0‖).add (hμ.norm.const_mul (K : ℝ))).mono'
    hlip.continuous.aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
  have hd : ‖f x - f 0‖ ≤ (K : ℝ) * ‖x‖ := by
    simpa only [dist_eq_norm, sub_zero] using hlip.dist_le_mul x 0
  calc ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + (K : ℝ) * ‖x‖ := add_le_add_right hd _

/-- The pointwise supremum of a nonempty finite family of continuous affine functionals
`x ↦ u i + L i x` on a real normed space `E` is convex on `Set.univ`. -/
theorem convexOn_finset_sup'_affine {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ) (L : ι → E →L[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ s.sup' hs fun i ↦ u i + L i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  refine (Finset.sup'_le_iff hs _).mpr fun i hi ↦ ?_
  have hlin : u i + L i (a • x + b • y) = a * (u i + L i x) + b * (u i + L i y) := by
    rw [(L i).map_add, (L i).map_smul, (L i).map_smul, smul_eq_mul, smul_eq_mul]
    calc u i + (a * L i x + b * L i y)
        = (a + b) * u i + (a * L i x + b * L i y) := by rw [hab, one_mul]
      _ = a * (u i + L i x) + b * (u i + L i y) := by ring
  rw [hlin, smul_eq_mul, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ u j + L j x) hi) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ u j + L j y) hi) hb)

/-- The pointwise supremum of a nonempty finite family of continuous affine functionals
`x ↦ u i + L i x` on a real normed space `E` is Lipschitz with constant `s.sup' hs (‖L ·‖₊)`. -/
theorem lipschitzWith_finset_sup'_affine {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ) (L : ι → E →L[ℝ] ℝ) :
    LipschitzWith (s.sup' hs fun i ↦ ‖L i‖₊) (fun x ↦ s.sup' hs fun i ↦ u i + L i x) := by
  refine LipschitzWith.of_le_add_mul _ fun x y ↦ ?_
  refine (Finset.sup'_le_iff hs _).mpr fun i hi ↦ ?_
  have hsub : u i + L i x = (u i + L i y) + L i (x - y) := by
    rw [(L i).map_sub]
    ring
  have hnorm : L i (x - y) ≤ (s.sup' hs fun j ↦ ‖L j‖₊ : ℝ≥0) * dist x y := by
    have hK : (‖L i‖₊ : ℝ) ≤ (s.sup' hs fun j ↦ ‖L j‖₊ : ℝ≥0) := by
      exact_mod_cast Finset.le_sup' (fun j ↦ ‖L j‖₊) hi
    calc L i (x - y) ≤ ‖L i (x - y)‖ := Real.le_norm_self _
      _ ≤ ‖L i‖ * ‖x - y‖ := (L i).le_opNorm (x - y)
      _ = (‖L i‖₊ : ℝ) * dist x y := by rw [coe_nnnorm, dist_eq_norm]
      _ ≤ (s.sup' hs fun j ↦ ‖L j‖₊ : ℝ≥0) * dist x y :=
          mul_le_mul_of_nonneg_right hK dist_nonneg
  rw [hsub]
  exact add_le_add (Finset.le_sup' (fun j ↦ u j + L j y) hi) hnorm

/-- The pointwise supremum of a nonempty finite family of continuous affine functionals
`x ↦ u i + L i x` is integrable under any finite Borel-compatible measure `μ` with integrable
identity. -/
theorem integrable_finset_sup'_affine {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : Integrable (id : E → E) μ) (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ)
    (L : ι → E →L[ℝ] ℝ) :
    Integrable (fun x ↦ s.sup' hs fun i ↦ u i + L i x) μ :=
  integrable_of_lipschitzWith_of_integrable_id hμ (lipschitzWith_finset_sup'_affine s hs u L)

private lemma tendsto_finset_range_sup'_atTop {u : ℕ → ℝ} {b : ℝ}
    (hle : ∀ i, u i ≤ b) (hsup : (⨆ i, u i) = b) :
    Tendsto (fun N ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one u)
      atTop (𝓝 b) := by
  let S : ℕ → ℝ := fun N ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one u
  have hmono : Monotone S := fun M N hMN ↦
    Finset.sup'_mono u (Finset.range_mono (Nat.add_le_add_right hMN 1))
      Finset.nonempty_range_add_one
  refine tendsto_atTop_isLUB hmono ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨N, rfl⟩
    exact (Finset.sup'_le_iff Finset.nonempty_range_add_one u).mpr fun i _ ↦ hle i
  · rw [← hsup]
    exact ciSup_le fun i ↦
      (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
        (hc (Set.mem_range_self i))

/-- Internal approximation engine: on a second-countable Borel real normed space, if expectation
dominance holds for all Lipschitz convex functions between two finite measures with integrable
identities, then it holds for every continuous convex integrable function via Bourbaki countable
affine minorants and Lebesgue dominated convergence. -/
private lemma integral_le_of_forall_lipschitz_of_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (id : E → E) μ) (hν : Integrable (id : E → E) ν)
    (hlip_le : ∀ (K : ℝ≥0) (g : E → ℝ), ConvexOn ℝ Set.univ g → LipschitzWith K g →
      ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν)
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hfc : Continuous f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  obtain ⟨L, U, hle, hsup⟩ := hf.real_univ_sSup_of_nat_affine_eq hfc.lowerSemicontinuous
  let g : ℕ → E → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ U i + L i x)
  have hg_conv : ∀ N, ConvexOn ℝ Set.univ (g N) := fun N ↦
    convexOn_finset_sup'_affine _ _ U L
  have hg_lip : ∀ N, LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (g N) :=
    fun N ↦ lipschitzWith_finset_sup'_affine _ _ U L
  have hg_le : ∀ N x, g N x ≤ f x := fun N x ↦ by
    refine (Finset.sup'_le_iff Finset.nonempty_range_add_one
      (fun i ↦ U i + L i x)).mpr fun i _ ↦ ?_
    have hix : L i x + U i ≤ f x := hle i x
    linarith
  have hg_bound : ∀ N x, ‖g N x‖ ≤ ‖g 0 x‖ + ‖f x‖ := fun N x ↦ by
    have h0 : g 0 x ≤ g N x :=
      Finset.sup'_mono _ (Finset.range_mono (Nat.le_add_left 1 N)) Finset.nonempty_range_add_one
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (g 0 x), abs_nonneg (f x)],
      by linarith [le_abs_self (f x), abs_nonneg (g 0 x), hg_le N x]⟩
  have hg_tendsto : ∀ x, Tendsto (fun N ↦ g N x) atTop (𝓝 (f x)) := fun x ↦ by
    have hle_x : ∀ i, U i + L i x ≤ f x := fun i ↦ by
      have hix : L i x + U i ≤ f x := hle i x
      linarith
    have hsup_x : (⨆ i, U i + L i x) = f x := by
      have hx := congrFun hsup x
      simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (U _)] using hx
    exact tendsto_finset_range_sup'_atTop hle_x hsup_x
  have h_tend {ξ : Measure E} [IsFiniteMeasure ξ] (hξ : Integrable (id : E → E) ξ)
      (hfξ : Integrable f ξ) : Tendsto (fun N ↦ ∫ x, g N x ∂ξ) atTop (𝓝 (∫ x, f x ∂ξ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g 0 x‖ + ‖f x‖)
      (fun N ↦ (hg_lip N).continuous.aestronglyMeasurable)
      ((integrable_finset_sup'_affine hξ _ _ U L).norm.add hfξ.norm)
      (fun N ↦ ae_of_all ξ (hg_bound N)) (ae_of_all ξ hg_tendsto)
  exact le_of_tendsto_of_tendsto (h_tend hμ hfμ) (h_tend hν hfν)
    (Eventually.of_forall fun N ↦ hlip_le _ (g N) (hg_conv N) (hg_lip N))

end LipschitzAffineHelpers

/-! ### Unrestricted convex stochastic order `IsConvexOrderLe` -/

section IsConvexOrderLe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Two measures `μ` and `ν` on a real normed space `E` satisfy the **unrestricted convex order**
`IsConvexOrderLe μ ν` if the identity map is integrable under both `μ` and `ν`, and
`∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for every convex function `f : E → ℝ` on `Set.univ` that is
integrable under both `μ` and `ν`. -/
def IsConvexOrderLe (μ ν : Measure E) : Prop :=
  Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
    ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν

/-- Definitional unfolding of `DirectedPolymer.Internal.PolymerComparisons.Order.IsConvexOrderLe`. -/
lemma isConvexOrderLe_def (μ ν : Measure E) :
    IsConvexOrderLe μ ν =
      (Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
        ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν) := by
  rfl

/-- Characterization of `DirectedPolymer.Internal.PolymerComparisons.Order.IsConvexOrderLe` in terms of first-moment integrability
and domination of integrals of convex functions. -/
@[simp, grind =]
lemma isConvexOrderLe_iff {μ ν : Measure E} :
    IsConvexOrderLe μ ν ↔
      Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
        ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  rfl

/-- The left measure in `IsConvexOrderLe μ ν` has integrable identity map. -/
lemma IsConvexOrderLe.integrable_left {μ ν : Measure E} (h : IsConvexOrderLe μ ν) :
    Integrable (id : E → E) μ :=
  h.1

/-- The right measure in `IsConvexOrderLe μ ν` has integrable identity map. -/
lemma IsConvexOrderLe.integrable_right {μ ν : Measure E} (h : IsConvexOrderLe μ ν) :
    Integrable (id : E → E) ν :=
  h.2.1

/-- Monotonicity of integrals of convex functions under `DirectedPolymer.Internal.PolymerComparisons.Order.IsConvexOrderLe`. -/
lemma IsConvexOrderLe.integral_le {μ ν : Measure E} (h : IsConvexOrderLe μ ν) {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν :=
  h.2.2 hf hfμ hfν

/-- Reflexivity of `DirectedPolymer.Internal.PolymerComparisons.Order.IsConvexOrderLe` on any measure with integrable identity. -/
lemma IsConvexOrderLe.refl {μ : Measure E} (hμ : Integrable (id : E → E) μ) :
    IsConvexOrderLe μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ ↦ le_rfl⟩

/-- If `IsConvexOrderLe μ ν` holds on a real normed space `E`, then every continuous linear
functional `L : E →L[ℝ] ℝ` has equal integral under `μ` and `ν`. -/
theorem IsConvexOrderLe.integral_continuousLinearMap_eq {μ ν : Measure E}
    (h : IsConvexOrderLe μ ν) (L : E →L[ℝ] ℝ) :
    ∫ x, L x ∂μ = ∫ y, L y ∂ν := by
  have hLμ : Integrable L μ := L.integrable_comp h.integrable_left
  have hLν : Integrable L ν := L.integrable_comp h.integrable_right
  have hle₁ : ∫ x, L x ∂μ ≤ ∫ y, L y ∂ν :=
    h.integral_le (L.toLinearMap.convexOn convex_univ) hLμ hLν
  have hle₂ : ∫ x, (-L) x ∂μ ≤ ∫ y, (-L) y ∂ν :=
    h.integral_le ((-L).toLinearMap.convexOn convex_univ) hLμ.neg hLν.neg
  simp only [neg_apply, integral_neg, neg_le_neg_iff] at hle₂
  exact le_antisymm hle₁ hle₂

/-- On a real Banach space `E`, `IsConvexOrderLe μ ν` implies equality of Bochner integrals
`∫ x, x ∂μ = ∫ y, y ∂ν`. -/
theorem IsConvexOrderLe.integral_id_eq [CompleteSpace E] {μ ν : Measure E}
    (h : IsConvexOrderLe μ ν) :
    ∫ x, x ∂μ = ∫ y, y ∂ν := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
  have h1 : ∫ x, L x ∂μ = L (∫ x, x ∂μ) := L.integral_comp_comm h.integrable_left
  have h2 : ∫ y, L y ∂ν = L (∫ y, y ∂ν) := L.integral_comp_comm h.integrable_right
  rw [← h1, ← h2]
  exact h.integral_continuousLinearMap_eq L

/-- Transitivity of `DirectedPolymer.Internal.PolymerComparisons.Order.IsConvexOrderLe` for finite Borel measures on a
finite-dimensional real normed space `E`. -/
theorem IsConvexOrderLe.trans [FiniteDimensional ℝ E] [BorelSpace E] {μ ν η : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (h₁ : IsConvexOrderLe μ ν) (h₂ : IsConvexOrderLe ν η) :
    IsConvexOrderLe μ η := by
  refine ⟨h₁.integrable_left, h₂.integrable_right, fun f hf hfμ hfη ↦ ?_⟩
  refine integral_le_of_forall_lipschitz_of_convexOn h₁.integrable_left h₂.integrable_right
    (fun K g hg hlip ↦ ?_) hf (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hfμ hfη
  exact (h₁.integral_le hg
    (integrable_of_lipschitzWith_of_integrable_id h₁.integrable_left hlip)
    (integrable_of_lipschitzWith_of_integrable_id h₁.integrable_right hlip)).trans
    (h₂.integral_le hg
      (integrable_of_lipschitzWith_of_integrable_id h₁.integrable_right hlip)
      (integrable_of_lipschitzWith_of_integrable_id h₂.integrable_right hlip))

end IsConvexOrderLe

section IsConvexOrderLeReal

/-- For probability measures `μ` and `ν` on `ℝ`, `IsConvexOrderLe μ ν` holds if and only if both
measures have integrable identity and `∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for every globally
Lipschitz convex function `f : ℝ → ℝ`. -/
theorem isConvexOrderLe_iff_forall_lipschitz {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsConvexOrderLe μ ν ↔
      Integrable id μ ∧ Integrable id ν ∧
        ∀ (K : ℝ≥0) (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → LipschitzWith K f →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, fun K f hf hlip ↦
    h.integral_le hf (integrable_of_lipschitzWith_of_integrable_id h.integrable_left hlip)
      (integrable_of_lipschitzWith_of_integrable_id h.integrable_right hlip)⟩, ?_⟩
  rintro ⟨hμ, hν, hlip_le⟩
  refine ⟨hμ, hν, fun f hf hfμ hfν ↦ ?_⟩
  exact integral_le_of_forall_lipschitz_of_convexOn hμ hν hlip_le hf
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hfμ hfν

end IsConvexOrderLeReal

end DirectedPolymer.Internal.PolymerComparisons.Order
end
