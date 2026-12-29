module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.A4
public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.SharpSecondMoments
import Mathlib.Tactic

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

section
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem innerIntegral {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ η, (f * g) η ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with η h k
  simp only [h, k, Real.inner_apply, Pi.mul_apply]

theorem innerMean {f : Ω → ℝ} (hf : MemLp f 2 P) :
    inner ℝ (hf.toLp f) ((memLp_const (μ := P) (p := 2) (1 : ℝ)).toLp _) =
      ∫ η, f η ∂P := by
  rw [innerIntegral]
  simp

theorem covarianceLimit {f g : ℕ → Ω → ℝ} {a b : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (ha : MemLp a 2 P)
    (hfa : Tendsto (fun n => eLpNorm (fun η => f n η - a η) 2 P) atTop (𝓝 0))
    (hg : ∀ n, MemLp (g n) 2 P) (hb : MemLp b 2 P)
    (hgb : Tendsto (fun n => eLpNorm (fun η => g n η - b η) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => cov[f n, g n; P]) atTop (𝓝 cov[a, b; P]) := by
  have aux (u : ℕ → Ω → ℝ) (v : Ω → ℝ) (hu : ∀ n, MemLp (u n) 2 P) (hv : MemLp v 2 P)
      (ht : Tendsto (fun n => eLpNorm (fun η => u n η - v η) 2 P) atTop (𝓝 0)) :
      Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ v hv).mpr
    refine ht.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae ?_)
    filter_upwards [(hu n).coeFn_toLp] with η h
    exact congrArg (· - v η) h.symm
  have hx := aux f a hf ha hfa
  have hy := aux g b hg hb hgb
  have ho := tendsto_const_nhds (x := (memLp_const (μ := P) (p := 2) (1 : ℝ)).toLp _)
    (f := (atTop : Filter ℕ))
  have h := (hx.inner (𝕜 := ℝ) hy).sub
    ((hx.inner (𝕜 := ℝ) ho).mul (hy.inner (𝕜 := ℝ) ho))
  simp only [innerIntegral, Pi.mul_apply, mul_one] at h
  simpa only [Pi.mul_apply, covariance_eq_sub ha hb, fun n => covariance_eq_sub (hf n) (hg n)] using h
end

theorem boundPartial (w : ℕ+ → ℝ) (hw : Summable w) (h0 : ∀ k, 0 ≤ w k)
    (b : ℕ → ℝ) (B : ℝ) (hb : ∀ k, b k ≤ B) (hB : 0 ≤ B) (n : ℕ)
    (g : ℕ → ℝ) (hg : ∀ k : ℕ+, g k.val = w k) :
    (∑ k ∈ Finset.Icc 1 n, g k * b (n-k)) ≤ (∑' k, w k) * B := by
  let f (i : Fin n) : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩
  let s := Finset.univ.image f
  have hs : (∑ k ∈ Finset.Icc 1 n, g k * B) = ∑ i ∈ s, w i * B := by
    symm
    apply Finset.sum_bij (fun i _ => i.val)
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Icc.mpr ⟨(f j).property, j.isLt⟩
    · intro i _ j _ h
      exact Subtype.ext h
    · intro k hk
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
      exact ⟨f ⟨k-1, by omega⟩, Finset.mem_image_of_mem f (Finset.mem_univ _),
        show k-1+1=k by omega⟩
    · intro i _
      rw [hg]
  refine le_trans (Finset.sum_le_sum (g := fun k => g k * B) ?_) ?_
  · intro k hk
    have h : g k = w ⟨k,(Finset.mem_Icc.mp hk).1⟩ := hg ⟨k,(Finset.mem_Icc.mp hk).1⟩
    exact mul_le_mul_of_nonneg_left (hb _) (h.symm ▸ h0 ⟨k,(Finset.mem_Icc.mp hk).1⟩)
  · rw [hs, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hw.sum_le_tsum s (fun k _ => h0 k)) hB

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
