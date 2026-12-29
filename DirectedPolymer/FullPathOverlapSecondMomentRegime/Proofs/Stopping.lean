module
public import DirectedPolymer.FullPathOverlapSecondMomentRegime.Proofs.Moments
import Mathlib.Tactic

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.FiniteVolume.Overlaps

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
public section

theorem aliveMeasurable {α : Type*} [MeasurableSpace α] {W : ℕ → α → ℝ}
    (hm : ∀ i, Measurable (W i)) (k : ℕ) :
    MeasurableSet {z | ∀ i, i ≤ k → 1/2 ≤ W i z} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (hm i)

set_option maxHeartbeats 1800000 in
/-- Sum the losses on the events where the partition function has not
previously gone below one half. A linear term with zero conditional mean
accounts for the probability of never crossing. -/
theorem stoppedBound {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (W i)) (h0 : ∀ η, W 0 η = 1)
    (hw1 : ∀ i, Integrable (W i) P) (hw2 : ∀ i, Integrable (fun z => W i z ^ 2) P)
    (hlog : ∀ i, Integrable (fun z => Real.log (W i z)) P)
    (v G C B : ℝ) (hv : 0 < v) (hG : 0 ≤ G) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hb : B - 1 = v * G * B)
    (N : ℕ) (hN : (∫ z, W N z ^ 2 ∂P) ≤ B) :
    let A := fun k : ℕ => {η | ∀ i, i ≤ k → 1/2 ≤ W i η}
    let D := 16*C*G*B^2
    let l := 16*C*G*B
    (∀ k, k < N →
      v * (∫ z in A k, Real.log (W k z) - Real.log (W (k+1) z) + l*(W k z-W (k+1) z) ∂P)
        ≤ 4*C*((∫ z, W (k+1) z ^ 2 ∂P) - ∫ z, W k z ^ 2 ∂P)) →
    (∀ k, k < N →
      (∫ z in A k \ A (k+1), Real.log (W (k+1) z) - Real.log (W N z) - D ∂P) ≤ 0) →
      -(∫ z, Real.log (W N z) ∂P) ≤ D := by
  intro A D l hstep hrestart
  have hB0 : 0 ≤ B := by linarith
  have hl : 0 ≤ l := by unfold l; positivity
  let T := fun k z => Real.log (W k z) - Real.log (W N z) - D + l*(W k z-1/2)
  let t := fun k => ∫ z in A k, T k z ∂P
  let b := fun k => ∫ z, W k z ^ 2 ∂P
  have hm (k) : MeasurableSet (A k) := aliveMeasurable hw k
  have ht (k) : Integrable (T k) P :=
    (((hlog k).sub (hlog N)).sub (integrable_const D)).add
      (((hw1 k).sub (integrable_const _)).const_mul l)
  have hnext (k) (hk : k < N) : v * (t k - t (k+1)) ≤ 4*C*(b (k+1)-b k) := by
    have hsub : A (k+1) ⊆ A k := fun _ hz i hi => hz i (by omega)
    have hcross : (∫ z in A k \ A (k+1), T (k+1) z ∂P) ≤ 0 := by
      refine le_trans (setIntegral_mono_on (ht _).integrableOn
        (((hlog (k+1)).sub (hlog N)).sub (integrable_const D)).integrableOn
        ((hm k).diff (hm (k+1))) ?_) (hrestart k hk)
      intro z hz
      have h : W (k+1) z < 1/2 := by
        by_contra! hn
        apply hz.2
        intro i hi
        rcases eq_or_lt_of_le hi with rfl|hi'
        · exact hn
        · exact hz.1 i (by omega)
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr h.le))
    rw [setIntegral_sdiff (hm _) (ht _).integrableOn hsub] at hcross
    have hg : t k - ∫ z in A k, T (k+1) z ∂P =
        ∫ z in A k, Real.log (W k z) - Real.log (W (k+1) z) + l*(W k z-W (k+1) z) ∂P := by
      unfold t
      rw [← integral_sub (ht k).integrableOn (ht (k+1)).integrableOn]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [T]
      ring
    have hs := hstep k hk
    rw [← hg] at hs
    exact (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (sub_nonpos.mp hcross)) hv.le).trans hs
  have hsum (n : ℕ) (hn : n ≤ N) : v * (t 0-t n) ≤ 4*C*(b n-b 0) := by
    induction n with
    | zero => simp
    | succ k ih => linarith only [ih (by omega), hnext k hn]
  have hterm : t N ≤ 4*C*G*B := by
    have hi : Integrable (fun z => 4*C*G*W N z ^ 2) P := (hw2 N).const_mul _
    refine le_trans (setIntegral_mono_on (ht N).integrableOn hi.integrableOn (hm N) ?_)
      (le_trans (setIntegral_le_integral hi (Eventually.of_forall fun z => by
        change 0 ≤ 4*C*G*W N z ^ 2
        positivity)) ?_)
    · intro z _
      dsimp [T, D, l]
      linarith only [mul_nonneg (show 0 ≤ 4*C*G by positivity) (sq_nonneg (W N z-2*B)),
        show 0 ≤ C*G*B by positivity]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hN (by positivity)
  have ha : A 0 = Set.univ := by
    ext z
    norm_num [A, h0]
  have ht0 : t 0 = -(∫ z, Real.log (W N z) ∂P) - D + l/2 := by
    unfold t
    rw [ha, setIntegral_univ]
    simp only [T,h0,Real.log_one,zero_sub]
    have hneg : Integrable (fun z => -Real.log (W N z)) P := (hlog N).neg
    have hsub : Integrable (fun z => -Real.log (W N z)-D) P := hneg.sub (integrable_const _)
    rw [integral_add hsub (integrable_const _),
      integral_sub hneg (integrable_const D), integral_neg]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hb0 : b 0 = 1 := by simp [b,h0]
  have htot := hsum N le_rfl
  rw [ht0,hb0] at htot
  have he : 4*C*(b N-1) ≤ 4*C*(v*G*B) := by
    rw [← hb]
    exact mul_le_mul_of_nonneg_left (by change b N - 1 ≤ B - 1; exact sub_le_sub hN le_rfl) (by positivity)
  apply le_of_mul_le_mul_left _ hv
  unfold l at htot
  linarith only [htot, he, mul_le_mul_of_nonneg_left hterm hv.le]

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
