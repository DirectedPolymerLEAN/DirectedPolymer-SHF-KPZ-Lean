module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Mixture
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

variable {ι : Type v} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {π : ι → ℝ} {Y : ι → Ω → ℝ}

theorem mixture_moments [Countable ι] (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hi : iIndepFun Y P) (hn : ∀ i, ∀ᵐ η ∂P, 0 ≤ Y i η)
    (hm : ∀ i, Integrable (Y i) P)
    (hl : ∀ i, Integrable (fun η => Y i η ^ 2) P)
    {B : ℝ} (hB : 1 ≤ B) (hb : ∀ i, (∫ η, Y i η ^ 2 ∂P) ≤ B) :
    let Z := fun η => ∑' i, π i * Y i η
    let m := ∫ η, Z η ∂P
    (∀ᵐ η ∂P, Summable fun i => π i * Y i η) ∧ Integrable Z P ∧
    HasSum (fun i => π i * ∫ η, Y i η ∂P) m ∧ m ^ 2 ≤ B ^ 2 ∧
    Integrable (fun η => (Z η - m)^2) P ∧
    (∫ η, (Z η - m)^2 ∂P) ≤ B * ∑' i, π i ^ 2 := by
  intro Z m
  let F := fun i η => π i * Y i η
  have hL (i) := (memLp_two_iff_integrable_sq (hm i).1).mpr (hl i)
  have hN (i) : ∀ᵐ η ∂P, 0 ≤ F i η := (hn i).mono fun _ h => mul_nonneg (hp i) h
  have hI (i) : Integrable (F i) P := (hm i).const_mul _
  have hE (i) : (∫ η, F i η ∂P) ≤ π i * B := by
    dsimp only [F]
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    have hvar := variance_nonneg (μ := P) (X := Y i)
    rw [variance_eq_sub (hL i)] at hvar
    simp only [Pi.pow_apply] at hvar
    nlinarith [hb i, sq_nonneg ((∫ η, Y i η ∂P)-1)]
  have hsum := Summable.of_nonneg_of_le (fun i => integral_nonneg_of_ae (hN i)) hE
    (hs.mul_right B).summable
  obtain ⟨h1,h2,h3⟩ := mixture_sum hN hI hsum
  refine ⟨h1,h2,by simpa only [F,integral_const_mul] using h3, ?_, ?_⟩
  · have hu : m ≤ B := by
      change (∫ η, ∑' i, F i η ∂P) ≤ B
      rw [← h3.tsum_eq]
      simpa only [one_mul] using
        (hsum.tsum_le_tsum hE (hs.mul_right B).summable).trans_eq (hs.mul_right B).tsum_eq
    exact pow_le_pow_left₀ (integral_nonneg_of_ae
      ((ae_all_iff.mpr hN).mono fun η hη => tsum_nonneg hη)) hu _
  let X := fun (s : Finset ι) η => ∑ i ∈ s, F i η
  have hX (s) : MemLp (X s) 2 P := memLp_finsetSum s (fun i _ => (hL i).const_mul _)
  refine square_fatou (F := fun s η => X s η - ∫ ξ, X s ξ ∂P)
    (fun s => ((hX s).sub (memLp_const _)).integrable_sq)
    (show Integrable (fun η => Z η - m) P from h2.sub (integrable_const m)).1 ?_
    (mul_nonneg (by linarith) (tsum_nonneg fun _ => sq_nonneg _)) ?_
  · filter_upwards [h1] with η hη
    have hm' : Tendsto (fun s => ∫ ξ, X s ξ ∂P) atTop (𝓝 m) := by
      dsimp only [X]
      simp_rw [integral_finsetSum _ (fun i _ => hI i)]
      exact h3
    exact Tendsto.sub (show Tendsto (fun s => X s η) atTop (𝓝 (Z η)) from hη.hasSum) hm'
  · intro s
    exact (finite_variance (s := s) hi hL hb π).trans
      (mul_le_mul_of_nonneg_left ((weight_sq hp hs).sum_le_tsum s (fun i _ => sq_nonneg _))
        (by linarith))

theorem log_lower {π Y : ι → ℝ} (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hy : ∀ i, 0 < Y i) {z l : ℝ} (hz : HasSum (fun i => π i * Y i) z)
    (hl : HasSum (fun i => π i * max 0 (-Real.log (Y i))) l) :
    0 < z ∧ -Real.log z ≤ l := by
  have hpos : 0 < z := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < π i := by
      by_contra! h
      have he : π = fun _ => 0 := funext fun i => le_antisymm (h i) (hp i)
      have ht := hs.tsum_eq
      simp [he] at ht
    exact (mul_pos hi (hy i)).trans_le
      ((hz.summable.le_tsum i (fun j _ => mul_nonneg (hp j) (hy j).le)).trans_eq hz.tsum_eq)
  refine ⟨hpos, ?_⟩
  have he := hasSum_le (f := fun i => π i * (1 - Real.log z))
    (g := fun i => π i * max 0 (-Real.log (Y i)) + π i * Y i * z⁻¹)
    (fun i => by
      rw [mul_assoc, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      have h := Real.log_le_sub_one_of_pos (div_pos (hy i) hpos)
      rw [Real.log_div (hy i).ne' hpos.ne', div_eq_mul_inv] at h
      linarith [le_max_right (0:ℝ) (-Real.log (Y i))])
    (hs.mul_right _) (hl.add (hz.mul_right _))
  rw [mul_inv_cancel₀ hpos.ne'] at he
  linarith

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
