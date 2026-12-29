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
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Lower
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

theorem layer_log {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) (Y : ℝ → ℝ) (hY : ∀ r, Y r = (normalizedDisorderWeight ν β hExp r).val)
    (a B C : ℝ) (ha : 0 < a) (hB : 1 ≤ B)
    (hy2 : Integrable (fun r => Y r ^ 2) ν) (hb : (∫ r, Y r ^ 2 ∂ν) ≤ B)
    (hl2 : Integrable (fun r => (max 0 (-Real.log (Y r))) ^ 2) ν)
    (hlb : (∫ r, (max 0 (-Real.log (Y r))) ^ 2 ∂ν) ≤ B)
    (haY : a ≤ ∫ r, max 0 (Y r - 1) ∂ν)
    (hu : ∀ {ι : Type} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (Y : ι → Ω → ℝ) (hIndep : iIndepFun Y P)
  (hPos : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
  (hInt : ∀ i, Integrable (Y i) P) (hMean : ∀ i, (∫ η, Y i η ∂P) = 1)
  (hY2 : ∀ i, Integrable (fun η => Y i η ^ 2) P)
  (hB2 : ∀ i, (∫ η, Y i η ^ 2 ∂P) ≤ B)
  (hLog2 : ∀ i, Integrable (fun η => (max 0 (-Real.log (Y i η))) ^ 2) P)
  (hBL : ∀ i, (∫ η, (max 0 (-Real.log (Y i η))) ^ 2 ∂P) ≤ B),
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  (∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η) ∧
  Integrable (fun η => Real.log (Z η)) P ∧
  Integrable (fun η => (Real.log (Z η)) ^ 2) P ∧
  -(∫ η, Real.log (Z η) ∂P) ≤ C * ∑' i, π i ^ 2 ∧
  (∫ η, (Real.log (Z η)) ^ 2 ∂P) ≤ C * ∑' i, π i ^ 2)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (k : ℕ) (π : LatticeSite d → ℝ) (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1) :
    let Z := fun η => ∑' i, π i * Y (ω (⟨k+1,Nat.succ_pos k⟩,i) η)
    a^2 / 4 * (∑' i, π i ^ 2) ≤ -(∫ η, Real.log (Z η) ∂P) ∧
      -(∫ η, Real.log (Z η) ∂P) ≤ C * ∑' i, π i ^ 2 := by
  let j := fun i : LatticeSite d => ((⟨k+1,Nat.succ_pos k⟩ : ℕ+),i)
  let U (i : LatticeSite d) := fun η => Y (ω (j i) η)
  have hm : Measurable Y := by
    rw [funext hY]
    exact ((measurable_const.mul measurable_id).sub measurable_const).exp
  have hind : iIndepFun U P := (hi.precomp (g := j)
      (fun _ _ h => congrArg Prod.snd h)).comp (fun _ => Y) (fun _ => hm)
  have hp' : ∀ i, ∀ᵐ η ∂P, 0 < U i η := fun i => Eventually.of_forall fun η => by
    rw [show U i η = _ from hY _]; exact Subtype.property _
  have hu' : Integrable Y ν ∧ (∫ r, Y r ∂ν) = 1 := by
    rw [funext hY]
    exact (normalizedDisorderWeight_mean_one ν β hExp).2
  have hD (i) : IdentDistrib (U i) Y P ν := (hl (j i)).comp hm
  have hD2 (i) : IdentDistrib (fun η => U i η ^ 2) (fun r => Y r ^ 2) P ν :=
    (hD i).comp (measurable_id.pow_const _)
  have hDL (i) : IdentDistrib (fun η => (max 0 (-Real.log (U i η)))^2)
      (fun r => (max 0 (-Real.log (Y r)))^2) P ν :=
    (hD i).comp ((measurable_const.max measurable_id.log.neg).pow_const _)
  have hDa (i) : IdentDistrib (fun η => max 0 (U i η - 1)) (fun r => max 0 (Y r - 1)) P ν :=
    (hD i).comp (measurable_const.max (measurable_id.sub measurable_const))
  have h1 (i) := (hD i).integrable_iff.mpr hu'.1
  have he (i) := (hD i).integral_eq.trans hu'.2
  have h2 (i) := (hD2 i).integrable_iff.mpr hy2
  have h3 (i) := (hD2 i).integral_eq.trans_le hb
  have h4 (i) := (hDL i).integrable_iff.mpr hl2
  have h5 (i) := (hDL i).integral_eq.trans_le hlb
  exact ⟨weightedMean_neg_log_expectation_ge a B ha hB P π hp hs U hind hp' h1 he
      h2 h3 h4 h5 (fun i => haY.trans_eq (hDa i).integral_eq.symm),
    (hu P π hp hs U hind hp' h1 he h2 h3 h4 h5).2.2.2.1⟩

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
