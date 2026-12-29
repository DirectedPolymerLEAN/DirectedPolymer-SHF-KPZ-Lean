module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.CovarianceLimit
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

open DirectedPolymer.Internal.ReferenceWalkEstimates

theorem finiteTilt {d : ℕ+} {p : PMF (LatticeSite d)} {χ : ℝ≥0∞}
    (hs : χ * referenceWalkCollisionGreenFunction p < 1) : χ < ⊤ := by
  rcases ENNReal.mul_lt_top_iff.mp (hs.trans ENNReal.one_lt_top) with h|h|h
  · exact h.1
  · exact h.symm ▸ ENNReal.zero_lt_top
  · exact ((collisionGreen_pos p).ne' h).elim

theorem comparison {d : ℕ+} (p : PMF (LatticeSite d)) (x y : LatticeSite d)
    (χ : ℝ≥0∞) (hs : χ * referenceWalkCollisionGreenFunction p < 1)
    (b : ℕ → ℝ≥0∞) (hb : ∀ k, b k ≤ (1 - χ * referenceWalkCollisionGreenFunction p)⁻¹)
    (n : ℕ)
    (he : b n = 1 + χ * ∑ k ∈ Finset.Icc 1 n,
      referenceWalkCollisionProbability p k * b (n-k)) :
    let B := (1 - χ * referenceWalkCollisionGreenFunction p)⁻¹
    let L := (χ * referenceWalkCollisionGreenFunctionFromSites p x y * B).toReal
    let C := χ.toReal * ∑ k ∈ Finset.Icc 1 n,
      (referenceWalkCollisionProbabilityFromSites p x y k).toReal * (b (n-k)).toReal
    0 ≤ C ∧ C ≤ L ∧ L - C ≤ B.toReal - (b n).toReal := by
  intro B L C
  let r := χ * referenceWalkCollisionGreenFunction p
  have hr : r ≠ ∞ := (hs.trans ENNReal.one_lt_top).ne
  have ht : B ≠ ∞ := (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hs)).ne
  have hc := finiteTilt hs
  let q (k : ℕ) := χ * referenceWalkCollisionProbabilityFromSites p x y k
  let t (k : ℕ) := χ * referenceWalkCollisionProbability p k
  have hqt (k : ℕ) : q k ≤ t k := mul_le_mul_right
    (referenceWalkCollisionProbabilityFromSites_identities_and_bound p x y k).2.2.1 _
  have htf (k : ℕ) : t k ≠ ∞ := ENNReal.mul_ne_top hc.ne
    ((collisionProbability_le_one p k).trans_lt ENNReal.one_lt_top).ne
  have hqf (k : ℕ) : q k ≠ ∞ := ((hqt k).trans_lt (lt_top_iff_ne_top.mpr (htf k))).ne
  have eqt : (∑' k : ℕ+, t k) = r := ENNReal.tsum_mul_left
  have eqq : (∑' k : ℕ+, q k) = χ * referenceWalkCollisionGreenFunctionFromSites p x y :=
    ENNReal.tsum_mul_left
  have st : Summable (fun k : ℕ+ => (t k).toReal) :=
    ENNReal.summable_toReal (eqt ▸ hr)
  have sq : Summable (fun k : ℕ+ => (q k).toReal) :=
    ENNReal.summable_toReal ((ENNReal.tsum_le_tsum (fun k : ℕ+ => hqt k)).trans_lt
      (eqt.trans_lt (lt_top_iff_ne_top.mpr hr))).ne
  have hbr (k : ℕ) := ENNReal.toReal_mono ht (hb k)
  have eC : C = ∑ k ∈ Finset.Icc 1 n, (q k).toReal * (b (n-k)).toReal := by
    simp only [C, q, ENNReal.toReal_mul, mul_assoc, Finset.mul_sum]
  have eL : L = (∑' k : ℕ+, (q k).toReal) * B.toReal := by
    rw [← ENNReal.tsum_toReal_eq (fun k : ℕ+ => hqf k), eqq]
    exact ENNReal.toReal_mul
  rw [eC, eL]
  refine ⟨Finset.sum_nonneg (fun _ _ => by positivity),
    boundPartial _ sq (fun _ => ENNReal.toReal_nonneg) _ _ hbr
      ENNReal.toReal_nonneg n _ (fun _ => rfl), ?_⟩
  have hu := boundPartial _ (st.sub sq)
    (fun k => sub_nonneg.mpr (ENNReal.toReal_mono (htf k) (hqt k))) _ _
    hbr ENNReal.toReal_nonneg n (fun k => (t k).toReal - (q k).toReal) (fun _ => rfl)
  simp only [sub_mul, Finset.sum_sub_distrib, st.tsum_sub sq] at hu
  have hn : (b n).toReal = 1 + ∑ k ∈ Finset.Icc 1 n, (t k).toReal * (b (n-k)).toReal := by
    rw [he, Finset.mul_sum]
    simp_rw [← mul_assoc]
    have hf (k : ℕ) (_ : k ∈ Finset.Icc 1 n) : t k * b (n-k) ≠ ∞ :=
      ENNReal.mul_ne_top (htf k) ((hb _).trans_lt (lt_top_iff_ne_top.mpr ht)).ne
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr hf),
      ENNReal.toReal_one, ENNReal.toReal_sum hf]
    simp only [t, ENNReal.toReal_mul]
  have eB : B.toReal = 1 + (∑' k : ℕ+, (t k).toReal) * B.toReal := by
    rw [← ENNReal.tsum_toReal_eq (fun k : ℕ+ => htf k), eqt]
    have hr1 : r.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hr ENNReal.one_ne_top).mpr hs
    change (1-r)⁻¹.toReal = 1 + r.toReal * (1-r)⁻¹.toReal
    rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hs.le ENNReal.one_ne_top, ENNReal.toReal_one]
    change (1-r.toReal)⁻¹ = 1 + r.toReal * (1-r.toReal)⁻¹
    linarith only [mul_inv_cancel₀ (sub_pos.mpr hr1).ne']
  linarith

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
