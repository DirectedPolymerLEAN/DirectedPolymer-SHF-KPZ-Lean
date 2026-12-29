module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.GreenRestrict
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

section
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {d : ℕ+}
    {p : PMF (LatticeSite d)} {a : ι → ℝ≥0∞} {q : ι → PMF (LatticeSite d)}
    (hq : ∀ z, Monotone (fun i => a i * q i z) ∧ (⨆ i, a i * q i z) = p z)

include hq in
theorem green_path {n ℓ : ℕ} (dur : n = ℓ) (w : PathIncrements d n → ℝ≥0∞) :
    Monotone (fun i => a i ^ ℓ * ∑' t, referencePathProbability (q i) t * w t) ∧
    (⨆ i, a i ^ ℓ * ∑' t, referencePathProbability (q i) t * w t) =
      ∑' t, referencePathProbability p t * w t := by
  subst ℓ
  have scaled (t : PathIncrements d n) :
      Monotone (fun i => a i ^ n * referencePathProbability (q i) t) ∧
      (⨆ i, a i ^ n * referencePathProbability (q i) t) = referencePathProbability p t := by
    have h := green_prod Finset.univ (fun j => hq (t j))
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, referencePathProbability] using h
  have h (t : PathIncrements d n) := green_mul (scaled t)
    (show Monotone (fun _ : ι => w t) ∧ (⨆ _ : ι, w t) = w t from
      ⟨monotone_const, iSup_const⟩)
  simpa only [mul_assoc, ENNReal.tsum_mul_left] using green_tsum h

include hq in
theorem green_transition (n : ℕ) (x y : LatticeSite d) :
    Monotone (fun i => a i ^ n *
      referenceWalkTransitionProbability (q i) 0 n (Nat.zero_le n) x y) ∧
    (⨆ i, a i ^ n * referenceWalkTransitionProbability (q i) 0 n (Nat.zero_le n) x y) =
      referenceWalkTransitionProbability p 0 n (Nat.zero_le n) x y := by
  have h := green_path hq (Nat.sub_zero n) (fun t : PathIncrements d (n - 0) =>
    if pathPosition 0 n x t ⟨n, Nat.zero_le n, le_rfl⟩ = y then 1 else 0)
  simpa only [referenceWalkTransitionProbability, mul_ite, mul_one, mul_zero] using h

include hq in
theorem green_point (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m j : ℕ) (x y : LatticeSite d) :
    let W (r : PMF (LatticeSite d)) := normalizedPointToPointPartitionFunction
      r ν β hExp ω m (m+j) (Nat.le_add_right m j) x y
    Monotone (fun i => a i ^ j * W (q i)) ∧ (⨆ i, a i ^ j * W (q i)) = W p := by
  intro W
  let w := normalizedGibbsFactor ν β hExp ω
  let h := Nat.le_add_right m j
  have hpath := green_path hq (Nat.add_sub_cancel_left m j) (fun t : PathIncrements d (m+j-m) =>
    if pathPosition m (m+j) x t ⟨m+j, h, le_rfl⟩ = y then
      ENNReal.ofReal (pathWeight w m (m+j) h x t).val else 0)
  simp only [mul_ite, mul_zero] at hpath
  simp only [W, Internal.normalized_pointToPoint_eq, pointToPointPartitionFunction,
    unnormalizedPolymerWeight]
  exact hpath
end

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
