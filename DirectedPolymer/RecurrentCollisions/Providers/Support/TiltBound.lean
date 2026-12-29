module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.Mixture
public import DirectedPolymer.RecurrentCollisions.Providers.Support.PairJensen
public import DirectedPolymer.RecurrentCollisions.Providers.Support.BlockMGF
public import DirectedPolymer.RecurrentCollisions.Providers.Support.MeanCount
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (m N : ℕ) (h : m ≤ N) (x : LatticeSite d)

include hi hl in
lemma tilt_bound (B : Set ℝ) (hB : MeasurableSet B) (Δ : ℝ) (hd : 0 ≤ Δ)
    (he : Δ = ((ν.tilted (fun r => β * r)) B).toReal - (ν B).toReal)
    (a : ℝ) (ha : 0 ≤ a) (F : Finset (ℕ+ × LatticeSite d)) :
    let w := fun z : PathIncrements d (N-m) => (referencePathProbability p z).toReal
    let S := spineSites m N h x
    let A := observation ω (probHit w S) B F (ν B).toReal
    let W := fun η => (normalizedPointToPlanePartitionFunction p ν β e
      (fun j => ω j η) m N h x).toReal
    let G := (truncatedCollisionGreenFunction p (N-m) 0 0).toReal
    (∀ t, Integrable (fun η => Real.exp (t * A η)) P ∧
      (∫ η, Real.exp (t * A η) ∂P) ≤ Real.exp (t^2 * G / 8)) ∧
    Integrable (fun η => Real.exp (-a * A η) * W η) P ∧
    (∫ η, Real.exp (-a * A η) * W η ∂P) ≤
      Real.exp (a^2 * G / 8) * ∑' z, partialExp S w (a*Δ) F z := by
  intro w S A W G
  have hw : HasSum w 1 := walk_mass p _
  have hn : ∀ z, 0 ≤ w z := fun _ => ENNReal.toReal_nonneg
  let q := probHit w S
  have hp : ∀ i, 0 ≤ q i := hit_pos S hn
  have hG : ∑ i ∈ F, q i ^ 2 ≤ G := by
    apply square_bound S hw hn F
    refine (collision_time_sum p (N-m)).congr_fun fun z => ?_
    exact congrArg (fun t : ℕ => w z.1 * w z.2 * (t : ℝ)) (intersection_time h x z.1 z.2)
  have hfree (t : ℝ) : Integrable (fun η => Real.exp (t * A η)) P ∧
      (∫ η, Real.exp (t * A η) ∂P) ≤ Real.exp (t^2 * G / 8) := by
    simpa only [sub_self,mul_zero,Finset.sum_const_zero,Real.exp_zero,mul_one] using
      exp_observation ω q B P hi (fun _ => ν) hl hp hB F hG (ν B).toReal t
  let g := fun η => Real.exp (-a * A η)
  have hc (η) : ‖g η‖ ≤ Real.exp (-a * ∑ i ∈ F, q i * (0 - (ν B).toReal)) := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha)
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i)
    exact sub_le_sub (by by_cases hm : ω i η ∈ B <;> simp [hm]) le_rfl
  obtain ⟨hint,hs⟩ := weighted_average p ν β e P ω hi hl m N h x g (hfree (-a)).1 _ hc
  have hb := mul_nonneg ha hd
  refine ⟨hfree,hint,hasSum_le ?_ hs ((sum_exp S hw hn hb F).mul_left _)⟩
  intro z
  let T := pathTiltedDisorderMeasure ν β e P ω m N h x z
  obtain ⟨ht,it,lt⟩ := pathTiltedDisorderMeasure_spec ν β e P ω hi hl m N h x z
  let law := fun i => if i ∈ S z then ν.tilted (fun r => β * r) else ν
  have hu : (∑ i ∈ F, q i * ((law i B).toReal - (ν B).toReal)) = Δ * meanShared w S F z := by
    rw [meanShared,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hmem : i ∈ S z
    · simp only [q,hit,law,ite_eq_left hmem,one_mul,he,mul_comm]
    · simp [law,hit,hmem]
  have he' := (exp_observation ω q B T it law lt hp hB F hG (ν B).toReal (-a)).2
  rw [hu,neg_sq,← mul_assoc,neg_mul] at he'
  change w z * (∫ η, g η ∂T) ≤ _ * (w z * _)
  rw [mul_left_comm _ (w z)]
  exact mul_le_mul_of_nonneg_left (he'.trans (mul_le_mul_of_nonneg_left
    (projection_exp S hw hn hb F z) (Real.exp_pos _).le)) (hn _)

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
