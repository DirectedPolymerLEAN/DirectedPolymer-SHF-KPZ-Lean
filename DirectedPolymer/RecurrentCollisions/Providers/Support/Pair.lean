module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.CollisionSecondMoments.WalkRenewal
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

open CollisionSecondMoments
variable {d : ℕ+} (p : PMF (LatticeSite d))

@[expose] noncomputable def pairMean (n : ℕ)
    (f : PathIncrements d n → PathIncrements d n → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, ∑' c, referencePathProbability p a * referencePathProbability p c * f a c

lemma pairMean_const (n : ℕ) (x : ℝ≥0∞) : pairMean p n (fun _ _ => x) = x := by
  simp only [pairMean, ENNReal.tsum_mul_right, pair_referenceProbability_total, one_mul]

lemma pair_mono {n : ℕ} {f g : PathIncrements d n → PathIncrements d n → ℝ≥0∞}
    (h : ∀ a c, f a c ≤ g a c) : pairMean p n f ≤ pairMean p n g :=
  ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun c =>
    mul_le_mul_of_nonneg_left (h a c) bot_le

lemma pair_cut (m n : ℕ)
    (f : PathIncrements d (m+n) → PathIncrements d (m+n) → ℝ≥0∞)
    (g : PathIncrements d m → PathIncrements d m → ℝ≥0∞)
    (h : PathIncrements d n → PathIncrements d n → ℝ≥0∞)
    (cut : ∀ a b c e, f (Fin.append a c) (Fin.append b e) = g a b * h c e) :
    pairMean p (m+n) f = pairMean p m g * pairMean p n h := by
  unfold pairMean
  rw [tsum_pair_append, ← tsum_pair_multiply]
  apply tsum_congr
  intro a
  apply tsum_congr
  intro b
  apply tsum_congr
  intro c
  apply tsum_congr
  intro e
  rw [referencePathProbability_append,referencePathProbability_append,cut]
  ac_rfl

lemma pair_sum {n : ℕ} (f : PathIncrements d n → PathIncrements d n → ℝ)
    (hp : ∀ a c, 0 ≤ f a c) (r : ℝ≥0∞) (hr : r ≠ ∞)
    (he : pairMean p n (fun a c => ENNReal.ofReal (f a c)) = r) :
    HasSum (fun z : PathIncrements d n × PathIncrements d n =>
      (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
      f z.1 z.2) r.toReal := by
  let F := fun z : PathIncrements d n × PathIncrements d n =>
    referencePathProbability p z.1 * referencePathProbability p z.2 * ENNReal.ofReal (f z.1 z.2)
  have ht : ∑' z, F z = r := ENNReal.tsum_prod.trans he
  have hn : ∑' z, F z ≠ ∞ := ht.trans_ne hr
  have h := ENNReal.hasSum_toReal hn
  rw [← ENNReal.tsum_toReal_eq (fun z => ne_top_of_le_ne_top hn (ENNReal.le_tsum z)),ht] at h
  simpa only [F,ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp _ _)] using h

@[expose] noncomputable def expo {n : ℕ} (b : ℝ) (a c : PathIncrements d n) : ℝ :=
  Real.exp (-b * (pathCollisionLocalTime n a c : ℝ))

lemma expo_mean (n : ℕ) (b : ℝ) :
    let r := pairMean p n (fun a c => ENNReal.ofReal (expo b a c))
    r ≠ ∞ ∧ 0 < r ∧ r.toReal = referenceWalkCollisionLocalTimeLaplaceTransform p n b := by
  intro r
  have hb (a c : PathIncrements d n) : |-b * (pathCollisionLocalTime n a c : ℝ)| ≤ |b| * n := by
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (pathCollisionLocalTime n a c) : (0 : ℝ) ≤ _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    suffices pathCollisionLocalTime n a c ≤ n by exact_mod_cast this
    unfold pathCollisionLocalTime
    apply le_trans _ (show (∑ _ : Fin n, (1 : ℕ)) ≤ n by simp)
    exact Finset.sum_le_sum fun i _ => by split <;> omega
  have hn : r ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (|b| * n)))
    rw [← pairMean_const p n (ENNReal.ofReal (Real.exp (|b| * n)))]
    exact pair_mono p fun a c => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_abs_le (hb a c)))
  refine ⟨hn,?_,(pair_sum p (expo b) (fun _ _ => (Real.exp_pos _).le) _ hn rfl).tsum_eq.symm⟩
  apply lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos (-(|b| * n))))
  rw [← pairMean_const p n (ENNReal.ofReal (Real.exp (-(|b| * n))))]
  exact pair_mono p fun a c => ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (abs_le.mp (hb a c)).1)

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
