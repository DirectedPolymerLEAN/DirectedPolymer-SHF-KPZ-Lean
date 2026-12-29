module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.LapSum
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

lemma collision_prefix (m l : ℕ) (a c : PathIncrements d m) (x y : PathIncrements d l) :
    pathCollisionLocalTime m a c ≤
    pathCollisionLocalTime (m+l) (Fin.append a x) (Fin.append c y) := by
  unfold pathCollisionLocalTime
  simp only [pathPosition_eq_incrementPrefixSum,Nat.sub_zero,zero_add]
  rw [Fin.sum_univ_add]
  apply Nat.le_add_right_of_le
  apply Finset.sum_le_sum
  intro j _
  simp only [Fin.val_castAdd, incrementPrefixSum_append_left a x (Nat.succ_le_of_lt j.isLt),
    incrementPrefixSum_append_left c y (Nat.succ_le_of_lt j.isLt), le_refl]

lemma laplace_antitone (b : ℝ) (hb : 0 ≤ b) :
    Antitone (fun n => referenceWalkCollisionLocalTimeLaplaceTransform p n b) := by
  intro m n hmn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hmn
  dsimp only
  rw [← (expo_mean p (m+l) b).2.2, ← (expo_mean p m b).2.2]
  apply ENNReal.toReal_mono (expo_mean p m b).1
  let f := fun a c : PathIncrements d (m+l) =>
    ENNReal.ofReal (expo b (a ∘ Fin.castAdd l) (c ∘ Fin.castAdd l))
  have he : pairMean p (m+l) f =
      pairMean p m (fun a c => ENNReal.ofReal (expo b a c)) := by
    have e := pair_cut p m l f (fun a c => ENNReal.ofReal (expo b a c)) (fun _ _ => 1) (by
      intro a c x y
      simp [f, Function.comp_def])
    simpa only [pairMean_const,mul_one] using e
  rw [← he]
  apply pair_mono
  intro a c
  have hsplit (z : PathIncrements d (m+l)) :
      ∃ (z₁ : PathIncrements d m) (z₂ : PathIncrements d l), z = Fin.append z₁ z₂ :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := z) (m := m) (n := l)).symm⟩
  obtain ⟨a,x,rfl⟩ := hsplit a
  obtain ⟨c,y,rfl⟩ := hsplit c
  simp only [f,Function.comp_def,Fin.append_left,expo]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hb)
  exact_mod_cast collision_prefix m l a c x y

lemma G_eq (n : ℕ) :
    truncatedCollisionGreenFunction p n 0 0 =
      ∑ j ∈ Finset.range n, referenceWalkCollisionProbability p (j+1) := by
  simp only [truncatedCollisionGreenFunction, referenceWalkCollisionProbabilityFromSites,
    collision_probability_identity,pow_two]

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
