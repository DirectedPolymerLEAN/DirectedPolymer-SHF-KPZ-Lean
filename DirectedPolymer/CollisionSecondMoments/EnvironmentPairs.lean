module

public import DirectedPolymer.CollisionSecondMoments.Variance
public import DirectedPolymer.ReferenceWalk.PathCollisionLocalTime

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.CollisionSecondMoments
public section

/-- Products of two coordinates at each time factor across distinct times, even if
both coordinates within a time coincide. -/
theorem lintegral_prod_pairs {ι J Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : J → Ω → ℝ≥0∞)
    (hY : ∀ q, Measurable (Y q)) (hI : iIndepFun Y P)
    (A B : ι → J)
    (hsep : ∀ i j, i ≠ j → A i ≠ A j ∧ A i ≠ B j ∧ B i ≠ A j ∧ B i ≠ B j)
    (s : Finset ι) :
    (∫⁻ η, ∏ j ∈ s, (Y (A j) η * Y (B j) η) ∂P) =
      ∏ j ∈ s, ∫⁻ η, Y (A j) η * Y (B j) η ∂P := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, lintegral_const, measure_univ, mul_one]
  | cons i s hi ih =>
    simp only [Finset.prod_cons]
    rw [← ih]
    apply lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    · exact (hY _).mul (hY _)
    · exact Finset.measurable_prod _ (fun j _ => (hY _).mul (hY _))
    · let S : Set J := {A i, B i}
      let T : Set J := {q | ∃ j ∈ s, q = A j ∨ q = B j}
      have hdisj : Disjoint S T := by
        rw [Set.disjoint_left]
        intro q hq hq'
        obtain ⟨j, hj, haj | hbj⟩ := hq'
        · have hij : i ≠ j := fun h => hi (h ▸ hj)
          have h := hsep i j hij
          rcases hq with hq | hq
          · exact h.1 (hq.symm.trans haj)
          · exact h.2.2.1 (hq.symm.trans haj)
        · have hij : i ≠ j := fun h => hi (h ▸ hj)
          have h := hsep i j hij
          rcases hq with hq | hq
          · exact h.2.1 (hq.symm.trans hbj)
          · exact h.2.2.2 (hq.symm.trans hbj)
      let F : (S → ℝ≥0∞) → ℝ≥0∞ := fun z =>
        z ⟨A i, by simp [S]⟩ * z ⟨B i, by simp [S]⟩
      let G : (T → ℝ≥0∞) → ℝ≥0∞ := fun z =>
        ∏ j : s, z ⟨A j, ⟨j, j.property, Or.inl rfl⟩⟩ *
          z ⟨B j, ⟨j, j.property, Or.inr rfl⟩⟩
      have hF : Measurable F := (measurable_pi_apply _).mul (measurable_pi_apply _)
      have hG : Measurable G := by
        apply Finset.measurable_prod
        intro j hj
        exact (measurable_pi_apply _).mul (measurable_pi_apply _)
      have hind := (hI.indepFun_set S T hdisj hY).comp hF hG
      change IndepFun (fun η => Y (A i) η * Y (B i) η)
        (fun η => G (fun q => Y q η)) P at hind
      have heq : (fun η => G (fun q => Y q η)) =
          (fun η => ∏ j ∈ s, Y (A j) η * Y (B j) η) := by
        funext η
        exact Finset.prod_coe_sort s (fun j => Y (A j) η * Y (B j) η)
      rwa [heq] at hind

/-- Arrival coordinates at different times cannot coincide, even between two paths. -/
theorem pathArrival_pair_separated {d : ℕ+} (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a b : PathIncrements d (n - m)) :
    ∀ i j : Fin (n - m), i ≠ j →
      pathArrival m n hmn x a i ≠ pathArrival m n hmn x a j ∧
      pathArrival m n hmn x a i ≠ pathArrival m n hmn x b j ∧
      pathArrival m n hmn x b i ≠ pathArrival m n hmn x a j ∧
      pathArrival m n hmn x b i ≠ pathArrival m n hmn x b j := by
  intro i j hij
  have htime (a' b' : PathIncrements d (n - m)) :
      pathArrival m n hmn x a' i ≠ pathArrival m n hmn x b' j := by
    intro h
    apply hij
    apply Fin.ext
    have hh := congrArg (fun q : ℕ+ × LatticeSite d => q.1.val) h
    change m + i.val + 1 = m + j.val + 1 at hh
    omega
  exact ⟨htime a a, htime a b, htime b a, htime b b⟩

/-- Starting-site and time translation leave the two paths' collision event unchanged. -/
theorem pathArrival_eq_iff_collision {d : ℕ+} (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) (a b : PathIncrements d (n - m)) (j : Fin (n - m)) :
    pathArrival m n hmn x a j = pathArrival m n hmn x b j ↔
      pathPosition 0 (n - m) 0 a ⟨j.val + 1, Nat.zero_le _, Nat.succ_le_of_lt j.isLt⟩ =
      pathPosition 0 (n - m) 0 b ⟨j.val + 1, Nat.zero_le _, Nat.succ_le_of_lt j.isLt⟩ := by
  have hpos (c : PathIncrements d (n - m)) :
      (pathArrival m n hmn x c j).2 =
        x + pathPosition 0 (n - m) 0 c
          ⟨j.val + 1, Nat.zero_le _, Nat.succ_le_of_lt j.isLt⟩ := by
    simp only [pathArrival, pathPosition, Nat.sub_zero, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hh : (m + k.val + 1 ≤ m + j.val + 1) ↔ k.val + 1 ≤ j.val + 1 := by omega
    simp only [hh]
  constructor
  · intro h
    have h2 := congrArg Prod.snd h
    rw [hpos a, hpos b] at h2
    exact add_left_cancel h2
  · intro h
    apply Prod.ext
    · rfl
    · rw [hpos a, hpos b, h]

end
end DirectedPolymer.Internal.CollisionSecondMoments
