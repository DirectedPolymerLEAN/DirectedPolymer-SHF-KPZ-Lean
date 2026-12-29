module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

/- The event at time zero is included. Only the part not covered at earlier
times enters the induction step. -/
lemma first_crossing_bound {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℕ m) (S : ℕ → Set Ω) (hS : ∀ n, MeasurableSet[F n] (S n))
    (T : Set Ω) (hT : MeasurableSet T) (N : ℕ) (K : ℝ≥0∞)
    (h : ∀ n ≤ N, ∀ A : Set Ω, MeasurableSet[F n] A → A ⊆ S n →
      P A ≤ K * P (A ∩ T)) :
    P {ζ | ∃ n ≤ N, ζ ∈ S n} ≤ K * P T := by
  let E (n : ℕ) := {ζ | ∃ j ≤ n, ζ ∈ S j}
  have he (n : ℕ) : E (n+1) = E n ∪ (S (n+1) \ E n) := by
    ext ζ
    simp only [E,Set.mem_ofPred_eq,Set.mem_union,Set.mem_sdiff]
    constructor
    · rintro ⟨j,hj,hζ⟩
      by_cases hh : ∃ k ≤ n, ζ ∈ S k
      · exact Or.inl hh
      · have hj' : j = n+1 := by
          by_contra hj'
          exact hh ⟨j,by omega,hζ⟩
        exact Or.inr ⟨hj' ▸ hζ,hh⟩
    · rintro (⟨j,hj,hζ⟩|⟨hζ,_⟩)
      · exact ⟨j,by omega,hζ⟩
      · exact ⟨n+1,le_rfl,hζ⟩
  have hm (n : ℕ) : MeasurableSet[F n] (E n) := by
    have hx : E n = ⋃ j, ⋃ (_ : j ≤ n), S j := by ext; simp [E]
    rw [hx]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => F.mono hj _ (hS j)
  have hp (n : ℕ) (hn : n ≤ N) : P (E n) ≤ K * P (E n ∩ T) := by
    induction n with
    | zero =>
      apply h 0 hn _ (hm 0)
      intro ζ hζ
      obtain ⟨j,hj,h'⟩ := hζ
      exact Nat.eq_zero_of_le_zero hj ▸ h'
    | succ n ih =>
      let A := S (n+1) \ E n
      have ha : MeasurableSet[F (n+1)] A :=
        (hS _).diff (F.mono (Nat.le_succ n) _ (hm n))
      have hd : Disjoint (E n) A := Set.disjoint_sdiff_right
      have he' : E (n+1) = E n ∪ A := he n
      have ha' : MeasurableSet A := F.le (n+1) _ ha
      rw [he', Set.union_inter_distrib_right, measure_union hd ha',
        measure_union (hd.mono Set.inter_subset_left Set.inter_subset_left) (ha'.inter hT), mul_add]
      exact add_le_add (ih (by omega)) (h _ hn A ha Set.sdiff_subset)
  exact (hp N le_rfl).trans (mul_le_mul_right (measure_mono Set.inter_subset_right) K)

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
