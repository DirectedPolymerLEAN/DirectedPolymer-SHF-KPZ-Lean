module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

theorem B1 : (
∀ {Ω : Type u} (W : ℕ → Ω → ℝ≥0∞) (A : ℝ≥0∞) (ζ : Ω),
  let τ := firstCrossingTime W A
  let H := valueAtFirstCrossing W A
  (∀ n : ℕ, τ ζ = (n : WithTop ℕ) ↔
    1 ≤ n ∧ A ≤ W n ζ ∧ ∀ k : ℕ, 1 ≤ k → k < n → W k ζ < A) ∧
  (τ ζ = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → W n ζ < A) ∧
  (τ ζ = ⊤ → H ζ = 0) ∧
  (∀ n : ℕ, τ ζ = (n : WithTop ℕ) → H ζ = W n ζ)
) := by
  intro Ω W A ζ
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    unfold firstCrossingTime
    constructor
    · intro h
      obtain ⟨j, ⟨hj, hjn⟩, hhit⟩ := hittingAfter_le_iff.mp h.le
      have early (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) : W k ζ < A :=
        lt_of_not_ge (fun ha => h.not_lt (hittingAfter_lt_iff.mpr ⟨k, ⟨hk, hkn⟩, show W k ζ ∈ Set.Ici A from ha⟩))
      have heq : j = n := hjn.eq_or_lt.resolve_right fun hj' => (early j hj hj').not_ge hhit
      subst j
      exact ⟨hj, hhit, early⟩
    · rintro ⟨hn, hh, he⟩
      refine le_antisymm (hittingAfter_le_iff.mpr ⟨n, ⟨hn, le_rfl⟩, hh⟩) (le_of_not_gt ?_)
      intro h
      obtain ⟨k, ⟨hk, hkn⟩, hmem⟩ := hittingAfter_lt_iff.mp h
      exact (he k hk hkn).not_ge hmem
  · simp only [firstCrossingTime, hittingAfter_eq_top_iff, Set.mem_Ici, not_le]
  · intro h
    simp [valueAtFirstCrossing, h]
  · intro n h
    simp [valueAtFirstCrossing, stoppedValue, h]
    rfl

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
