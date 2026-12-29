module
public import Mathlib.Order.Disjointed
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Adapted from the private Path Overlap Lean project, StrongDisorderThreshold/
EndpointRestartAtoms.lean. Li, Sun, Wei and Zhang, Appendix A, lines 2544–2603.
Keep the countable ordered partition and use the library filtration separately. -/
open Set

@[expose] def endpointRestartAtom {α : Type*} (B : ℕ → ℕ → Set α) (n i : ℕ) : Set α :=
  disjointed (fun m => ⋃ r, B m r) n ∩ disjointed (B n) i

theorem mem_endpointRestartAtom {α : Type*} (B : ℕ → ℕ → Set α) (n i : ℕ) (z : α) :
    z ∈ endpointRestartAtom B n i ↔
      z ∈ B n i ∧ (∀ m < n, ∀ r, z ∉ B m r) ∧ (∀ r < i, z ∉ B n r) := by
  simp only [endpointRestartAtom, disjointed_eq_inter_compl, mem_inter_iff,
    mem_iInter, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨⟨_, ht⟩, hs, hp⟩
    exact ⟨hs, ht, hp⟩
  · rintro ⟨hs, ht, hp⟩
    exact ⟨⟨⟨i, hs⟩, ht⟩, hs, hp⟩

theorem endpointRestartAtom_subset {α : Type*} (B : ℕ → ℕ → Set α) (n i : ℕ) :
    endpointRestartAtom B n i ⊆ B n i :=
  fun _ h => (mem_endpointRestartAtom B n i _).1 h |>.1

theorem pairwise_disjoint_endpointRestartAtom {α : Type*} (B : ℕ → ℕ → Set α) :
    Pairwise (fun q r : ℕ × ℕ => Disjoint
      (endpointRestartAtom B q.1 q.2) (endpointRestartAtom B r.1 r.2)) := by
  rintro ⟨n, i⟩ ⟨m, j⟩ hne
  by_cases hnm : n = m
  · subst m
    have hij : i ≠ j := by intro hij; exact hne (by subst j; rfl)
    exact ((disjoint_disjointed (B n)) hij).mono inter_subset_right inter_subset_right
  · exact ((disjoint_disjointed (fun m => ⋃ r, B m r)) hnm).mono
      inter_subset_left inter_subset_left

theorem iUnion_endpointRestartAtom {α : Type*} (B : ℕ → ℕ → Set α) :
    (⋃ n, ⋃ i, endpointRestartAtom B n i) = ⋃ n, ⋃ i, B n i := by
  apply Subset.antisymm
  · exact iUnion_mono fun n => iUnion_mono fun i => endpointRestartAtom_subset B n i
  · intro z hz
    have ht : z ∈ ⋃ n, disjointed (fun m => ⋃ r, B m r) n := by
      rwa [iUnion_disjointed]
    obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    have hs : z ∈ ⋃ i, disjointed (B n) i := by
      rw [iUnion_disjointed]
      exact disjointed_subset (fun m => ⋃ r, B m r) n hn
    obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, hn, hi⟩⟩

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
