/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.RenewalComparison.MarkedChains.
Original source fingerprint: bbf2dcd64396481d78ba613ecd610e717333d710ebf9639834f2ab5eea0b6c2c.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.RenewalComparison.FiniteChains
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.WalkPinningCoarseGraining
import Mathlib.Tactic

/-! Convert the actual one-based marked-time expansion to a finite chain sum. -/

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.RenewalComparison
public section

theorem sum_subtype_finsets_eq_sum_powerset (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    (∑ A : Finset ↥S, f (A.map (Function.Embedding.subtype _))) =
      ∑ A ∈ S.powerset, f A := by
  apply Finset.sum_bij (fun A _ => A.map (Function.Embedding.subtype _))
  · intro A _
    apply Finset.mem_powerset.mpr
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    exact j.property
  · intro A _ B _ h
    exact Finset.map_injective _ h
  · intro B hB
    refine ⟨B.subtype (fun k => k ∈ S), Finset.mem_univ _, ?_⟩
    exact Finset.subtype_map_of_mem (fun k hk => (Finset.mem_powerset.mp hB) hk)
  · intro A _
    rfl

theorem sum_powerset_containing (S : Finset ℕ) (N : ℕ) (hN : N ∈ S)
    (f : Finset ℕ → ℝ) :
    (∑ A ∈ S.powerset, if N ∈ A then f A else 0) =
      ∑ A ∈ (S.erase N).powerset, f (insert N A) := by
  have hnot : N ∉ S.erase N := Finset.notMem_erase _ _
  calc
    _ = ∑ A ∈ (insert N (S.erase N)).powerset, if N ∈ A then f A else 0 := by
      rw [Finset.insert_erase hN]
    _ = _ := by
      rw [Finset.sum_powerset_insert hnot]
      have hzero : (∑ A ∈ (S.erase N).powerset, if N ∈ A then f A else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro A hA
        rw [ite_eq_right (fun h => hnot ((Finset.mem_powerset.mp hA) h))]
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl
      intro A _
      simp only [Finset.mem_insert_self, ite_true]

theorem finiteChainWeight_map_marked_times (w : ℕ → ℕ → ℝ) (N : ℕ)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    finiteChainWeight w 0 (A.map (Function.Embedding.subtype _)) =
      ∏ k ∈ A, w (walkPinningPreviousMarkedTime A k).val k.val := by
  unfold finiteChainWeight
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro k _
  rw [Finset.filter_map, Finset.sup_map, Nat.zero_max]
  rfl

theorem sum_marked_chains_eq_terminal_chain_sum (w : ℕ → ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    (∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
      if A.sup (fun k => k.val) = N then
        ∏ k ∈ A, w (walkPinningPreviousMarkedTime A k).val k.val
      else 0) = finiteTerminalChainSum w 0 (Finset.Icc 1 (N - 1)) N := by
  let terminal : ↥(Finset.Icc (1 : ℕ) N) := ⟨N, Finset.mem_Icc.mpr ⟨hN, le_rfl⟩⟩
  have hmem (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
      N ∈ A.map (Function.Embedding.subtype _) ↔ terminal ∈ A := by
    constructor
    · intro h
      obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp h
      have hjt : j = terminal := Subtype.ext heq
      exact hjt ▸ hj
    · intro h
      exact Finset.mem_map.mpr ⟨terminal, h, rfl⟩
  have herase : (Finset.Icc (1 : ℕ) N).erase N = Finset.Icc 1 (N - 1) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  calc
    _ = ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if N ∈ A.map (Function.Embedding.subtype _) then
          finiteChainWeight w 0 (A.map (Function.Embedding.subtype _)) else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      simp only [hmem, finiteChainWeight_map_marked_times,
        sup_marked_times_eq_iff_terminal_mem hN]
      rfl
    _ = ∑ A ∈ (Finset.Icc (1 : ℕ) N).powerset,
        if N ∈ A then finiteChainWeight w 0 A else 0 :=
      sum_subtype_finsets_eq_sum_powerset (Finset.Icc (1 : ℕ) N)
        (fun A => if N ∈ A then finiteChainWeight w 0 A else 0)
    _ = _ := by
      rw [sum_powerset_containing _ N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩), herase]
      rfl

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.RenewalComparison
