/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.WalkGreenFiniteness.
Original source fingerprint: 05ccd98015e3631f55fd0b4b6043a4401dc913944879ab40e8fbc3bcbcc610a9.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.WalkThreeStepBlock
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.FiniteKernelMixtures
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

open scoped BigOperators
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
public section

theorem simpleWalkKernel_summable {d : ℕ} (hd : 3 ≤ d) (x : LatticeSite d) :
    Summable (fun n : ℕ => (simpleWalkKernel (by omega : 0 < d) ^ n).coeff x) := by
  let μ := simpleWalkKernel (by omega : 0 < d)
  let ν := embeddedThreeCoordinateKernel hd
  let q : ℝ := 6 / (d : ℝ) ^ 3
  let ρ : FiniteKernel (LatticeSite d) := μ ^ 3 - q • ν
  obtain ⟨hq0, hq1⟩ := threeStepSuccessProbability_bounds hd
  have hμ : ∀ y, 0 ≤ μ.coeff y := simpleWalkKernel_nonneg _
  have hmassμ : kernelMass μ = 1 := simpleWalkKernel_mass _
  have hρ : ∀ y, 0 ≤ ρ.coeff y := by
    intro y
    change 0 ≤ (μ ^ 3).coeff y - (q • ν).coeff y
    exact sub_nonneg.mpr (simpleWalkKernel_cube_dominates hd y)
  have hmassρ : kernelMass ρ = 1 - q := by
    dsimp only [ρ]
    rw [map_sub, map_pow, hmassμ, kernelMass_smul, embeddedThreeCoordinateKernel_mass]
    ring
  have hblock : μ ^ 3 = q • ν + ρ := by dsimp only [ρ]; abel
  exact finiteKernel_summable_of_three_step_mixture μ ν ρ q hq0 hq1 hμ hmassμ hρ hmassρ
    hblock (fun k => normalizedCentralBinomial (k / 2) ^ 3)
    (fun k => pow_nonneg (normalizedCentralBinomial_nonneg (k / 2)) 3)
    summable_repeated_normalizedCentralBinomial_cube
    (embeddedThreeCoordinateKernel_pow_le hd) x

theorem walkCollisionGreenFunction_lt_top {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    walkCollisionGreenFunction hd < ⊤ := by
  have hi : Function.Injective (fun j : ℕ+ => 2 * (j : ℕ)) := by
    intro i j h
    change 2 * (i : ℕ) = 2 * (j : ℕ) at h
    apply PNat.coe_injective
    omega
  have hs : Summable (fun j : ℕ+ =>
      (simpleWalkKernel hd ^ (2 * (j : ℕ))).coeff 0) :=
    (simpleWalkKernel_summable hd3 0).comp_injective hi
  have hn (j : ℕ+) : 0 ≤ (simpleWalkKernel hd ^ (2 * (j : ℕ))).coeff 0 :=
    finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) _ _
  unfold walkCollisionGreenFunction
  simp_rw [walkCollisionProbability_eq_return_coeff]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
  exact ENNReal.ofReal_lt_top

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
