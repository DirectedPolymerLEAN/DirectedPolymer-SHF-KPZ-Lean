/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalTail.
Original source fingerprint: 507b41d4712a8015a12243108b0fe829d6ec613c01b69614bcb8517b879831f0.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningQuadraticTailLimits
import DirectedPolymer.HigherMoments.Proofs.Critical.Source.WalkPinningChangeWeight

/-! The actual change penalty is controlled by its unconditional square moment.
The square-moment producer is a local premise of this ordinary tail helper. -/

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
open DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
open DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
public section

theorem change_epsilon_le_square_moment {d : ℕ} (hd : 0 < d) (L : ℕ+)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (K C : ℝ) (hK : 0 < K)
    (hsecond : (∑ s : WalkSteps d L.val,
      (walkPinningBlockQuadraticForm hd L s 1 (by simp)) ^ (2 : ℕ)) /
        (2 * (d : ℝ)) ^ L.val ≤ C) :
    walkPinningChangeEpsilon hd L K γ hγ hγ1 ≤
      (C / K ^ (2 : ℕ)) ^ ((1 - γ) / γ) := by
  unfold walkPinningChangeEpsilon
  apply Real.rpow_le_rpow (average_walk_indicator_nonneg hd _) _
    (div_pos (sub_pos.mpr hγ1) hγ).le
  exact finite_average_tail_le_second_moment
    (fun s => walkPinningBlockQuadraticForm hd L s 1 (by simp))
    (pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) _) hK hsecond

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
