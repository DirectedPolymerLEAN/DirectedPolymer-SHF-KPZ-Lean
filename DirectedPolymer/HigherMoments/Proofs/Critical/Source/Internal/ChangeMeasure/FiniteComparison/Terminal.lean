/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Terminal.
Original source fingerprint: 79d52f35e03aa23eb39d22974a680a04dee9fb05161a36ab428ca612cd9bcc8f.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.FiniteComparison.Rows
import Lean.Elab.Tactic.Omega

/-! The terminal block has no outgoing kernel; zero internal duration remains. -/
open scoped BigOperators
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure.FiniteComparison
public section

theorem terminal_short_le (K u : ℕ → ℝ) (c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (hu : ∀n,0≤u n)
    (hlo : ∀n:ℕ,0<n → c/((n:ℝ)+1)^(3/2:ℝ)≤K n)
    (hhi : ∀n:ℕ,0<n → K n≤C/((n:ℝ)+1)^(3/2:ℝ))
    (L s p r : ℕ) (hL : 4≤L) (hp : p≤s) (hr : r≤L/4)
    (hU : 0<∑t∈Finset.range (L/4+1),u t) :
    (∑a∈Finset.Icc (s+1) (s+L),
      if s+L-a≤r then K (a-p)*u (s+L-a) else 0) ≤
      ((3*C/c)*((∑t∈Finset.range (r+1),u t)/(∑t∈Finset.range (L/4+1),u t)))*
        ∑a∈Finset.Icc (s+1) (s+L),K (a-p)*u (s+L-a) := by
  have hquarter := quarter_half_bounds L hL
  have h := column_short_le K u c C hc hC hu hlo hhi (L/4) (s+1) (s+L) p r
    (by omega) (by omega) (by omega) (by omega) hr hU
  simpa only [mul_comm] using h

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure.FiniteComparison
