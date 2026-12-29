module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultA5
public import DirectedPolymer.PolymerComparisons.Providers.Support.PlaneLaw
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem C6 : (
∀ {d₁ d₂ : ℕ+} (p₁ : PMF (LatticeSite d₁)) (p₂ : PMF (LatticeSite d₂))
  (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν₁)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν₂)
  (h : ∀ N : ℕ, ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p₁ ν₁ β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p₂ ν₂ β₂ hExp₂ N)),
  partitionFunctionIntegrabilityExponent p₂ ν₂ β₂ hExp₂ ≤
    partitionFunctionIntegrabilityExponent p₁ ν₁ β₁ hExp₁
) := by
  intro d f p q ν ξ hn hx β γ e g hord
  apply sSup_le
  rintro b ⟨r,hr,rfl,hb⟩
  refine le_sSup ⟨r,hr,rfl,lt_of_le_of_lt (iSup_mono ?_) hb⟩
  intro n
  exact A5 _ _ (hord n) ((plane_law_facts p ν β e n).2.1.mono fun _ h => h.le)
    ((plane_law_facts q ξ γ g n).2.1.mono fun _ h => h.le) r hr

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
