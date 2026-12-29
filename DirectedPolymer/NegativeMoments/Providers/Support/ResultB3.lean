module
public import DirectedPolymer.NegativeMoments.Providers.Support.LogTail
public import DirectedPolymer.NegativeMoments.Providers.Support.PathFacts
public import DirectedPolymer.NegativeMoments.Providers.Support.ResultB2
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.StoppedMoments.B1
public import DirectedPolymer.Frozen.StoppedMoments.B2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r) (q : ℝ) (hq : 0 < q),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  let logW := fun n ζ => Real.log (W n ζ).toReal
  (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P) < ∞ →
    (∫⁻ ζ, (⨆ n : ℕ, ENNReal.ofReal |logW n ζ|) ^ q ∂P) < ∞
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x r hr q hq W L g hI
  let I := ∫⁻ z, L z ^ (-r) ∂P
  have hm := path_facts p ν β e P ω hi hl x
  have hmX (n : ℕ) : AEMeasurable (fun z => ENNReal.ofReal |g n z|) P :=
    (hm.1 n).ennreal_toReal.log.norm.ennreal_ofReal
  apply tail_integral (AEMeasurable.iSup hmX) hq hr I.toReal
  intro y hy
  have hA : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
  let τ := firstCrossingTime W (ENNReal.ofReal (Real.exp y))
  let E := {z | τ z < ⊤}
  let D := {z | (⨅ n, W n z) ≤ ENNReal.ofReal (Real.exp (-y))}
  have hsub : {z | ENNReal.ofReal y < ⨆ n : ℕ, ENNReal.ofReal |g n z|} ⊆ E ∪ D := by
    intro z hz
    change ENNReal.ofReal y < ⨆ n : ℕ, ENNReal.ofReal |g n z| at hz
    obtain ⟨n,hn⟩ := lt_iSup_iff.mp hz
    have hh : y < |Real.log (W n z).toReal| := (ENNReal.ofReal_lt_ofReal_iff
      (show 0 < |g n z| from ENNReal.ofReal_pos.mp (bot_le.trans_lt hn))).mp hn
    have hp : 0 < (W n z).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg fun h => by
      rw [← h, Real.log_zero, abs_zero] at hh
      exact hy.not_ge hh.le
    rcases lt_abs.mp hh with hh|hh
    · left
      have hn0 : 1 ≤ n := by
        by_contra! h
        have hz0 : W 0 z = 1 := by
          dsimp only [W]
          rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_zero_duration]
        rw [show n = 0 by omega, hz0, ENNReal.toReal_one, Real.log_one] at hh
        exact hy.not_ge hh.le
      change τ z < ⊤
      apply lt_top_iff_ne_top.mpr
      intro ht
      have hlt := (firstCrossingTime_and_valueAtFirstCrossing W (ENNReal.ofReal (Real.exp y)) z).2.1.mp ht n hn0
      have hf := ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
      exact hlt.not_ge ((ENNReal.ofReal_le_iff_le_toReal hf).mpr
        ((Real.lt_log_iff_exp_lt hp).mp hh).le)
    · right
      have hfin : W n z ≠ ∞ := by
        intro hz'
        rw [hz', ENNReal.toReal_top] at hp
        exact lt_irrefl _ hp
      refine (iInf_le (fun j => W j z) n).trans ?_
      exact ((ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr
        ((Real.log_lt_iff_lt_exp hp).mp (by linarith))).le
  have hE : P E ≤ 1 / ENNReal.ofReal (Real.exp y) :=
    (normalizedPointToPlane_first_crossing_identity_and_probability_le p ν β e P ω hi hl x _ hA).2
  have hD : P D ≤ ENNReal.ofReal (Real.exp (-y)) ^ r * I :=
    B2 p ν β e P ω hi hl x r hr _ (Real.exp_pos _)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hE hD).trans_eq ?_))
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,
    show -r * y = -y * r by ring, Real.exp_mul, ENNReal.ofReal_toReal hI.ne,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hr.le, one_div, Real.exp_neg,
    ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
