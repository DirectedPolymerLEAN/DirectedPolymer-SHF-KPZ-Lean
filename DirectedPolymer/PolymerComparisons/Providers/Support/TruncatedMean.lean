module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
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

/- Truncation at one gives a supermartingale. The bounded convergence argument
uses the same normalization as CriticalInverseTemperature.bounded_test. -/
lemma truncated_mean_bound {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (hw : WeakDisorder p ν β e P ω x) :
    let c := ∫⁻ ζ, min (normalizedPointToPlanePartitionFunctionLowerLimit p ν β e
      (fun j => ω j ζ) x) 1 ∂P
    0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, c.toReal ≤
      ∫ w, min w 1 ∂normalizedPointToPlanePartitionFunctionLaw p ν β e n := by
  intro c
  let L (ζ : Ω) := normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun j => ω j ζ) x
  let W (n : ℕ) (ζ : Ω) := normalizedPointToPlanePartitionFunction p ν β e
    (fun j => ω j ζ) 0 n (Nat.zero_le _) x
  let V (n : ℕ) (ζ : Ω) := min (W n ζ) 1
  let F := disorderFiltration ω hm
  have hL : ∀ᵐ ζ ∂P, 0 < L ζ := (disorderPhases_iff_lowerLimit p ν β e P ω hm hi hl x).1.mp hw
  obtain ⟨hmL, _, _, ht⟩ :=
    normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β e P ω hm hi hl x
  have hW (n : ℕ) : Measurable (W n) :=
    (normalizedPointToPlanePartitionFunction_first_moment p ν β e P ω hm hi hl
      0 n (Nat.zero_le _) x).1
  have ht' : Tendsto (fun n : ℕ => ∫⁻ ζ, V n ζ ∂P) atTop (𝓝 c) := by
    apply tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
    · exact fun n => ((hW n).min measurable_const).aemeasurable
    · exact fun n => Eventually.of_forall (fun ζ => min_le_right _ _)
    · simp
    · exact ht.mono fun ζ h => h.2.min tendsto_const_nhds
  refine ⟨?_,?_,?_⟩
  · apply pos_of_ne_zero
    intro hz
    have hz' := (lintegral_eq_zero_iff' (f := fun ζ => min (L ζ) 1)
      ((hmL.min measurable_const).aemeasurable)).mp hz
    obtain ⟨ζ, hζ,hzζ⟩ := (hL.and hz').exists
    exact (lt_min hζ zero_lt_one).ne hzζ.symm
  · exact le_trans (lintegral_mono (g := fun _ => 1) (fun ζ => min_le_right _ _)) (by simp)
  intro k
  have hk : c ≤ ∫⁻ ζ, V k ζ ∂P := by
    refine le_of_tendsto ht' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [← lintegral_condLExp (F.le k) P (V n)]
    apply lintegral_mono_ae
    have h1 := condLExp_mono (mΩ := F k) (P := P)
      (show V n ≤ᵐ[P] W n from ae_of_all _ fun _ => min_le_left _ _)
    have h2 := condLExp_mono (mΩ := F k) (P := P)
      (show V n ≤ᵐ[P] fun _ => 1 from ae_of_all _ fun _ => min_le_right _ _)
    rw [condLExp_const (F.le k) P] at h2
    have h3 : condLExp (F k) P (W n) =ᵐ[P] W k :=
      (normalizedPointToPlanePartitionFunction_martingale_property p ν β e P ω hm hi hl x).2 k n hn
    filter_upwards [h1,h2,h3] with ζ hζ1 hζ2 hζ3
    exact le_min (hζ1.trans_eq hζ3) hζ2
  rw [integral_min_plane_law p ν β e k 1 zero_le_one]
  apply ENNReal.toReal_mono (cap_lintegral_finite _ _ 1)
  have hd := StrongDisorderGap.Proofs.restart_plane_time_law p ν β e P ω hi hl 0 k x
  simp only [Nat.zero_add] at hd
  rw [ENNReal.ofReal_one]
  exact hk.trans_eq (hd.comp (show Measurable (fun w : ℝ≥0∞ => min w 1) by fun_prop)).lintegral_eq

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
