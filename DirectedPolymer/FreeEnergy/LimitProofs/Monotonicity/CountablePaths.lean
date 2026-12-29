module

public import DirectedPolymer.FreeEnergy.LimitProofs.Monotonicity.FinitePaths
public import DirectedPolymer.FreeEnergy.Proofs.Concentration.TrajectoryLaw
public import DirectedPolymer.FreeEnergy.Proofs.Concentration.CountableApproximation
import Mathlib.Tactic

/-! Extend the finite-path comparison to arbitrary countable-support reference
walks using the previously certified positive-path logarithmic approximation.
The fixed positive-reference path controls the negative logarithmic part, so
no entropy or increment moment is required. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergyLimits
public section

lemma finite_partial_path_log_order {d : ℕ+} {n : ℕ}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (q : PMF (Fin n → LatticeSite d)) (S : Finset (Fin n → LatticeSite d))
    (hs : 0 < ∑ γ ∈ S, (q γ).toReal)
    (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
    (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν) :
    (∫ η : (ℕ+ × LatticeSite d) → ℝ, Real.log (∑ γ ∈ S, (q γ).toReal * Real.exp
      (β₂ * ∑ i : Fin n, η (⟨i.val + 1, Nat.succ_pos _⟩, γ i) - (n : ℝ) * cgf id ν β₂))
      ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν))) ≤
    ∫ η : (ℕ+ × LatticeSite d) → ℝ, Real.log (∑ γ ∈ S, (q γ).toReal * Real.exp
      (β₁ * ∑ i : Fin n, η (⟨i.val + 1, Nat.succ_pos _⟩, γ i) - (n : ℝ) * cgf id ν β₁))
      ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) := by
  let g (γ : S) (i : Fin n) : ℕ+ × LatticeSite d := (⟨i.val + 1, Nat.succ_pos _⟩, γ.val i)
  have hg (γ : S) : Function.Injective (g γ) := by
    intro i j hij
    exact Fin.ext (Nat.add_right_cancel (congrArg (fun z : ℕ+ × LatticeSite d => z.1.val) hij))
  have hsum : 0 < ∑ γ : S, (q γ.val).toReal := by
    rw [Finset.sum_coe_sort S (fun γ => (q γ).toReal)]
    exact hs
  have h := finite_path_log_partition_order_of_sum_pos ν hAbs n g hg
    (fun γ : S => (q γ.val).toReal) (fun _ => ENNReal.toReal_nonneg) hsum
    β₁ β₂ hβ₁ hβ hExp₁ hExp₂
  have hsum' (t : ℝ) (η : (ℕ+ × LatticeSite d) → ℝ) :
      (∑ γ : S, (q γ.val).toReal * Real.exp (t * ∑ i : Fin n,
        η ((⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+), γ.val i) - (n : ℝ) * cgf id ν t)) =
      ∑ γ ∈ S, (q γ).toReal * Real.exp (t * ∑ i : Fin n,
        η ((⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+), γ i) - (n : ℝ) * cgf id ν t) :=
    Finset.sum_coe_sort S (fun γ : Fin n → LatticeSite d => (q γ).toReal * Real.exp
      (t * ∑ i : Fin n, η ((⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+), γ i) - (n : ℝ) * cgf id ν t))
  change (∫ η : (ℕ+ × LatticeSite d) → ℝ, Real.log (∑ γ : S, (q γ.val).toReal * Real.exp
    (β₂ * ∑ i : Fin n, η ((⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+), γ.val i) -
      (n : ℝ) * cgf id ν β₂)) ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν))) ≤
    ∫ η : (ℕ+ × LatticeSite d) → ℝ, Real.log (∑ γ : S, (q γ.val).toReal * Real.exp
    (β₁ * ∑ i : Fin n, η ((⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+), γ.val i) -
      (n : ℝ) * cgf id ν β₁)) ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) at h
  simp_rw [hsum'] at h
  exact h

lemma canonical_expected_log_order {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
    (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
    (x : LatticeSite d) (n : ℕ) :
    (∫ η : (ℕ+ × LatticeSite d) → ℝ, Real.log
      ((normalizedPointToPlanePartitionFunction p ν β₂ hExp₂ η 0 n (Nat.zero_le _) x).toReal)
      ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν))) ≤
    ∫ η : (ℕ+ × LatticeSite d) → ℝ, Real.log
      ((normalizedPointToPlanePartitionFunction p ν β₁ hExp₁ η 0 n (Nat.zero_le _) x).toReal)
      ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) := by
  classical
  let P : Measure ((ℕ+ × LatticeSite d) → ℝ) := Measure.infinitePi (fun _ => ν)
  let ω (j : ℕ+ × LatticeSite d) (η : (ℕ+ × LatticeSite d) → ℝ) : ℝ := η j
  have hLaw (j : ℕ+ × LatticeSite d) : IdentDistrib (ω j) id P ν :=
    ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans Measure.map_id.symm⟩
  have hIndep : iIndepFun ω P :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
  let Γ := Fin (n - 0) → LatticeSite d
  let q : PMF Γ := DirectedPolymer.Internal.FreeEnergy.referenceTrajectoryDistribution p x n
  obtain ⟨γ₀, hγ₀⟩ := q.support_nonempty
  let F (β : ℝ) (S : Finset Γ) (η : (ℕ+ × LatticeSite d) → ℝ) :=
    Real.log (∑ γ ∈ S, (q γ).toReal * Real.exp
      (β * ∑ i : Fin (n - 0), η (⟨i.val + 1, Nat.succ_pos _⟩, γ i) -
        (n : ℝ) * cgf id ν β))
  have happrox (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
      Tendsto (fun S : Finset Γ => ∫ η, F β S η ∂P) atTop
        (nhds (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
          η 0 n (Nat.zero_le _) x).toReal) ∂P)) := by
    let X (γ : Γ) (η : (ℕ+ × LatticeSite d) → ℝ) := Real.exp
      (β * ∑ i : Fin (n - 0), η (⟨i.val + 1, Nat.succ_pos _⟩, γ i) -
        (n : ℝ) * cgf id ν β)
    let V (η : (ℕ+ × LatticeSite d) → ℝ) : ℝ≥0∞ := ∑' γ : Γ, q γ * ENNReal.ofReal (X γ η)
    have hV (η : (ℕ+ × LatticeSite d) → ℝ) : V η =
        normalizedPointToPlanePartitionFunction p ν β hExp η 0 n (Nat.zero_le _) x :=
      (DirectedPolymer.Internal.FreeEnergy.normalized_partition_trajectory_sum p ν β hExp η x n).symm
    have hm := DirectedPolymer.Internal.FreeEnergy.normalized_partition_integrable_mean_one
      p ν β hExp P ω hLaw hIndep 0 n (Nat.zero_le _) x
    have hT := DirectedPolymer.Internal.FreeEnergy.ae_pos_finite_and_integrable_log
      p ν β hExp hAbs P ω hLaw hIndep
    have hfin : ∀ᵐ η ∂P, V η ≠ ⊤ := by
      filter_upwards [hT.1] with η hη
      rw [hV]
      exact (hη x n).2.ne
    have hVi : Integrable (fun η => (V η).toReal) P :=
      hm.2.1.congr (Eventually.of_forall fun η => congrArg ENNReal.toReal (hV η).symm)
    have hXm (γ : Γ) : Measurable (X γ) := by dsimp only [X]; fun_prop
    have hlog := DirectedPolymer.Internal.FreeEnergy.trajectory_log_integrable ν β hAbs
      P ω hLaw n γ₀ ((n : ℝ) * cgf id ν β)
    have h := DirectedPolymer.Internal.FreeEnergy.countable_partial_log_convergence
      P q X hXm (fun _ _ => Real.exp_pos _) γ₀ hγ₀ hfin hVi hlog
    have hlim := h.2.2.2.2
    change Tendsto (fun S : Finset Γ => ∫ η, F β S η ∂P) atTop
      (nhds (∫ η, Real.log (V η).toReal ∂P)) at hlim
    simp_rw [hV] at hlim
    exact hlim
  have hevent : ∀ᶠ S : Finset Γ in atTop, γ₀ ∈ S :=
    eventually_atTop.mpr ⟨{γ₀}, fun S hS => hS (Finset.mem_singleton_self γ₀)⟩
  apply le_of_tendsto_of_tendsto (happrox β₂ hExp₂) (happrox β₁ hExp₁)
  filter_upwards [hevent] with S hS
  have hsmall : 0 < ∑ γ ∈ S, (q γ).toReal :=
    (ENNReal.toReal_pos ((q.mem_support_iff γ₀).mp hγ₀) (q.apply_ne_top γ₀)).trans_le
      (Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) hS)
  exact finite_partial_path_log_order ν hAbs q S hsmall β₁ β₂ hβ₁ hβ hExp₁ hExp₂

end
end DirectedPolymer.Internal.FreeEnergyLimits
