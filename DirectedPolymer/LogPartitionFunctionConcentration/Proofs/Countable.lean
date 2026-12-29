module

public import DirectedPolymer.LogPartitionFunctionConcentration.Proofs.Product
public import DirectedPolymer.FreeEnergy.Proofs.Concentration.PolymerMgf
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
open DirectedPolymer.Internal.FreeEnergy
public section

theorem full_finite_field_centered_mgf {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β δ : ℝ)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hOpp : Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    {n : ℕ} (S : Finset (Fin n → LatticeSite d))
    (w : (Fin n → LatticeSite d) → ℝ)
    (hw : ∀ γ ∈ S, 0 ≤ w γ) (hwSum : ∑ γ ∈ S, w γ = 1)
    (t : ℝ) (ht : |t| ≤ δ) :
    let F (η : Ω) := finiteFieldLogPartition S w β (fun j => ω j η)
    Integrable (fun η => Real.exp (t * (F η - ∫ ξ, F ξ ∂P))) P ∧
      (∫ η, Real.exp (t * (F η - ∫ ξ, F ξ ∂P)) ∂P) ≤
        Real.exp ((n : ℝ) * layerCoefficient ν β δ * t ^ 2) := by
  have h := full_integral_exp_mul_sub_finitePathLogPartition_le_at
    hAbs hδ0 hδ1 hExp hOpp S hw hwSum t ht
  exact centered_mgf_of_identDistrib P (concentrationEnvironmentLaw ν) _ _
    (identDistrib_finiteFieldLogPartition ν P ω hLaw hIndep S w β) t _ h.1 h.2
theorem full_normalized_finite_partial_mgf {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β δ : ℝ)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hOpp : Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    {n : ℕ} (q : PMF (Fin n → LatticeSite d))
    (S : Finset (Fin n → LatticeSite d)) (hs : 0 < ∑ γ ∈ S, (q γ).toReal)
    (t : ℝ) (ht : |t| ≤ δ) :
    let F (η : Ω) := Real.log (∑ γ ∈ S, (q γ).toReal * Real.exp
      (β * ∑ i : Fin n, ω (⟨i.val + 1, Nat.succ_pos _⟩, γ i) η - (n : ℝ) * cgf id ν β))
    Integrable F P ∧
      Integrable (fun η => Real.exp (t * (F η - ∫ ξ, F ξ ∂P))) P ∧
      (∫ η, Real.exp (t * (F η - ∫ ξ, F ξ ∂P)) ∂P) ≤
        Real.exp ((n : ℝ) * layerCoefficient ν β δ * t ^ 2) := by
  classical
  intro F
  let s : ℝ := ∑ γ ∈ S, (q γ).toReal
  let w (γ : Fin n → LatticeSite d) := (q γ).toReal / s
  let B : ℝ := Real.log s - (n : ℝ) * cgf id ν β
  let G (η : Ω) := finiteFieldLogPartition S w β (fun j => ω j η)
  have hwsum : (∑ γ ∈ S, w γ) = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, div_self hs.ne']
  have hw (γ : Fin n → LatticeSite d) (_hγ : γ ∈ S) : 0 ≤ w γ :=
    div_nonneg ENNReal.toReal_nonneg hs.le
  have hG : Integrable G P :=
    integrable_finiteFieldLogPartition ν hAbs P ω hLaw hIndep S w hw hwsum β
  have hshift (η : Ω) : F η = B + G η :=
    finite_partial_log_eq_shift q S hs β ((n : ℝ) * cgf id ν β) (fun j => ω j η)
  have hFi : Integrable F P := ((integrable_const B).add hG).congr
    (Eventually.of_forall (fun η => (hshift η).symm))
  have hMean : (∫ η, F η ∂P) = B + ∫ η, G η ∂P := by
    simp_rw [hshift]
    rw [integral_add (integrable_const B) hG, integral_const, probReal_univ, one_smul]
  have hcenter : (fun η => Real.exp (t * (F η - ∫ ξ, F ξ ∂P))) =
      (fun η => Real.exp (t * (G η - ∫ ξ, G ξ ∂P))) := by
    funext η
    rw [hshift, hMean]
    apply congrArg Real.exp
    apply congrArg (t * ·)
    ring
  have h := full_finite_field_centered_mgf ν β δ hAbs hExp hOpp hδ0 hδ1 P ω hLaw hIndep
    S w hw hwsum t ht
  rw [hcenter]
  exact ⟨hFi, h.1, h.2⟩
theorem full_polymer_centered_mgf {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j))
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    (x : LatticeSite d) (n : ℕ) (_hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hOpp : Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν)
    (t : ℝ) (ht : |t| ≤ δ) :
    let G (η : Ω) : ℝ := Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal)
    Integrable (fun η => Real.exp (t * (G η - ∫ ξ, G ξ ∂P))) P ∧
    (∫ η, Real.exp (t * (G η - ∫ ξ, G ξ ∂P)) ∂P) ≤
      Real.exp ((n : ℝ) * layerCoefficient ν β δ * t ^ 2) := by
  classical
  intro G
  let Γ := Fin (n - 0) → LatticeSite d
  let q : PMF Γ := referenceTrajectoryDistribution p x n
  let X (γ : Γ) (η : Ω) : ℝ := Real.exp
    (β * ∑ i : Fin (n - 0), ω (⟨i.val + 1, Nat.succ_pos _⟩, γ i) η -
      (n : ℝ) * cgf id ν β)
  let V (η : Ω) : ℝ≥0∞ := ∑' γ : Γ, q γ * ENNReal.ofReal (X γ η)
  let F (S : Finset Γ) (η : Ω) : ℝ := Real.log (∑ γ ∈ S, (q γ).toReal * X γ η)
  have hV (η : Ω) : V η = normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x :=
    (normalized_partition_trajectory_sum p ν β hExp (fun j => ω j η) x n).symm
  have hM := normalized_partition_integrable_mean_one p ν β hExp P ω hLaw hIndep
    0 n (Nat.zero_le n) x
  have hT := ae_pos_finite_and_integrable_log p ν β hExp hAbs P ω hLaw hIndep
  have hfin : ∀ᵐ η ∂P, V η ≠ ⊤ := by
    filter_upwards [hT.1] with η hη
    rw [hV]
    exact (hη x n).2.ne
  have hVint : Integrable (fun η => (V η).toReal) P :=
    hM.2.1.congr (Eventually.of_forall (fun η => congrArg ENNReal.toReal (hV η).symm))
  obtain ⟨γ0, hγ0⟩ := q.support_nonempty
  have hXmeas (γ : Γ) : Measurable (X γ) := by
    dsimp only [X]
    fun_prop
  have hXpos (γ : Γ) (η : Ω) : 0 < X γ η := Real.exp_pos _
  have hlog := trajectory_log_integrable ν β hAbs P ω hLaw n γ0
    ((n : ℝ) * cgf id ν β)
  have happrox := countable_partial_log_convergence P q X hXmeas hXpos γ0 hγ0 hfin hVint hlog
  have hVfun : V = (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x) := funext hV
  change (∀ S, Measurable (F S)) ∧ Integrable (fun η => Real.log (V η).toReal) P ∧
    (∀ S, γ0 ∈ S → Integrable (F S) P) ∧
    (∀ᵐ η ∂P, Tendsto (fun S : Finset Γ => F S η) atTop
      (nhds (Real.log (V η).toReal))) ∧
    Tendsto (fun S : Finset Γ => ∫ η, F S η ∂P) atTop
      (nhds (∫ η, Real.log (V η).toReal ∂P)) at happrox
  rw [hVfun] at happrox
  have hevent : ∀ᶠ S : Finset Γ in atTop, γ0 ∈ S :=
    eventually_atTop.mpr ⟨{γ0}, fun S hS => hS (Finset.mem_singleton_self γ0)⟩
  have hsmall (S : Finset Γ) (hS : γ0 ∈ S) :
      0 < ∑ γ ∈ S, (q γ).toReal := by
    have hq : 0 < (q γ0).toReal :=
      ENNReal.toReal_pos ((q.mem_support_iff γ0).mp hγ0) (q.apply_ne_top γ0)
    exact hq.trans_le (Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) hS)
  have hpart (S : Finset Γ) (hS : γ0 ∈ S) :=
    full_normalized_finite_partial_mgf ν β δ hAbs hExp hOpp hδ0 hδ1 P ω hLaw hIndep
      q S (hsmall S hS) t ht
  exact uniform_mgf_le_of_tendsto P (atTop : Filter (Finset Γ)) F G
    (fun S => (happrox.1 S).aemeasurable) happrox.2.2.2.1 happrox.2.2.2.2 t
    (Real.exp ((n : ℝ) * layerCoefficient ν β δ * t ^ 2))
    (hevent.mono (fun S hS => (hpart S hS).2.1))
    (hevent.mono (fun S hS => (hpart S hS).2.2))

end
end DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
