module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartSetup
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


theorem ratio_estimates {d : ℕ+} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P)
    (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d)
    (f : ℝ → ℝ) (hf : Measurable f)
    (lo up sqB : ℝ → ℝ) (B : ℝ) (hB : ∀ i ∈ Set.Icc (0:ℝ) 1, sqB i ≤ B)
    (hstep : ∀ (π : LatticeSite d → ℝ) (U : LatticeSite d → Ω → ℝ),
      (∀ i, 0 ≤ π i) → HasSum π 1 → iIndepFun U P →
      (∀ i, IdentDistrib (U i) (fun r => (normalizedDisorderWeight ν β hExp r).val) P ν) →
      (∀ i η, 0 < U i η) →
      let Z := fun ξ => f (∑' i, π i * U i ξ)
      let q := ∑' i, π i^2
      Integrable (fun ξ => Z ξ ^ 2) P ∧ lo q ≤ (∫ ξ, Z ξ ∂P) ∧
        (∫ ξ, Z ξ ∂P) ≤ up q ∧ (∫ ξ, Z ξ ^ 2 ∂P) ≤ sqB q) :
    let F := disorderFiltration ω hm
    let W := fun (n : ℕ) η => (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le _) x).toReal
    let I := fun (n : ℕ) η =>
      let w := gibbsFactor β (fun j => ω j η)
      if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
        predictiveEndpointOverlap p w 0 (n + 1) (Nat.zero_lt_succ n) x h
      else 0
    let Δ := fun (n : ℕ) η => f (W (n+1) η / W n η)
    ∀ n, Measurable[F (n+1)] (Δ n) ∧ MemLp (Δ n) 2 P ∧
      ∀ᵐ η ∂P, lo (I n η) ≤ P[Δ n | F n] η ∧ P[Δ n | F n] η ≤ up (I n η) ∧
        P[fun ξ => Δ n ξ ^ 2 | F n] η ≤ sqB (I n η) := by
  intro F W I Δ n
  obtain ⟨hw,_,_,_,hI,hr⟩ := past_and_layer p ν β hExp P ω hm hi hl x
  obtain ⟨G,X,U,hG,hFG,hx,hu,hU,hD,hP,hZ⟩ := hr n
  let _ : MeasurableSpace Ω := mΩ
  let g := fun z : (LatticeSite d → ℝ) × (LatticeSite d → ℝ) => f (∑' i, z.1 i * z.2 i)
  have hg : Measurable g := hf.comp (Measurable.tsum fun i =>
    ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))
  have heq : (fun η => g (X η,U η)) =ᵐ[P] Δ n :=
    hZ.mono fun η h => congrArg f h.2.2.2.symm
  have heq2 : (fun η => g (X η,U η)^2) =ᵐ[P] fun η => Δ n η^2 :=
    heq.mono fun η h => congrArg (fun r : ℝ => r^2) h
  have H : ∀ᵐ η ∂P, Integrable (fun ξ => g (X η,U ξ)^2) P ∧
      lo (I n η) ≤ (∫ ξ, g (X η,U ξ) ∂P) ∧ (∫ ξ, g (X η,U ξ) ∂P) ≤ up (I n η) ∧
      (∫ ξ, g (X η,U ξ)^2 ∂P) ≤ sqB (I n η) := by
    filter_upwards [hZ] with η hη
    rw [show I n η = _ from hη.2.2.1]
    exact hstep (X η) (fun i ξ => U ξ i) hη.1 hη.2.1 hU hD hP
  obtain ⟨hL,h₁,h₂⟩ := fresh_square (F.le n) hG hFG hx hu g hg (B := B)
    (H.mono fun η h => ⟨h.1,h.2.2.2.trans (hB _ (hI n η))⟩)
  refine ⟨hf.comp ((hw (n+1)).div ((hw n).mono (F.mono (Nat.le_succ n)) le_rfl)),
    hL.ae_eq heq,?_⟩
  filter_upwards [H,(condExp_congr_ae (m := F n) heq.symm).trans h₁,
    (condExp_congr_ae (m := F n) heq2.symm).trans h₂] with η h h1 h2
  rw [h1,h2]
  exact h.2

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
