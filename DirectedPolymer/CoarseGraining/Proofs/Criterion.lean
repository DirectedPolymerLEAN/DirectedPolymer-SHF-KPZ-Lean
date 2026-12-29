module

public import DirectedPolymer.CoarseGraining.Proofs.Geometric
public import DirectedPolymer.CoarseGraining.Proofs.Iteration
public import DirectedPolymer.CoarseGraining.Proofs.CellExpectation
public import DirectedPolymer.CoarseGraining.Proofs.UniformThreshold
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CoarseGraining.Proofs
public section

theorem normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c) (θ C : ℝ)
  (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C),
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (hAbs : Integrable (fun r : ℝ => |r|) ν)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
      (g : LatticeSite d → ((ℕ+ × LatticeSite d) → ℝ) → ℝ)
      (hMeas : ∀ i, Measurable (g i))
      (hPos : ∀ i η, 0 < g i η),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
      (∀ i, (∫⁻ η, (ENNReal.ofReal (g i η)) ^ (-θ / (1 - θ)) ∂P) ≤
        ENNReal.ofReal C) →
      (∀ i, ∀ x ∈ coarseLatticeCell l i,
        (∫⁻ η, ENNReal.ofReal (g i η) *
          normalizedPointToPlanePartitionFunction p ν β hExp η
            0 n.val (Nat.zero_le _) x ∂P) ≤ ENNReal.ofReal δ) →
      normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log (1 / 2) / (θ * (n.val : ℝ)) ∧
        normalizedFreeEnergy p ν β hExp hAbs < 0
) := by
  intro d c hc θ C hθ hθ1 hC
  obtain ⟨δ, hδ, hrow⟩ := uniform_cell_threshold d c hc θ C hθ hθ1 hC
  refine ⟨δ, hδ, ?_⟩
  intro p hSub ν _ β hExp hAbs l n hn g hMeas hPos P hCost hSmall
  let cell := fun (x : LatticeSite d) (b : Fin d.val) => x b / (l.val : ℤ)
  have hcell (x : LatticeSite d) : x ∈ coarseLatticeCell l (cell x) :=
    (cell_coordinates l x (cell x)).mp rfl
  let μ := Measure.pi (fun _ : Fin (n.val - 0) => p.toMeasure)
  let a (i j : LatticeSite d) := min (ENNReal.ofReal δ)
    (⨆ z : ↥(coarseLatticeCell l i),
      μ {v | pathPosition 0 n.val z.val v ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈ coarseLatticeCell l j})
  have hq : 0 < (1/2 : ℝ) := by norm_num
  have estimate := fractional_moment_bound_of_coarse_graining p ν β hExp n θ (1/2)
    hθ hθ1 hq cell (fun i η => min (g i η) 1)
    (fun i => (hMeas i).min measurable_const) (fun i η => lt_min (hPos i η) zero_lt_one)
    (fun _ => C+1) (fun _ => by positivity) a
    (fun i => truncated_cost P (g i) _ C hC (hCost i))
    (fun x j => two_cell_bounds p ν β hExp l n (cell x) j x (hcell x) (g (cell x)) δ
      (hSmall (cell x) x (hcell x)))
    (hrow p hSub l n hn) 0
  have finish := normalizedFreeEnergy_le_of_geometric_moment_bound p ν β hExp hAbs P
    (fun j (η : (ℕ+ × LatticeSite d) → ℝ) => η j)
    (iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id))
    (fun j => ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans
        Measure.map_id.symm⟩)
    0 n θ 1 (1/2) hθ zero_lt_one hq (fun k => by
      simpa only [ENNReal.ofReal_one, one_mul] using estimate k)
  exact ⟨finish.1, finish.2 (by norm_num)⟩

end
end DirectedPolymer.Internal.CoarseGraining.Proofs
