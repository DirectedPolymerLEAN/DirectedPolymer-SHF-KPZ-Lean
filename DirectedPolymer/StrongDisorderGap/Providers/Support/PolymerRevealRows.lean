module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.EndpointPartitionKernel
public import DirectedPolymer.StrongDisorderGap.Providers.Support.FiniteKernelReveal
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RevealRowSums
import Mathlib.Tactic

/- Adapted from the Path Overlap Lean formalization, PolymerRevealRows. See the unit credit record. -/

/-! Partial polymer profiles at actual positive manuscript times. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
open DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
public section

@[expose] noncomputable def polymerRowAverage {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ+) : FiniteKernel (LatticeSite d) :=
  stepKernel hd * endpointPartitionKernel hd ν β hExp ω ((n : ℕ) - 1)

@[expose] noncomputable def polymerRevealRow {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (n : ℕ+) (i : ℕ) :
    FiniteKernel (LatticeSite d) :=
  kernelReveal (polymerRowAverage hd ν β hExp ω n)
    (endpointPartitionKernel hd ν β hExp ω n.val) (sitePrefix s i)

theorem polymerRowAverage_nonneg {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ+) : ∀ x, 0 ≤ (polymerRowAverage hd ν β hExp ω n).coeff x :=
  finiteKernel_mul_nonneg _ _ (stepKernel_nonneg hd)
    (endpointPartitionKernel_nonneg hd ν β hExp ω _)

theorem polymerRowFinal_coeff {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ+) (x : LatticeSite d) :
    (endpointPartitionKernel hd ν β hExp ω n.val).coeff x =
      (polymerRowAverage hd ν β hExp ω n).coeff x *
        realWeight ν β hExp (ω (n, x)) := by
  have hn : n.val - 1 + 1 = n.val := by have h := n.pos; omega
  have h := endpointPartitionKernel_step hd ν β hExp ω (n.val - 1) x
  have ht : (⟨n.val - 1 + 1, by have hpos := n.pos; omega⟩ : ℕ+) = n := Subtype.ext hn
  rw [ht, hn] at h
  change (endpointPartitionKernel hd ν β hExp ω n.val).coeff x =
    realWeight ν β hExp (ω (n, x)) *
      (stepKernel hd * endpointPartitionKernel hd ν β hExp ω (n.val - 1)).coeff x at h
  simpa only [polymerRowAverage, mul_comm] using h

theorem polymerRevealRow_zero {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (n : ℕ+) :
    polymerRevealRow hd ν β hExp ω s n 0 = polymerRowAverage hd ν β hExp ω n := by
  rw [polymerRevealRow, sitePrefix_zero, kernelReveal_empty]

theorem polymerRowAverage_support_box {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ+) (N : ℕ) (hn : n.val ≤ N) :
    (polymerRowAverage hd ν β hExp ω n).coeff.support ⊆ walkBox hd N := by
  exact averagedEndpointPartitionKernel_support_box hd ν β hExp ω (n.val - 1) N
    (by have h := n.pos; omega)

theorem polymerRevealRow_full_box {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ+) (N : ℕ) (hn : n.val ≤ N) :
    polymerRevealRow hd ν β hExp ω (walkBox hd N) n (walkBox hd N).card =
      endpointPartitionKernel hd ν β hExp ω n.val := by
  rw [polymerRevealRow, sitePrefix_full]
  exact kernelReveal_full _ _ _ (polymerRowAverage_support_box hd ν β hExp ω n N hn)
    (endpointPartitionKernel_support_box hd ν β hExp ω n.val N hn)

theorem polymerRevealRow_nonneg {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (n : ℕ+) (i : ℕ) :
    ∀ x, 0 ≤ (polymerRevealRow hd ν β hExp ω s n i).coeff x :=
  kernelReveal_nonneg _ _ _ (polymerRowAverage_nonneg hd ν β hExp ω n)
    (endpointPartitionKernel_nonneg hd ν β hExp ω _)

theorem polymerRevealRow_envelope {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (n : ℕ+) (i : ℕ) (x : LatticeSite d) :
    (polymerRevealRow hd ν β hExp ω s n i).coeff x ≤
      (polymerRowAverage hd ν β hExp ω n + endpointPartitionKernel hd ν β hExp ω n.val).coeff x :=
  kernelReveal_le_add _ _ _ (polymerRowAverage_nonneg hd ν β hExp ω n)
    (endpointPartitionKernel_nonneg hd ν β hExp ω _) x

theorem polymerRevealRow_step {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (n : ℕ+) (i : ℕ) (hi : i < s.card) :
    polymerRevealRow hd ν β hExp ω s n (i + 1) =
      polymerRevealRow hd ν β hExp ω s n i +
        AddMonoidAlgebra.single (cyclicSite s hs i)
          ((polymerRowAverage hd ν β hExp ω n).coeff (cyclicSite s hs i) *
            (realWeight ν β hExp (ω (n, cyclicSite s hs i)) - 1)) := by
  unfold polymerRevealRow
  rw [sitePrefix_succ_cyclicSite s hs i hi]
  exact kernelReveal_insert_weighted _ _ _ _ (cyclicSite_notMem_prefix s hs i hi) _
    (polymerRowFinal_coeff hd ν β hExp ω n _)

theorem polymerRevealRow_le_pointMax {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (n : ℕ+) (i N : ℕ)
    (hn : n.val ≤ N) (x : LatticeSite d) :
    (polymerRevealRow hd ν β hExp ω s n i).coeff x ≤
      normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N := by
  apply kernelReveal_le
  · exact averagedEndpointPartitionKernel_le_pointMax hd ν β hExp ω (n.val - 1) N (by omega)
  · exact endpointPartitionKernel_le_pointMax hd ν β hExp ω n.val N hn

theorem polymerRevealRow_mass_le_planeMax {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (n : ℕ+) (i N : ℕ)
    (hn : n.val ≤ N) : kernelMass (polymerRevealRow hd ν β hExp ω s n i) ≤
      2 * normalizedPartitionFunctionMax hd ν β hExp ω N := by
  have h := kernelMass_reveal_le (polymerRowAverage hd ν β hExp ω n)
    (endpointPartitionKernel hd ν β hExp ω n.val) (sitePrefix s i)
    (polymerRowAverage_nonneg hd ν β hExp ω n) (endpointPartitionKernel_nonneg hd ν β hExp ω _)
  simp only [polymerRowAverage, kernelMass_averagedEndpointPartitionKernel,
    kernelMass_endpointPartitionKernel] at h
  have hprev := (normalizedPartitionFunctionMaxima_spec hd ν β hExp ω N).1 (n.val - 1) (by omega)
  have hcur := (normalizedPartitionFunctionMaxima_spec hd ν β hExp ω N).1 n.val hn
  change kernelMass (polymerRevealRow hd ν β hExp ω s n i) ≤ _ at h
  linarith only [h, hprev, hcur]

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
