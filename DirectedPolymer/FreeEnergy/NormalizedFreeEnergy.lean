module

public import DirectedPolymer.FreeEnergy
public import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer
public section
@[expose] noncomputable def normalizedFreeEnergy
    {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν) : ℝ :=
  Classical.choose ((exists_unique_normalized_free_energy_limit p ν β hExp hAbs
    (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν))
    (fun j (η : (ℕ+ × LatticeSite d) → ℝ) => η j)
    (fun j => ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans
        Measure.map_id.symm⟩)
    (iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id))).exists)

end
end DirectedPolymer
