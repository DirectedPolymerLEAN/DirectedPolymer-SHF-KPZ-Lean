module

public import DirectedPolymer.EnvironmentTilts
public import DirectedPolymer.Spine
import DirectedPolymer.TiltedBlocksAndDisorder.Proofs.Restriction

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
public section

/-- A fixed path visits at most one site at each arrival time. Match its
one-site laws on the block with those of the restricted tilt. -/
theorem identDistrib_block_pathTiltedDisorderMeasure : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (a : PathIncrements d (N - m)) (B : Finset (ℕ+ × LatticeSite d)),
  let X := fun η (j : ↥B) => ω j.val η
  let Q := P.withDensity (fun η => ENNReal.ofReal
    (finiteEnvironmentTiltDensity (fun _ : ↥B => ν)
      (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m N hmN x a))
      (fun _ => β)
      (fun _ _ => hExp) (X η)))
  Set.InjOn (fun j : ↥B => j.val.1)
    (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m N hmN x a) : Set ↥B) ∧
    IsProbabilityMeasure Q ∧
    IdentDistrib X X (pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a) Q
) := by
  intro d Ω _ ν _ β hExp P _ ω hi hl m N hmN x a B X Q
  constructor
  · intro i hi' j hj' htime
    have hmem (k : ↥B)
        (hk : k ∈ Finset.univ.filter (fun k : ↥B => k.val ∈ spineSites m N hmN x a)) :
        k.val ∈ spineSites m N hmN x a := (Finset.mem_filter.mp hk).2
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hmem i hi')
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hmem j hj')
    have e := congrArg (fun p : ℕ+ × LatticeSite d => p.1.val) hr
    have f := congrArg (fun p : ℕ+ × LatticeSite d => p.1.val) hs
    have h : r = s := by
      have eq : i.val.1.val = j.val.1.val := congrArg PNat.val htime
      change m + r.val + 1 = i.val.1.val at e
      change m + s.val + 1 = j.val.1.val at f
      exact Fin.ext (Nat.add_left_cancel (Nat.add_right_cancel (e.trans (eq.trans f.symm))))
    subst s
    exact Subtype.ext (hr.symm.trans hs)
  · obtain ⟨_, ind, law⟩ :=
      pathTiltedDisorderMeasure_spec ν β hExp P ω hi hl m N hmN x a
    have hinj : Function.Injective (fun j : ↥B => j.val) := Subtype.val_injective
    have hib := hi.precomp hinj
    obtain ⟨_, prob, density⟩ := finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure
      (fun _ : ↥B => ν) (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m N hmN x a))
      (fun _ => β) (fun _ _ => hExp) P (fun j : ↥B => ω j.val) hib (fun j => hl j.val)
    obtain ⟨subInd, subLaw⟩ := iIndepFun_and_identDistrib_finite_environment_tilt
      (fun _ : ↥B => ν) (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m N hmN x a))
      (fun _ => β) (fun _ _ => hExp) P (fun j : ↥B => ω j.val) hib (fun j => hl j.val)
    rw [density] at prob subInd subLaw
    refine ⟨prob, identDistrib_of_coordinate_laws (ind.precomp hinj) subInd (fun j => ?_)⟩
    apply (law j.val).trans
    have h := subLaw j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.symm

end
end DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
