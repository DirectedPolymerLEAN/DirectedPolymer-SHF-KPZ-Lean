/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointPenalties.
Original source fingerprint: dd2eb537fb1097d80c221a884fab7d36b49105d682098831202de7e20a189a73.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.EndpointFibres
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.ShortPenalties
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.EndpointShortBounds

/-! Closed removal of all actual endpoint penalties. A full-span reference
supplies each fiber; the same joint short-update choice is used throughout. -/
open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
open DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
public section

theorem actual_endpoint_penalty_bound (ρ : ℝ) (hρ : 0<ρ) :
    let K : ℕ→ℝ := threeDimensionalRenewalGap
    let u : ℕ→ℝ := fun t=>DirectedPolymer.renewalMassFunction (fun _ g=>K g.val) 0 t (Nat.zero_le _)
    ∃ ε : ℝ,0<ε ∧ ε≤1/4 ∧ ∃ L0 : ℕ+,4≤L0.val ∧
      ∀L:ℕ+,L0≤L→∀n:ℕ,∀ν:Fin (n+1)→ℕ+,StrictMono ν→
        let s := fun j=>((ν j).val-1)*L.val
        let R := fun j=>(ν j).val*L.val
        let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
          ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
        let W := fun (y:Fin (n+1)→ℕ×ℕ)=>∏j,
          K ((y j).1-(if j.val=0 then 0 else (y ⟨j.val-1,by omega⟩).2))*u ((y j).2-(y j).1)
        ∀δ:ℝ,0≤δ→
          (∑x:(j:Fin (n+1))→↥(P j),W (fun j=>(x j).val)*
            ∏j,(δ+if (( (x j).val.2-(x j).val.1:ℕ):ℝ)≤ε*(L.val:ℝ) then 1 else 0))≤
          (δ+ρ)^(n+1)*(∑x:(j:Fin (n+1))→↥(P j),W (fun j=>(x j).val)) := by
  intro K u
  obtain ⟨ε,hε,hε1,L0,hL0,h⟩:=actual_endpoint_update_short_bound ρ hρ
  refine ⟨ε,hε,hε1,L0,hL0,?_⟩
  intro L hL n ν hν s R P W δ hδ
  let T := fun (i:Fin (n+1)) (v:↥(P i))=>((v.val.2-v.val.1:ℕ):ℝ)≤ε*(L.val:ℝ)
  have hupdate:=h L hL n ν hν
  have hfibre (i : Fin (n+1)) (y : (j:{j // j≠i})→↥(P j.val)) :
      (∑v:↥(P i),if T i v then
        W (fun j=>(((Equiv.piSplitAt i (fun j=>↥(P j))).symm (v,y)) j).val) else 0)≤
      ρ*(∑v:↥(P i),W (fun j=>(((Equiv.piSplitAt i (fun j=>↥(P j))).symm (v,y)) j).val)) := by
    let r : ↥(P i) := ⟨(s i+1,R i),endpoint_full_span_mem n L ν i⟩
    exact endpoint_update_short_bound_to_fibre P W T ρ hupdate i r y
  have hbound:=finite_coordinate_short_penalty_bound (fun j=>↥(P j))
    (fun x=>W (fun j=>(x j).val)) T δ ρ hδ hρ.le hfibre
  simpa only [Fintype.card_fin] using hbound

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
