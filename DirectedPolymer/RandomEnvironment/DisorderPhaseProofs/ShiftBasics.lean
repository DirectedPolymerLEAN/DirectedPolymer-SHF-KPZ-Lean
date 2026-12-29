module

public import DirectedPolymer.RandomEnvironment.EnvironmentShift

set_option autoImplicit false
namespace DirectedPolymer.Internal.DisorderPhases
public section

theorem environmentShift_zero_and_comp_proof : (
∀ {d : ℕ+} (ω : ℕ+ × LatticeSite d → ℝ),
  environmentShift 0 0 ω = ω ∧
  ∀ (m n : ℕ) (x y : LatticeSite d),
    environmentShift m x (environmentShift n y ω) = environmentShift (m + n) (x + y) ω
) := by
  intro d ω
  constructor
  · funext j
    rcases j with ⟨⟨k, hk⟩, z⟩
    simp only [environmentShift, zero_add, PNat.mk_coe]
  · intro m n x y
    funext j
    apply congrArg ω
    apply Prod.ext
    · apply Subtype.ext
      change n + (m + (j.1 : ℕ)) = (m + n) + (j.1 : ℕ)
      exact (Nat.add_left_comm n m (j.1 : ℕ)).trans (Nat.add_assoc m n (j.1 : ℕ)).symm
    · exact (add_left_comm y x j.2).trans (add_assoc x y j.2).symm

end
end DirectedPolymer.Internal.DisorderPhases
