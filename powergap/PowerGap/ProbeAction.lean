/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeDetect
public import PowerGap.AdTrace

/-! Applying the finite probe lemma to a group action, retaining words in the original alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [Nontrivial H]

omit [FiniteDimensional ℝ E] in
theorem probe_action {μ : ℝ} (rep : Rot E →* Rot H) (one : 1 ∈ C)
    (pos : 0 ≤ δ) (mp : 1 ≤ m) (many : 4*(finrank ℝ H : ℝ) < m*δ^2)
    (pp : 0 ≤ μ) (more : 4*(finrank ℝ H : ℝ) < l*μ^2)
    (ap : 0 ≤ a) (en : (3/4:ℝ)^j*((finrank ℝ H:ℝ)*2^2) +
       (finrank ℝ H)*(l*δ+j*δ)^2 ≤ a^2) :
    ∃ s ⊆ C^(m^j), s.card ≤ j ∧ ∀ (x : H) (ε : ℝ), 0 ≤ ε →
      (∀ V ∈ s, ‖rep V x-x‖ ≤ ε) → ∀ V ∈ C, ‖rep V x-x‖ ≤ (2*a+μ)*‖x‖ + 2*(j*ε) := by
  have unit : (1 : Rot H) ∈ C.image rep := mem_image.mpr ⟨1,one,map_one rep⟩
  obtain ⟨S,sub,c,f⟩ := probe_detect unit pos mp many pp more ap en
  rw [← image_pow] at sub
  have r (Z : Rot H) : ∃ V : Rot E, Z ∈ S → V ∈ C^(m^j) ∧ rep V = Z := by
    by_cases h : Z ∈ S
    · obtain ⟨V,w,v⟩ := mem_image.mp (sub h)
      exact ⟨V,fun _ => ⟨w,v⟩⟩
    exact ⟨1,fun z => (h z).elim⟩
  choose g q using r
  refine ⟨S.image g,?_,card_image_le.trans c,?_⟩
  · intro V w
    obtain ⟨Y,z,rfl⟩ := mem_image.mp w
    exact (q Y z).1
  intro x ε ep obs V v
  refine f x ε ep ?_ (rep V) (mem_image_of_mem _ v)
  intro Y y
  have u := obs (g Y) (mem_image_of_mem _ y)
  rw [(q Y y).2] at u
  exact u

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_comm_eq (U V : Rot E) :
    ‖act V (op U)-op U‖ = ‖op V*op U-op U*op V‖ := by
  rw [← op_right V (act V (op U)-op U),sub_mul,act,mul_assoc _ (op V⁻¹),
    ← map_mul op V⁻¹ V,inv_mul_cancel,map_one,mul_one]

end Sketch
end BGT.Gap.Power.Rotations
