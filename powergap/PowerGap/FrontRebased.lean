/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontComplement

/-! The complementary action lifts to words of twice the length, with the same absolute error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable {P : Submodule ℝ F} {T : I → Rot P} [DecidableEq (Rot F)] {G : Finset (Rot F)}

theorem shadow_inv {k : ℕ} (m : U ∈ (symmetric G)^k) : U⁻¹ ∈ (symmetric G)^k :=
  sym_sub (D:={U}) (singleton_subset_iff.mpr m)
    (mem_insert_of_mem (mem_union_right _ (Finset.mem_inv.mpr ⟨U,mem_singleton_self _,rfl⟩)))

theorem rebased [DecidableEq (Rot P)] {b : I} (hb : b ∈ s)
    (mem : ∀ i ∈ s, A i ∈ (symmetric G)^k) (w : Follows s A (A b) P T η) :
    Admits P.subtypeₗᵢ (s.image T) G (2*k) η := by
  intro X hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨(A b)⁻¹*A i,?_,?_⟩
  · rw [two_mul,pow_add]
    exact mul_mem_mul (shadow_inv (mem b hb)) (mem i hi)
  intro v
  rw [← (A b).norm_map,map_sub]
  change ‖A b ((A b).symm (A i v))-A b (T i v)‖ ≤ _
  rw [(A b).apply_symm_apply]
  exact w i hi v

end Front
end BGT.Gap.Power.Rotations
