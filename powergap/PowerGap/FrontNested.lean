/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTransport

/-! Passing small displacement through a nested pair of tracked spaces. -/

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
variable [FiniteDimensional ℝ F] {t : Finset I} {r y : ℕ} {b : I}

variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem nested (L : E →ₗᵢ[ℝ] F) (P : Submodule ℝ E) :
    (L.comp P.subtypeₗᵢ).toLinearMap.range ≤ L.toLinearMap.range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨x.val,rfl⟩

omit [FiniteDimensional ℝ E] in
theorem inner_displacement (a : Shadows L U X δ)
    (b : Quiet (L.comp P.subtypeₗᵢ).toLinearMap.range U η)
    {v : E} (h : v ∈ Pᗮ) :
    ‖X v-v‖ ≤ (δ+η)*‖v‖ := by
  have e : L v ∈ (L.comp P.subtypeₗᵢ).toLinearMap.rangeᗮ := by
    rw [mem_orthogonal]
    rintro _ ⟨w,rfl⟩
    change ⟪L (w:E),L v⟫ = 0
    rw [L.inner_map_map]
    exact h w w.prop
  have z := b.moves e
  rw [L.norm_map] at z
  rw [← L.norm_map (X v-v),map_sub,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (L v)) _).trans ?_
  rw [norm_sub_rev (L (X v))]
  exact add_le_add (a v) z

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem inner_scale (big : 80000 ≤ (p:ℝ)) (tiny : ρ ≤ ((p:ℝ)^24)⁻¹)
    (sm : δ ≤ ρ) :
    1/20000 + 2*((p:ℝ)^4*(2*δ)) + 2*((p:ℝ)^7)⁻¹ ≤ 1/10000 ∧
      (p:ℝ)^4*(2*δ)+((p:ℝ)^7)⁻¹ ≤ ((p:ℝ)^6)⁻¹ := by
  have a : 1 ≤ (p:ℝ) := by linarith
  have e : 2 ≤ (p:ℝ)^1 := by rw [pow_one]; linarith
  have m : (p:ℝ)^4*(2*δ) ≤ ((p:ℝ)^7)⁻¹ :=
    (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ ((p:ℝ)^8)⁻¹)).trans
      (quiet_scale big (sm.trans tiny)).2.2
  exact ⟨by linarith only [m,inv_small big (by decide : 1 ≤ (7:ℕ))],
    (add_le_add m le_rfl).trans ((two_mul _).symm.le.trans (pay_inv a e (by decide)))⟩


end Front
end BGT.Gap.Power.Rotations
