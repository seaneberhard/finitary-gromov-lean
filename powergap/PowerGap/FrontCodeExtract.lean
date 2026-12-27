/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCodeCount

/-! Extract a family separated in normalized Hilbert--Schmidt norm with a four-coordinate loss. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}


def HSSeparated (D : Finset (Rot E)) (r : ℝ) :=
  ∀ U ∈ D, ∀ V ∈ D, U ≠ V → r < ‖frame (op U) - frame (op V)‖

omit [DecidableEq (Rot E)] in
theorem hs_scale [Nontrivial E] (u : ‖frame (op X) - frame (op Y)‖ ≤ 1/10^10) :
    ‖vec (op X-op Y)‖^2 ≤ dR E/10^20 := by
  rw [vec_to_frame,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (dR_nonneg E),frame_sub]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u 2) (dR_nonneg E)).trans_eq
    (by ring)

theorem FieldDesign.code_extract (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (words : ∀ X ∈ A₁, AtMost ((relatives s B)^windowN t 22710000 η) T
      (heightN t 22702000) X)
    (sep : UDSeparated A₁ ρ)
    (floor : 4*(tower t 22704000)⁻¹ ≤ ρ)
    (fit : 10+ρ ≤ 2^k*ρ) :
    ∃ A ⊆ A₁, HSSeparated A (1/10^11) ∧ A₁.card ≤ A.card*2^(k*4) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp ((Nat.zero_le _).trans_lt z.high)
  obtain ⟨A,a,b,c⟩ := net_exists A₁ (fun X => frame (op X))
    (by norm_num : (0:ℝ) ≤ 1/10^11)
  refine ⟨A,a,b,?_⟩
  let C (V : Rot E) := A₁.filter fun X => ‖frame (op X)-frame (op V)‖ ≤ 1/10^11
  have e (V : Rot E) : C V ⊆ A₁ := filter_subset _ _
  have l (V : Rot E) : (C V).card ≤ 2^(k*4) := by
    apply m.local_count z (C V) id (fun _ j => words _ (e V j)) _
      (fun _ j _ l => sep _ (e V j) _ (e V l)) floor fit
    intro X x Y y
    apply hs_scale
    have r := (mem_filter.mp x).2
    have u := (mem_filter.mp y).2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (frame (op V)) _).trans ?_
    rw [norm_sub_rev (frame (op V))]
    exact (add_le_add r u).trans (by norm_num)
  have sub : A₁ ⊆ A.biUnion C := by
    intro X x
    obtain ⟨V,v,g⟩ := c X x
    exact mem_biUnion.mpr ⟨V,v,mem_filter.mpr ⟨x,g⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum fun V _ => l V).trans_eq (by rw [sum_const,smul_eq_mul])

end Front
end BGT.Gap.Power.Rotations
