/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCodeLocal

/-! Local packing in operator distance costs at most four coordinates. -/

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


theorem FieldDesign.local_count {Ω : Type} (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (w : Finset Ω) (R : Ω → Rot E)
    (words : ∀ i ∈ w, AtMost ((relatives s B)^windowN t 22710000 η) T
      (heightN t 22702000) (R i))
    (loc : ∀ i ∈ w, ∀ j ∈ w, ‖vec (op (R i)-op (R j))‖^2 ≤ dR E/10^20)
    (sep : ∀ i ∈ w, ∀ j ∈ w, i ≠ j → ρ < ‖op (R i)-op (R j)‖)
    (floor : 4*(tower t 22704000)⁻¹ ≤ ρ)
    (fit : 10+ρ ≤ 2^k * ρ) : w.card ≤ 2^(k*4) := by
  by_cases ne : w.Nonempty
  · obtain ⟨i₀,h₀⟩ := ne
    have g := (pulse_ranks z.big z.high.le m.rank).1
    obtain ⟨x,h,n⟩ := perp_unit (P:=Q) (by omega)
    let U (i : Ω) := (R i₀)⁻¹ * R i
    let code (i : Ω) := lineCode J K x (U i)
    have j := height_factor z.big (le_refl (heightN t 22702000)) (by decide)
      (by decide : 22702000 < 22704000) (by decide : 2 ≤ 80000)
    have u (i : Ω) (e : i ∈ w) :
        AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22704000) (U i) :=
      ((words i₀ h₀).inv.mul (words _ e)).weaken (by omega) (Subset.refl _)
    have l (i : Ω) (e : i ∈ w) : ‖vec (offset (U i))‖^2 ≤ dR E/10^20 := by
      unfold U
      rw [relative_hs]
      exact loc i e i₀ h₀
    have r : 0 < ρ := lt_of_lt_of_le (mul_pos (by norm_num) (inv_pos.mpr (tower_pos _ _))) floor
    have b (i : Ω) (_ : i ∈ w) : ‖code i‖ ≤ 1 :=
      ((fieldLine J K x).norm_starProjection_apply_le (U i x)).trans_eq
        (((U i).norm_map _).trans n)
    have a (i : Ω) (e : i ∈ w) (j : Ω) (f : j ∈ w) (ne : i ≠ j) :
        ρ/10+ρ/10 ≤ ‖code i-code j‖ := by
      have v := m.code_pair z (u i e) (u j f) (l i e) (l j f)
        (by unfold U;rw [shift_hs];exact loc i e j f) h n
      change ‖op ((R i₀)⁻¹ * R i)-op ((R i₀)⁻¹ * R j)‖ ≤ 3*‖code i-code j‖ + _ at v
      rw [shift_distance] at v
      linarith only [v,floor,r,sep i e j f ne]
    refine (ball_count w code (l:=k) (by positivity) ?_ b a).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (line_rank_le _ _ _)))
    linarith only [fit]
  simp [not_nonempty_iff_eq_empty.mp ne]

end Front
end BGT.Gap.Power.Rotations
