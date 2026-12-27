/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalBall

/-! Telescope the displacement of any vector close to every conjugate exceptional space. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


theorem quiet_motion (q : ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖)
    (p : 0 ≤ b) (h : ‖Qᗮ.starProjection v‖ ≤ a) : ‖Z v-v‖ ≤ b*‖v‖+2*a := by
  have k := (q _ (Q.starProjection_apply_mem v)).trans
    (mul_le_mul_of_nonneg_left (Q.norm_starProjection_apply_le v) p)
  have l := norm_sub_le (Z (Qᗮ.starProjection v)) (Qᗮ.starProjection v)
  rw [Z.norm_map] at l
  have e : Z v-v = (Z (Q.starProjection v)-Q.starProjection v) +
      (Z (Qᗮ.starProjection v)-Qᗮ.starProjection v) := by
    rw [sub_add_sub_comm,← map_add,starProjection_add_starProjection_orthogonal]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add k (l.trans (by linarith only [h])))

theorem NormalWord.action (u : NormalWord A₁ T n X)
    (q : ∀ Z ∈ T, ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖)
    (p : 0 ≤ b) (h : ∀ V ∈ A₁, ‖Qᗮ.starProjection (V.symm v)‖ ≤ a) :
    ‖X v-v‖ ≤ (n:ℝ)*(b*‖v‖+2*a) := by
  induction u with
  | one => simp
  | @letter V Z l r =>
    rw [Nat.cast_one,one_mul]
    change ‖V (Z (V.symm v))-v‖ ≤ _
    rw [← V.symm.norm_map, map_sub,V.symm_apply_apply]
    simpa only [V.symm.norm_map] using quiet_motion (q Z r) p (h V l)
  | @mul i j Y Z _ _ r s =>
    change ‖Y (Z v)-v‖ ≤ _
    rw [Nat.cast_add,add_mul,add_comm ((i:ℝ)*_)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Y v) _).trans (add_le_add ?_ r)
    rw [← map_sub,Y.norm_map]
    exact s
  | @inv i Y _ r =>
    change ‖Y.symm v-v‖ ≤ _
    rw [← Y.norm_map,map_sub,Y.apply_symm_apply,norm_sub_rev]
    exact r

end Front
end BGT.Gap.Power.Rotations
