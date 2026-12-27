/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnPrice

/-! Almost commutativity in a fixed operator ball for words satisfying the small-ball test. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}


theorem near_pair (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^58260000)
    (o : 1 ∈ D) (sym : D⁻¹ = D) (bp : 0 ≤ b)
    (u : BallWord D L₁ n (invPower t 3000000001) b X)
    (v : BallWord D L₁ n (invPower t 3000000001) b Y)
    (x : ‖offset X‖ ≤ 1/4) (y : ‖offset Y‖ ≤ 1/4)
    (len : t^16*n ≤ L₁)
    (c : b ≤ tower t 22722000*(tower t 22724000)⁻¹) :
    commError (op X) Y ≤ (tower t 22722000)⁻¹ := by
  obtain ⟨k,e,r,l⟩ := turn_depth big
  have tp : 6000001 ≤ t := by omega
  have d : 2*dR E ≤ tower t 22722000 :=
    (mul_le_mul ((by norm_num : (2:ℝ) ≤ 80000).trans (tower_big tp _ (by decide : 2 ≤ 3)))
      (dim_ceiling big dim) (dR_nonneg _) (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise tp (by decide) (by omega)))
  have h := turn_induction o sym bp u v (x.trans (by norm_num : (1:ℝ)/4 ≤ 1/2/2))
    (y.trans (by norm_num : (1:ℝ)/4 ≤ 1/2/2)) (by norm_num) e
    ((Nat.mul_le_mul_right _ l).trans len) _ d (tower_one _ _)
  have g : (16:ℝ)^k ≤ tower t 22722000 := by
    rw [← Nat.cast_ofNat (n:=16),← Nat.cast_pow]
    exact poly_under big l ((by omega : 16 ≤ t).trans (Nat.le_self_pow (by decide) _)) (by decide)
  rw [← turn_norm]
  exact turn_root (tower_one _ _) (tower_pos _ _) (norm_nonneg _) (by positivity)
    (h.trans (mul_le_mul g c bp (tower_pos _ _).le)) (turn_price big r)

end Front
end BGT.Gap.Power.Rotations
