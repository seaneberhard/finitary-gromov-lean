/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOrientLaw

/-! The covering cost for a finite projection law is below the scalar mesh. -/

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


variable {t d : ℕ} {a b : ℝ}

theorem orient_count (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    (↑(t^27187999*d^2+0+1:ℕ):ℝ) ≤ tower t 22830000 := by
  have h : 6000001 ≤ t := by omega
  obtain ⟨p,m,_⟩ := pair_room big
  have one : 2 ≤ pairScale t := by linarith
  have a := (show (d:ℝ) ≤ power t 58260000 from Nat.cast_le.mpr dim).trans m
  have c := ((power_mono h (by decide : 27187999 ≤ (58260000:ℕ)))).trans m
  have q : 1 ≤ pairScale t := by linarith
  rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow d]
  calc
    _ ≤ pairScale t*(pairScale t)^2+1 :=
      add_le_add (mul_le_mul c (pow_le_pow_left₀ (by positivity) a _) (by positivity)
        (zero_le_one.trans q)) le_rfl
    _ ≤ pairScale t ^ 4 := by
      rw [← pow_succ' _ 2,show (2:ℕ)+1=3 by decide,pow_succ' _ 3]
      linarith only [one_le_pow₀ q (n:=3),
        mul_le_mul_of_nonneg_right one (show 0 ≤ pairScale t^3 by positivity)]
    _ ≤ _ := tower_raise h (by decide) (by omega)

theorem orient_box (big : 120000000 ≤ t) (low : (tower t 27187998)⁻¹ ≤ δ) (tiny : δ ≤ 1) :
    2+δ ≤ 2^(t^27187999)*δ := by
  have b : 6000001 ≤ t := by omega
  have p := tower_pos t 27187998
  have a : 3 ≤ tower t 27187998 := le_trans (by norm_num) (tower_big b _ (by decide))
  have r : (tower t 27187998)^2 ≤ tower t 27187999 := tower_raise b (by decide) (by omega)
  have l : 3*tower t 27187998 ≤ tower t 27187999 :=
    (mul_le_mul_of_nonneg_right a p.le).trans ((sq _).symm.le.trans r)
  refine (by linarith : 2+δ ≤ 3).trans ?_
  exact ((le_mul_inv_iff₀ p).mpr l).trans
    (mul_le_mul_of_nonneg_left low (tower_pos _ _).le)


end Front
end BGT.Gap.Power.Rotations
