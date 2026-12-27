/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExtraRank

/-! A finite rank schedule for the scalar block. The logarithmic error growth is smaller than one full tolerance step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


variable {i t d : ℕ}

def rankStep (t : ℕ) := tower t 100000

def rankTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  η * (tower t 22830000)^k * (rankStep t ^ 32)^i

theorem rank_width (a : 120000000 ≤ t) :
    80000 ≤ rankStep t ∧ ((t^58260000:ℕ):ℝ) ≤ rankStep t ∧
    (rankStep t ^ 32)^(t^22435000) ≤ tower t 22830000 := by
  have b : 6000001 ≤ t := by omega
  have p : 0 < t := by omega
  refine ⟨tower_big b _ (by decide),?_,?_⟩
  · have e : t^58260000 ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    unfold rankStep tower
    exact_mod_cast e.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right p (by decide : 2 ≤ (100000:ℕ))))
  unfold rankStep tower
  rw [← pow_mul,← pow_mul,← mul_assoc,mul_right_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ (by omega : 32 ≤ t)).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right p (by decide))))

theorem rank_range (a : 120000000 ≤ t) (ep : 0 ≤ η) (fit : i ≤ t^22435000) :
    η*(tower t 22830000)^k ≤ rankTime t k η i ∧
      rankTime t k η i ≤ η*(tower t 22830000)^(k+1) := by
  have p := tower_one t 100000
  have m := mul_nonneg ep (pow_nonneg (tower_pos t 22830000).le k)
  refine ⟨le_mul_of_one_le_right m (one_le_pow₀ (one_le_pow₀ p)),?_⟩
  rw [pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (one_le_pow₀ p) fit).trans
    (rank_width a).2.2) m


end Front
end BGT.Gap.Power.Rotations
