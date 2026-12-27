/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridOK

/-! Geometric scheduling leaves enough extra stages for errors far below the product scale. -/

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

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

def splitRounds (t d : ℕ) := t^(d-50900000)
def slots (t d : ℕ) := splitRounds t d*t
def runner (t : ℕ) := tower t 17000000

theorem fits_count (t : ℕ) (g : Window d h w z) :
    t^d = splitRounds t d*t^50900000 := by
  have u := g.size
  rw [splitRounds,← pow_add,Nat.sub_add_cancel (by omega)]

theorem Base.slots_fit (b : Base t x) (g : Window d h w z) :
    t^d ≤ slots t d*t^50900000 := by
  rw [fits_count t g]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ b.pos)

theorem Base.runner_huge (b : Base t x) (g : Window d h w z) :
    80000*((t^d:ℕ):ℝ) ≤ runner t := by
  have h := b.big
  have max := g.top
  have le : 80000*t^d ≤ (2:ℕ)^(t^17000000) := by
    have fit : 80000*t^d ≤ t^(d+1) := by
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact fit.trans ((b.height (by omega : d+1 ≤ t)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right b.pos (by decide))))
  unfold runner tower
  exact_mod_cast le

theorem Base.run_lower (b : Base t x) (g : Window d h w z) :
    (duration t w:ℝ) ≤ runner t ^ splitRounds t d := by
  rw [duration,Nat.cast_pow,Nat.cast_ofNat,runner,tower,splitRounds,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right b.pos g.reaches)

def schedule (b : Base t x) (g : Window d h w z) :
    Schedule (t^d) 1 (t^50900000) 0 :=
  geometric (j:=slots t d) (z:=runner t) (D:=3)
    (by have := b.pos; positivity) (by decide) (by have := b.pos; positivity)
    (by simp) (b.slots_fit g) (b.runner_huge g) (by norm_num)

end Front
end BGT.Gap.Power.Rotations
