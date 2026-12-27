/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCost

/-! The strengthened selection statement at the same scales. -/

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

variable {Q i : ℕ}

theorem Span.comparison (s : Span x n K p P) :
    ((P:ℝ)^12)⁻¹ ≤ invPower n 5 := by
  obtain ⟨u,v,_,h,_⟩ := s.casts
  have p : 0 < (n:ℝ) := by linarith
  rw [inv_five]
  exact (inv_shrink (by linarith : 1 ≤ (P:ℝ)) (by decide : 5 ≤ (12:ℕ))).trans
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ p.le v _))

theorem paid_margin (b : Base t x) (g : Window d h w z) (idx : i*t^50900000 < t^d) :
    2*(schedule b g).δ i ≤ (schedule b g).τ i ∧
      (schedule b g).τ i ≤ ((duration t w:ℝ)^24)⁻¹ := by
  obtain ⟨h,a,c⟩ := margins b g idx
  have z : 0 ≤ (schedule b g).δ i := le_trans (inv_nonneg.mpr (tower_pos _ _).le) h
  have v : 2 ≤ tower t 16999999 := le_trans (by norm_num : (2:ℝ) ≤ 80000)
    (tower_big (by have := b.big; omega) _ (by decide))
  exact ⟨(mul_le_mul_of_nonneg_right v z).trans a,c⟩

variable [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
    {G : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

theorem Case.choose_block (prior : Prior Q w z) (g : Window d h w z) (b : Base t x)
    (floor : Q ≤ t) (v : Case G W (2^(t^(h-1))) (t^d) l c)
    (large : t^51000000 < finrank ℝ E) (cost : t^(d+h) ≤ l) :
    Hit (schedule b g) (t^51000000) (t^(h-100)) (duration t w) G.attach (fun i => (i:Rot E)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) large)
  have s := b.span g
  have len := use_length b g
  have base : duration t w ≤ 2^(t^(h-1)) :=
    (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans len)
  have cap (i : ℕ) (hi : i*t^50900000 < t^d) :=
    paid_margin b g hi
  exact (build_grid prior g b floor).find_hit v s.time_fit.1 len
    ((Nat.pow_le_pow_right b.pos (by decide : 50900000 ≤ (51000000:ℕ))).trans large.le)
    (fits_count t g).le _ (by exact_mod_cast s.casts.2.2.2.1) cap s.other.1
    (freeze_fit s.casts.2.2.2.1 (by exact_mod_cast base)) s.other.2
    s.casts.2.2.2.2 s.comparison (b.total_part g) ((b.loss g).trans cost)

end Front
end BGT.Gap.Power.Rotations
