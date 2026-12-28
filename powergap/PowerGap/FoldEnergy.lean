/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldPair

/-! On average, the two subproducts remove at least half the
energy away from the fixed space of a test letter, up to a small error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Real ContinuousLinearMap InnerProductSpace Sketch
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X U V Z : Rot E} {p q k m : ℕ} {a b δ ε : ℝ} {A B D : E →L[ℝ] E} {x : E}

def loss (p q : ℕ) (ε : ℝ) := 30*p*q*ε + 8*p/(q:ℝ)

theorem loss_nonneg (p q : ℕ) (ep : 0 ≤ ε) : 0 ≤ loss p q ε := by
  unfold loss
  positivity

omit [InnerProductSpace ℝ E] in
theorem sq_change {y z : E} (u : ‖y‖ ≤ 2*‖x‖) (v : ‖z‖ ≤ 2*‖x‖)
    (h : ‖y-z‖ ≤ a*‖x‖) :
    ‖y‖^2 ≤ ‖z‖^2 + a*‖x‖*(4*‖x‖) := by
  have l : ‖y‖-‖z‖ ≤ a*‖x‖ := (norm_sub_norm_le y z).trans h
  have r : ‖y‖+‖z‖ ≤ 4*‖x‖ := by linarith only [u,v]
  have d := mul_le_mul l r (by positivity) ((norm_nonneg _).trans h)
  linarith only [d]

theorem sum_squares {y : E} (f : ‖A y‖^2 + ‖y-A y‖^2 ≤ ‖y‖^2)
    (s : ‖B‖ ≤ 1) :
    ‖A y‖^2 + ‖B y‖^2 ≤ ‖y‖^2 + 2*‖B y‖*‖B (A y)‖ := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (maps_unit s (y-A y)) 2
  rw [map_sub, norm_sub_sq_real] at h
  linarith only [f, h, sq_nonneg ‖B (A y)‖, real_inner_le_norm (B y) (B (A y))]

variable [FiniteDimensional ℝ E]

theorem sq_swap (pp : 0 < p) (qq : 0 < q) (h : ce X U ≤ ε) (x : E) :
    ‖diff p X (smooth q U x)‖^2 ≤
      ‖smooth q U (diff p X x)‖^2 + 2*p*q*ε*‖x‖*(4*‖x‖) := by
  have u := maps_unit (smooth_norm qq U)
  exact sq_change ((diff_bound pp X _).trans (mul_le_mul_of_nonneg_left (u x) (by norm_num)))
    ((u _).trans (diff_bound pp X x)) (smooth_swap pp qq h x)

theorem pair_energy (pp : 0 < p) (qq : 0 < q)
    (h : ce X U ≤ ε) (g : ce X V ≤ ε) (e : ud (X*U) V ≤ ε) (x : E) :
    ‖diff p X (smooth q U x)‖^2 + ‖diff p X (smooth q V x)‖^2 ≤
      ‖diff p X x‖^2 + 2*loss p q ε*‖x‖^2 := by
  have c : ‖smooth q V (diff p X x)‖ ≤ 2*‖x‖ :=
    (maps_unit (smooth_norm qq V) _).trans (diff_bound pp X x)
  have h₁ := sum_squares (smooth_energy qq U (diff p X x)) (smooth_norm qq V)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))
    (smooth_twice pp qq h g e x) (norm_nonneg _) (by positivity)
  have h₃ := add_le_add (sq_swap pp qq h x) (sq_swap pp qq g x)
  unfold loss
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₁,h₂,h₃]

end BGT.Gap.Power.Rotations.ShortProbes
