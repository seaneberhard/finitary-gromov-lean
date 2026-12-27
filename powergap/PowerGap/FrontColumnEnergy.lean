/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLineControl

/-! Remove the exceptional columns using the bound by normalized energy. -/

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


open Sketch.CutGram

theorem hs_columns (h : ∀ x ∈ Qᗮ, ‖x‖ = 1 → ‖M x‖ ≤ a) :
    ‖vec M‖^2 ≤ dR E*a^2+dR Q*‖M‖^2 := by
  obtain ⟨e,g,w⟩ := align Q
  have b : (g.card:ℝ) ≤ dR E := by
    unfold dR
    exact_mod_cast (show g.card ≤ finrank ℝ E by
      simpa only [Fintype.card_fin] using card_le_univ g)
  have k : (gᶜ.card:ℝ) ≤ dR Q := Nat.cast_le.mpr w.count
  rw [vec_norm e,← sum_add_sum_compl g]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right b (sq_nonneg _))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _)
      (h _ (w.left i hi) (e.orthonormal.norm_eq_one i)) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((M.le_opNorm _).trans_eq (by rw [e.orthonormal.norm_eq_one,mul_one])) _

theorem recover_columns (small : 12*(finrank ℝ Q + 20) < finrank ℝ E)
    (p : 0 ≤ a) (h : ∀ x ∈ Qᗮ, ‖x‖ = 1 → ‖M x‖ ≤ a)
    (g : dR E*‖M‖^2 ≤ 4*‖vec M‖^2 + dR E*ε) (b₀ : 0 ≤ b) (err : 2*ε ≤ b^2) :
    ‖M‖ ≤ 3*a+b := by
  have j : 8*dR Q ≤ dR E := by
    unfold dR; exact_mod_cast (by omega : 8*finrank ℝ Q ≤ finrank ℝ E)
  have d : 0 < dR E := by unfold dR; exact_mod_cast (by omega : 0 < finrank ℝ E)
  have r : ‖M‖^2 ≤ 8*a^2+2*ε := by
    apply le_of_mul_le_mul_left _ d
    linarith only [g,hs_columns h,mul_le_mul_of_nonneg_right j (sq_nonneg ‖M‖)]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [r,err,mul_nonneg p b₀,sq_nonneg a]

end Front
end BGT.Gap.Power.Rotations
