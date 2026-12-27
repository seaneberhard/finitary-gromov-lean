/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnQuiet

/-! Repeated rotated records leave a small common right factor. -/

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


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


def Records (D : Finset (Rot E)) (q : ℕ) (P : Submodule ℝ E) (s : Finset I)
    (B : I → Rot E) (l : ℕ) (ε : ℝ) : Prop :=
  ∀ V ∈ D^q, ∀ u ⊆ s, u.Nonempty →
    ∃ r, Shrink u r (2^l) ∧ ∀ x ∈ r, ∀ y ∈ r,
      ‖(op (B x)-op (B y))-(op (B x)-op (B y))*tilted P V‖ ≤ ε

theorem Turning.repeat (h : Turning t p q D R C δ)
    (inc : ∀ x ∈ s, B x ∈ R) (ne : s.Nonempty)
    (rk : finrank ℝ P*t^2 ≤ finrank ℝ E) (take : Records D q P s B l ε) (j : ℕ) :
    ∃ r, Shrink s r (2^(j*l)) ∧
      ∃ X : E →L[ℝ] E, ‖X‖ ≤ 1 ∧ ‖vec X‖^2*(t:ℝ)^j ≤ (finrank ℝ E:ℝ) ∧
      ∀ x ∈ r, ∀ y ∈ r, ‖(op (B x)-op (B y))-(op (B x)-op (B y))*X‖ ≤
        j*(ε+2*((p:ℝ)^6)⁻¹) := by
  induction j with
  | zero =>
    refine ⟨s,⟨Subset.rfl,ne,by simp⟩,1,opNorm_le_bound _ zero_le_one (fun x => by simp),
      by rw [vec_id_sq,pow_zero,mul_one],?_⟩
    intros
    simp
  | succ j ih =>
    obtain ⟨u,us,X,xp,xm,xe⟩ := ih
    obtain ⟨V,hV,y⟩ := h.drop P rk X
    obtain ⟨r,ru,re⟩ := take V hV u us.1 us.2.1
    have rs := us.trans ru
    refine ⟨r,by rw [Nat.succ_mul,pow_add]; exact rs,tilted P V*Cᗮ.starProjection*X,?_,?_,?_⟩
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) xp).trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          Cᗮ.starProjection_norm_le).trans (tilted_bound _ _))))
    · rw [pow_succ' (t:ℝ) j,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right y (by positivity)).trans xm
    intro x hx w hw
    rw [Nat.cast_succ,add_mul,one_mul]
    exact turn_triangle xp (xe x (ru.1 hx) w (ru.1 hw)) (end_record (re x hx w hw)
      (quiet_pair (h.quiet _ (inc _ (rs.1 hx))) (h.quiet _ (inc _ (rs.1 hw))) (by positivity)))

end Front
end BGT.Gap.Power.Rotations
