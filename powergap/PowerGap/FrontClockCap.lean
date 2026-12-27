/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOrientTime

/-! The exceptional space fixed by the common words controls every covariance at the preceding level. -/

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


theorem FieldData.clock_slot (z : FieldData t p s B J K η)
    (stop : k+1 ≤ t) (hard : Rigid D (fun U => op U) (t^53935000) (η*tower t 22840000))
    (cap : Captures D id (t^53935000) (clockAt t η (k+1))
      ((tower t 22830000)⁻¹+(tower t 22830000)⁻¹) C)
    (cov : Covariance W) (fix : Fixed D id W (clockAt t η k))
    (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ 3/(finrank ℝ E:ℝ)*‖x‖^2 := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 53935000)).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  have t₀ := z.big
  have w := z.positive k
  have l := tower_pos t 22830000
  obtain ⟨a,dim,_⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  have e : testScale t ^12 ≤ tower t 22830000 := tower_raise (by omega) (by decide) (by omega)
  obtain ⟨budget,pay⟩ := peak_budget a pos dim e w.le
  have q : Fixed D id W (testScale t ^4*clockAt t η k) :=
    fun _ hv => (fix _ hv).trans (le_mul_of_one_le_left w.le
      (one_le_pow₀ (show 1 ≤ testScale t by linarith)))
  rw [mul_comm (tower t 22830000),← pow_one (tower t 22830000),← clock_add] at budget
  have h := peak_control (C:=C) (θ:=5/(2*(finrank ℝ E:ℝ))) (g:=((testScale t)^4)⁻¹)
    (δ:=3*((tower t 22830000)⁻¹+(tower t 22830000)⁻¹))
    cov q (by positivity) (by positivity) (peak_half big) budget
  refine (h ?_ x hx).trans (mul_le_mul_of_nonneg_right pay (sq_nonneg _))
  intro T cost moves v hv
  have sz := small_fixed hard (z.later stop).2.1
    (by omega : 2*finrank ℝ T ≤ finrank ℝ E) moves
  exact (cap.unit sz moves hv).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num)) (norm_nonneg _))


end Front
end BGT.Gap.Power.Rotations
