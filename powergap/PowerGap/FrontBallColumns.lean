/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBallConj

/-! The good columns of a word in the fixed operator ball are exponentially close to their field lines. -/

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


def conjugateCost (t n : ℕ) (η : ℝ) : ℕ :=
  t^16*(n+2*reachField η (tower t 22830000))+2*reachField η (tower t 22830000)

theorem FieldDesign.near_off (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (cert : BallWord (relatives s B) L₁ n (invPower t 3000000001) b X)
    (bp : 0 ≤ b) (c : b ≤ tower t 22722000*(tower t 22724000)⁻¹)
    (e : ‖offset X‖ ≤ 1/4) (len : conjugateCost t n η ≤ L₁) :
    GoodColumns J K Q (op X) (tower t 22720000)⁻¹ := by
  obtain ⟨u,w⟩ := root_window z.big
  obtain ⟨v,g⟩ := pair_margin z.big z.dim w
  have o : 1 ∈ relatives s B := rel_one z.ne
  intro x f d
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (inv_pos.mpr (tower_pos _ _)).le (by decide : 4 ≠ 0)).mp
  refine (pair_fourth (m.pulse_data z w) f d ?_ v).trans g
  intro r hr l hl
  exact cert.near_conjugates z.big z.dim o (relatives_inv s B) bp e len c
    (m.atom o hr) (m.atom o hl)

theorem FieldDesign.near_both (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (cert : BallWord (relatives s B) L₁ n (invPower t 3000000001) b X)
    (bp : 0 ≤ b) (c : b ≤ tower t 22722000*(tower t 22724000)⁻¹)
    (e : ‖offset X‖ ≤ 1/4) (len : conjugateCost t n η ≤ L₁) :
    GoodColumns J K Q (op X) (tower t 22720000)⁻¹ ∧
      GoodColumns J K Q (adjoint (op X)) (tower t 22720000)⁻¹ := by
  rw [reverse_adj]
  exact ⟨m.near_off z cert bp c e len,m.near_off z (cert.inv (relatives_inv s B)) bp c
    ((shift_inverse _).le.trans e) len⟩

end Front
end BGT.Gap.Power.Rotations
