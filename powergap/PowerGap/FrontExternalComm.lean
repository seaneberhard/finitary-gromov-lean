/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExternalRange

/-! Near a scalar the external commutator is very small in operator norm. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}


theorem FieldDesign.external_comm [Nontrivial E]
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 22830000)) l)
    (y : Z ∈ (relatives s B)^(k*reachField η (tower t 22830000)))
    (hl : l ≤ heightN t 22690000) (hk : k ≤ heightN t 22690000)
    (c : M*op Z=op Z*M) (h : ‖frame (op X-M)‖ ≤ 1/10^12) :
    commError (op X) Z ≤ (tower t 22700000)⁻¹ := by
  have a : 1 ∈ relatives s B := rel_one z.ne
  have r := range_turn a (relatives_inv s B) x y z.big hl hk
  obtain ⟨i,u,v⟩ := range_normal a r z.big le_rfl
  have e : ‖vec (offset (turnComm X Z))‖^2 ≤ dR E/10^20 := by
    rw [vec_scale,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ dR_pos.le
    have f : ‖frame (offset (turnComm X Z))‖ ≤ 2*(1/10^12) :=
      (external_gap X c).trans (by gcongr)
    exact (pow_le_pow_left₀ (norm_nonneg _) f 2).trans (by norm_num)
  have p : i ≤ heightN t 22706000 := u.trans (height_le z.big (by decide))
  have d := m.normal_spread z v p e
  unfold EnergyBound at d
  rw [vec_scale,← mul_assoc,mul_comm (4:ℝ) (dR E),mul_assoc,← mul_add] at d
  have g := (m.normal_both z (v.mono (pow_subset_pow_right a
    (window_mono z.big (by decide : 22710000 ≤ 22712000) η))) p e).1
  have rk := (pulse_ranks z.big z.high.le m.rank).1
  rw [← turn_norm]
  exact external_absorb z.big (norm_nonneg _)
    (le_of_mul_le_mul_left d dR_pos) (relative_small z.units m.field (by omega)
      (external_rank z.big z.high m.rank) (inv_pos.mpr (tower_pos _ _)).le g
      (h.trans (by norm_num)) c (word_central z.left y) (word_central z.right y))

end Front
end BGT.Gap.Power.Rotations
