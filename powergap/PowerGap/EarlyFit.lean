/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EarlyRepeat

/-! The first-slot projection of a nearly fixed tensor, allowing the actual dimension in the loss. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 1200000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 600001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}


omit [DecidableEq (Rot E)] in
theorem early_headroom {d : ℕ} (big : 600001 ≤ t) (dim : d ≤ t^300000)
    (i h : ℕ) :
    (d:ℝ) * ((tower t 5)^(2*t^4) * (scalarTrack t i h*tower t 109189)) ≤
      scalarTrack t i h*tower t 109190 := by
  have p := (stage_δ big i).le.trans (track_base big i h)
  rw [mul_left_comm ((tower t 5)^(2*t^4)),mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ p
  let A := tower t 109189
  have g : 0 ≤ A := (tower_pos _ _).le
  have k : (tower t 5)^(2*t^4) ≤ A := by
    refine le_trans ?_ (tower_mono big (by decide : 10 ≤ 109189))
    unfold tower
    rw [← pow_mul,mul_left_comm,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      (pow_succ' t (5+4)).symm.le)
  refine (mul_le_mul (strong_dim big dim 109189 (by decide))
    (mul_le_mul_of_nonneg_right k g)
    (mul_nonneg (pow_nonneg (tower_pos _ _).le _) g) g).trans ?_
  rw [← sq,← pow_succ']
  exact tower_raise big (by decide) (by omega)

omit [DecidableEq (Rot E)] in
theorem early_small {d : ℕ} (big : 600001 ≤ t) (n : d ≤ 300000) :
    power t d * (tower t 109070)⁻¹ ≤ 1/20 ∧ power t d * (2/3:ℝ)^(2*t^4) ≤ 1/20 := by
  have i : power t d ≤ tower t 3 :=
    strong_dim big (Nat.pow_le_pow_right (by omega) n) _ (by decide)
  have j : (2/3:ℝ)^(2*t^4) ≤ (tower t 4)⁻¹ := by
    unfold tower
    rw [pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have bound (k : ℕ) (v : 3 < k) : power t d * (tower t k)⁻¹ ≤ 1/20 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos t k) (by norm_num),one_mul,mul_comm]
    have r : (20:ℝ) ≤ tower t 3 :=
      (by norm_num : (20:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    exact (mul_le_mul r i (power_pos big _).le (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big v (by omega)))
  exact ⟨bound _ (by decide),(mul_le_mul_of_nonneg_left j (power_pos big _).le).trans
    (bound _ (by decide))⟩

theorem early_fit (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^15000)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t 7520) (t^190650))
    {d : ℕ} (n : d ≤ 300000) (wide : StableSpread L (power t d) (t^190650))
    (captures : Captures (relatives s U) _root_.id (t^190650)
      (scalarTrack t i h*tower t 109190) (tower t 109070)⁻¹ Q)
    (norm : 1 ≤ (finrank ℝ E:ℝ)*‖T‖)
    (fix : InPlace b c s U T (scalarTrack t i h*tower t 109189)) :
    power t d * ‖firstOp Qᗮ.starProjection T‖ ≤
      power t d * ‖L.starProjection T‖ + (21/20)*‖T‖ := by
  have z : 0 < ‖T‖ := pos_of_mul_pos_right (zero_lt_one.trans_le norm) (Nat.cast_nonneg _)
  let C := scalarTrack t i h*tower t 109189
  have cp : 0 ≤ C := mul_nonneg ((stage_δ big i).le.trans (track_base big i h)) (tower_pos _ _).le
  have f : InPlace b c s U (‖T‖⁻¹ • T) (‖T‖⁻¹ * C) := by
    intro V hV
    rw [map_smul,← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg z.le]
    exact mul_le_mul_of_nonneg_left (fix V hV) (by positivity)
  have w : ‖‖T‖⁻¹ • T‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg z.le,inv_mul_cancel₀ z.ne']
  obtain ⟨i₀,i₁⟩ := early_small big n
  have j : ‖T‖⁻¹ ≤ (finrank ℝ E:ℝ) := (inv_le_iff_one_le_mul₀ z).mpr norm
  have g := mul_le_mul_of_nonneg_right j (mul_nonneg
    (pow_nonneg (tower_pos t 5).le (2*t^4)) cp)
  rw [mul_left_comm] at g
  have l₀ := early_repeat b c a ord stable kill spread wide (power_one big _) captures
    w f (by positivity) i₀ _ (g.trans (early_headroom big a.dim i h))
  rw [early_linear,map_smul,norm_smul,norm_smul,norm_inv,Real.norm_of_nonneg z.le] at l₀
  have u := mul_le_mul_of_nonneg_left l₀ z.le
  have v := mul_le_mul_of_nonneg_left i₁ z.le
  rw [mul_add,mul_add,mul_left_comm ‖T‖ (power t d),mul_left_comm ‖T‖ (power t d),
    mul_inv_cancel_left₀ z.ne',mul_inv_cancel_left₀ z.ne'] at u
  linarith only [u,v]

end Sketch
end BGT.Gap.Power.Rotations
