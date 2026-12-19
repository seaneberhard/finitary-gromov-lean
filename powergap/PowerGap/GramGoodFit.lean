/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramRepeatFit

/-! Exponential accuracy for a single low-order fit, with the same precision as before. -/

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
theorem repeat_headroom {d : ℕ} (big : 600001 ≤ t) (dim : d ≤ t^300000)
    (i h : ℕ) :
    (d:ℝ) * ((tower t 5)^(2*t^20000) * (scalarTrack t i h*tower t 114149)) ≤
      scalarTrack t i h*tower t 114150 := by
  have p := (stage_δ big i).le.trans (track_base big i h)
  rw [mul_left_comm ((tower t 5)^(2*t^20000)),mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ p
  let A := tower t 114149
  have g : 0 ≤ A := (tower_pos _ _).le
  have k : (tower t 5)^(2*t^20000) ≤ A := by
    refine le_trans ?_ (tower_mono big (by decide : 20006 ≤ 114149))
    unfold tower
    rw [← pow_mul,mul_left_comm,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      (pow_succ' t (5+20000)).symm.le)
  refine (mul_le_mul (strong_dim big dim 114149 (by decide))
    (mul_le_mul_of_nonneg_right k g)
    (mul_nonneg (pow_nonneg (tower_pos _ _).le _) g) g).trans ?_
  rw [← sq,← pow_succ']
  exact tower_raise big (by decide) (by omega)

theorem good_fit (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^15000)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t 7520) (t^199100))
    (captures : Captures (relatives s U) _root_.id (t^199100)
      (scalarTrack t i h*tower t 114150) (tower t 114030)⁻¹ Q)
    (norm : ‖T‖ ≤ 1)
    (fix : InPlace b c s U T (scalarTrack t i h*tower t 114149)) :
    ∃ H ∈ L, ‖firstOp Qᗮ.starProjection (T-H)‖^2 ≤ (tower t 19000)⁻¹ := by
  have p := mul_nonneg ((stage_δ big i).le.trans (track_base big i h)) (tower_pos t 114149).le
  have u := repeat_headroom big (show 1 ≤ t^300000 from Nat.one_le_pow 300000 t (by omega)) i h
  rw [Nat.cast_one,one_mul] at u
  obtain ⟨H,r,w⟩ := repeat_fit b c a ord stable kill spread captures norm fix p _ u
  refine ⟨H,r,?_⟩
  have j : (2/3:ℝ)^(2*t^20000) ≤ (tower t 20000)⁻¹ := by
    unfold tower
    rw [pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have d := one_div_le_one_div_of_le (tower_pos t 20000)
    (tower_mono big (by decide : 20000 ≤ 114030))
  rw [one_div,one_div] at d
  have m : 4*tower t 19000 ≤ tower t 20000 := by
    have o : 4 ≤ tower t 19000 := (by norm_num : (4:ℝ) ≤ 80000).trans
      (tower_big big _ (by decide))
    exact (mul_le_mul_of_nonneg_right o (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have x : 4*(tower t 20000)⁻¹ ≤ (tower t 19000)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact m
  have y : ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ (tower t 19000)⁻¹ := by
    linarith only [j,w,d,x]
  exact (pow_le_pow_left₀ (norm_nonneg _) y 2).trans (sq_le
    (inv_nonneg.mpr (tower_pos _ _).le) (inv_le_one_of_one_le₀ (tower_one _ _)))

end Sketch
end BGT.Gap.Power.Rotations
