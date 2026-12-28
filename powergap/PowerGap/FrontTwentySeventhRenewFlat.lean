/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhAddedFee

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! An output energy bound surviving the joint orthogonal projection. -/

section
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

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

omit [Nonempty D₀] [DecidableEq (Rot E)] [DecidableEq D₀] in
theorem joint_flat (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (a : Angled (inserts b₀ c₀ J K) (firstSpace P F))
    (en : ‖T₀‖ ≤ 1)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100) (C : Submodule ℝ E) :
    (finrank ℝ E:ℝ) *
      ∑ u, ‖(extra P C).starProjection (readRows c₀ (jointPart (inserts b₀ c₀ J K) P T₀) u)‖^2 ≤
    400*((finrank ℝ (extra P C):ℝ)+Fintype.card Ω) := by
  let L := inserts b₀ c₀ J K
  let G := L ⊔ firstSpace P F
  let H := extra P C
  obtain ⟨v,hv,w,hw,e,h,_⟩ := a.divide (proj_mem G T₀)
  have ew : firstOp H.starProjection w = 0 := by
    apply mat_injective
    ext u
    rw [first_apply,map_zero,zero_apply]
    exact (starProjection_apply_eq_zero_iff _).mpr
      ((orthogonal_le (show H ≤ Pᗮ from inf_le_left)) (by simpa using (hw u : mat w u ∈ P)))
  have ey : firstOp H.starProjection (jointPart L P T₀) =
      firstOp H.starProjection T₀ - firstOp H.starProjection v := by
    rw [jointPart,starProjection_orthogonal_val,← e,← first_space_apply,map_sub,map_add,
      first_space_apply,first_space_apply,first_space_apply,ew,add_zero]
  have ea : (finrank ℝ E:ℝ)*‖firstOp H.starProjection T₀‖^2 ≤ 100*(finrank ℝ H:ℝ) := by
    rw [marginal_norm] at flat
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (first_rank H T₀) 2)
      (Nat.cast_nonneg _)).trans ?_
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left flat (Nat.cast_nonneg (finrank ℝ H))]
  have vb : ‖v‖ ≤ 3 := by
    have f := (G.norm_starProjection_apply_le T₀).trans en
    exact h.trans (by linarith only [f])
  have ev : (finrank ℝ E:ℝ)*‖firstOp H.starProjection v‖^2 ≤
      72*((finrank ℝ H:ℝ)+Fintype.card Ω) := by
    refine (insertion_rank b₀ c₀ jk pos small H v hv).trans ?_
    have s : (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ 4*(Fintype.card Ω:ℝ) := by
      rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (small_colours J K) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) vb 2) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity)).trans ?_
    linarith only [s]
  change (finrank ℝ E:ℝ)*_ ≤ 400*((finrank ℝ H:ℝ)+Fintype.card Ω)
  have er : ∑ u, ‖H.starProjection (readRows c₀ (jointPart L P T₀) u)‖^2 =
      ‖firstOp H.starProjection T₀ - firstOp H.starProjection v‖^2 := by
    rw [← ey,pair_norm c₀]
    exact sum_congr rfl fun i _ => by rw [first_apply]; rfl
  refine (congrArg ((finrank ℝ E:ℝ) * ·) er).le.trans ?_
  have nr := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
    (firstOp H.starProjection T₀) (firstOp H.starProjection v)) 2
  have b := sq_nonneg (‖firstOp H.starProjection T₀‖-‖firstOp H.starProjection v‖)
  have p := Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)
  linarith only [ea, ev, mul_le_mul_of_nonneg_left nr p, mul_nonneg p b,
    Nat.cast_nonneg (α:=ℝ) (finrank ℝ H), Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω)]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
