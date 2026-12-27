/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRemove

/-! Iterate the extraction with an abstract price and tolerance, following PowerGap.ManyRemovals. -/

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


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


open CutGram
variable [DecidableEq Ω]


variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}


omit [Nonempty D₀] in
theorem Removal.repeat {μ : ℝ} {T : E ⊗[ℝ] F}
    (step : Removal b₀ c₀ u B L₀ Q t μ δ)
    (big : 6000001 ≤ t) (dp : 0 ≤ δ)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b₀ c₀ u B T ε) (p : 0 ≤ ε)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ μ) :
    ∃ H ∈ L₀, ‖H‖ ≤ 3 ∧ InPlace b₀ c₀ u B H ((tower t 5)^q*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 3*δ + (2/3)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0,L₀.zero_mem,by simp,fun V _ => by simpa using p,?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract _ _).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) dp))
  | succ q ih =>
    let B₁ := tower t 5
    have bigB : 3 ≤ B₁ := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    have bp : 1 ≤ B₁ := tower_one _ _
    have pos : 0 < B₁ := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B₁*ε ≤ B₁^q*(B₁*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨H,W,h,n,f,k,w,y⟩ := step
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b₀ c₀ u B ((3/2:ℝ) • W) (B₁*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b₀ c₀ V W‖ ≤ B₁*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨X,m,sx,fx,z⟩ := ih wn wf ep cost
    refine ⟨H+(2/3:ℝ) • X,L₀.add_mem h (L₀.smul_mem _ m),?_,?_,?_⟩
    · apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      linarith only [n,sx]
    · intro V hV
      rw [map_add,map_smul,add_sub_add_comm,← smul_sub,pow_succ,mul_assoc]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      change _ ≤ B₁^q*(B₁*ε)
      linarith only [f V hV,fx V hV,le,mul_le_mul_of_nonneg_right bigB p]
    · have eq : T - (H+(2/3:ℝ) • X) =
          (T-H-W) + (2/3:ℝ) • ((3/2:ℝ) • W - X) := by
        rw [smul_sub,smul_smul,show (2/3:ℝ)*(3/2) = 1 by norm_num,one_smul]
        abel
      rw [eq,first_sum,first_scalar]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),pow_succ]
      linarith only [z,y,dp,pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) q]


end Front
end BGT.Gap.Power.Rotations
