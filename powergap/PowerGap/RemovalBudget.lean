/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ReturnSmall

/-! One contraction step for a stable space with the required spreading and harmonicity properties. -/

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

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem removal_factor {n : ℕ} (big : 6000001 ≤ t) (dim : n ≤ t^3000001) :
    4*(1+8*(n:ℝ)^4) ≤ tower t 5 := by
  let B := tower t 4
  have p : 1 ≤ B := tower_one _ _
  have q : 36 ≤ B := (by norm_num : (36:ℝ) ≤ 80000).trans (tower_big big 4 (by decide))
  have k : (n:ℝ)^4 ≤ B^4 :=
    pow_le_pow_left₀ (by positivity) (strong_dim big dim 4 (by decide)) _
  refine le_trans ?_ (tower_raise big (by decide : 4 < 5) (by omega : 5 ≤ t))
  change _ ≤ B^5
  rw [pow_succ' B 4]
  linarith only [k,one_le_pow₀ p (n := 4),mul_le_mul_of_nonneg_right q (show 0 ≤ B^4 by positivity)]

theorem removal_limit (big : 6000001 ≤ t) (st : h ≤ 2) (i : ℕ) :
    blockTrack t i h*tower t 1164960 ≤ (outer big).τ i-4*blockTrack t i h := by
  let B := tower t 1165035
  have a := (block_δ big i).le.trans (block_base big i h)
  have p : 1 ≤ B := tower_one _ _
  have e : 20*B^6*blockTrack t i h ≤ (outer big).τ i :=
    (stepError_hold (le_trans (by norm_num) (tower_big big 1165035 (by decide)))
      (block_δ big i).le (block_limit big i) st).2
  rw [le_sub_iff_add_le,mul_comm,← add_mul]
  refine (mul_le_mul_of_nonneg_right ?_ a).trans e
  have k : tower t 1164960 ≤ B := tower_mono big (by decide)
  linarith only [k,one_le_pow₀ p (n := 6),le_self_pow₀ p (by decide : 6 ≠ 0)]

end Sketch
end BGT.Gap.Power.Rotations
