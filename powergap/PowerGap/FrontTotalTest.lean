/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLineTrace

/-! Closing the operator norm estimate without storing the exceptional square. -/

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


theorem total_test (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (q : 0 ≤ b) (c : GoodColumns J K Q A₀ a)
    (d : GoodColumns J K Q (adjoint A₀) a)
    (co : SmallCorner Q A₀ b) (tr : TwistZero J K A₀) :
    ‖A₀‖ ≤ dR E*(dR E*(8*a+b)+a) := by
  have dp : 1 ≤ dR E := by unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have u : b ≤ dR E*(8*a+b) :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 8*a)).trans (le_mul_of_one_le_left (by positivity) dp)
  refine square_op_norm s p c d ?_
  rw [f,Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (q.trans u)).mpr
    intro i
    let e := stdOrthonormalBasis ℝ Q
    change ‖Q.starProjection (A₀ (e i))‖ ≤ _
    refine le_trans (unit_detect q (Q.starProjection_apply_mem _) ?_) u
    intro y m n
    rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr m]
    exact co _ (e i).prop _ m (e.orthonormal.norm_eq_one i).le n.le
  apply (pi_norm_le_iff_of_nonneg (q.trans u)).mpr
  intro i
  let e := stdOrthonormalBasis ℝ Qᗮ
  let P := fieldLine J K (e i)
  change ‖P.starProjection (A₀ (e i))‖ ≤ _
  refine unit_detect (q.trans u) (P.starProjection_apply_mem _) ?_
  intro y m n
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr m]
  have k : ‖(e i : E)‖ = 1 := e.orthonormal.norm_eq_one i
  obtain ⟨M,l,rfl,r⟩ := line_scalar s m k n
  exact line_trace s f dim p q c co tr l r (e i).prop k

end Front
end BGT.Gap.Power.Rotations
