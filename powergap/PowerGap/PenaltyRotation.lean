/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotatedMean
public import PowerGap.CovarianceBound

/-! Removing the rotated penalty costs only a polynomial factor in the error. This gives uniform approximate equivariance of the transverse field on the whole input space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

theorem slow_penalty (big : 6000001 ≤ t) (k : ℕ) :
    68*slack big k 100 + 4*temp t*(temp t*(68*slack big k 100)) ≤ slack big k 101 := by
  have a : 340*temp t^2 ≤ tower t 100 := by
    have h : 340 ≤ tower t 90 := le_trans (by norm_num) (tower_big big _ (by decide))
    refine (mul_le_mul h (pow_le_pow_left₀ (temp_pos big).le (temp_le big 90 (by decide)) 2)
      (sq_nonneg _) (tower_pos _ _).le).trans ?_
    rw [← pow_succ']
    exact tower_raise big (by decide) (by omega)
  have c : 68+272*temp t^2 ≤ tower t 100 := by
    linarith only [a,one_le_pow₀ (temp_one big) (n := 2)]
  linarith only [slack_grows big k (by decide : 100 < 101) c]

theorem WeakLaw.field_rot (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) (g : F) (v : V ∈ P) :
    ‖V (fieldAt ν (temp t) x M g)-fieldAt ν (temp t) x M (V g)‖ ≤ slack big k 101 := by
  have lp := temp_pos big
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (fieldAt ν (temp t) x (adRot V M) (V g)) _).trans ?_
  refine le_trans (add_le_add (a.field_shift p (penalty_norm e lp fix) g v) ?_)
    (slow_penalty big k)
  rw [norm_sub_rev]
  exact (response_change_penalty ν lp.le p (reward (temp t) (V g)) M (adRot V M)).trans
    (mul_le_mul_of_nonneg_left (a.penalty_shift fix v) (by positivity))

theorem WeakLaw.transverse_rot [Nontrivial F] (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) (g : F) (v : V ∈ P) :
    ‖V (transverse ν (temp t) x M g)-transverse ν (temp t) x M (V g)‖ ≤ slack big k 101 := by
  unfold transverse offAxis
  rw [← away_rot,radial_rot]
  exact (away_lipschitz (((V.norm_map _).le.trans
    (radial_small (Real.sqrt_pos.mpr dR_pos) _))) _ _).trans (a.field_rot p fix g v)

omit [DecidableEq (Rot F)] in
theorem moment_fixed (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (v : ∀ g, ‖V (f g)-f (V g)‖ ≤ δ) : commError (mat (moment f)) V ≤ 2*δ := by
  have w (g : F) : ‖adRot V (dyad (f g))-dyad (f (V g))‖ ≤ 2*δ := by
    rw [← dyad_rot]
    exact (dyad_sub ((V.norm_map _).le.trans (b g)) (b _)).trans
      (mul_le_mul_of_nonneg_left (v g) (by norm_num))
  have l : ‖adRot V (moment f)-moment f‖ ≤ 2*δ :=
    average_motion V (adRot V) (dyad_int hf b) (dyad_int hf b) w
  have m : mat (adRot V (moment f)) = op V*mat (moment f)*op V⁻¹ := mat_act V _
  rw [commError_as_conjugate,norm_sub_rev,← m,← map_sub]
  exact (mat_op _).trans l

theorem WeakLaw.fixed_residual [Nontrivial F] (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) :
    Fixed P id (mat (moment (transverse ν (temp t) x M))) (slack big k 102) := by
  intro V v
  exact (moment_fixed (transverse_cont ν (temp_pos big) p M) (transverse_le ν _ p M)
    (fun g => a.transverse_rot p fix g v)).trans
      (slack_grows big k (by decide) (le_trans (by norm_num) (tower_big big _ (by decide))))

end Sketch
end BGT.Gap.Power.Rotations
