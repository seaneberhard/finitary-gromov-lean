/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RadialField

/-! Make the cut on the rescaled field. The common exceptional space controls the unscaled field for the same inputs. -/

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

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

theorem WeakFamily.boost_cut [Nontrivial F] (a : WeakFamily big k u B)
    (law : WeakLaw big k (relatives u B) ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) :
    ∃ T, MedianCut big k (relatives u B) (boosted t (transverse ν (temp t) x M)) T := by
  have space := weak_space big a.rank
  have rp : 0 < t^280668 := pow_pos (by omega) _
  have symm := moment_symmetric (boost_cont big (transverse_cont ν (temp_pos big) p M))
    (boost_le big _)
  have near := median_gap big k a.dim
  obtain ⟨θ,T,_,rank,c,res⟩ := a.rotation_rigid.median rp (by omega) symm
    (law.fixed_boost p fix) (inv_pos.mpr (tower_pos _ _))
    (near.trans (slack_bound big k (by decide)))
  exact ⟨T,rank.le,fun V h => (c V h).trans near,θ,res.trans (median_width big a.dim)⟩

omit [DecidableEq (Rot F)] in
theorem MedianCut.removed_other {v : F → F} (a : MedianCut big k P v T)
    (h : Captures P id (2*t^280668) (slack big k 110) (tower t 10)⁻¹ Q)
    (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (ok : meanSq (projected Q f) ≤ invPower t 12922) :
    meanSq (projected T f) ≤ invPower t 12920 := by
  have v := (meanSq_int (projected_cont Q c) (projected_le Q b)).const_mul 2
  have z := integrable_const (μ := stdGaussian F) (2*((tower t 10)⁻¹)^2)
  have stable : Fixed P id T.starProjection (slack big k 110) :=
    fun V p => (a.stable V p).trans (slack_mono _ _ (by decide))
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (v.add z)
    (.of_forall fun g => capture_sq h a.rank stable (inv_pos.mpr (tower_pos _ _)).le
      (b g))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add v z,integral_const_mul,integral_const,probReal_univ,one_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left ok (by norm_num)) le_rfl).trans (few_removed big)

theorem WeakFamily.boost_inputs [Nontrivial F] (a : WeakFamily big k u B)
    (law : WeakLaw big k (relatives u B) ν) (fix : correction e ν (temp t) M = M) :
    ∃ s : Finset I, (s.card:ℝ) ≤ (Fintype.card I:ℝ)*(1/16) ∧
      ∀ i ∉ s, ∃ T, MedianCut big k (relatives u B) (boosted t (transverse ν (temp t) (e i) M)) T ∧
        meanSq (projected T (transverse ν (temp t) (e i) M)) ≤ invPower t 12920 := by
  obtain ⟨Q,r,h⟩ := a.common
  let m (i : I) := meanSq (projected Q (transverse ν (temp t) (e i) M))
  have p (i : I) : 0 ≤ m i := integral_nonneg (fun _ => sq_nonneg _)
  have u := (residual_subspace e (temp_pos big) (temp_dim a.dim) fix Q).trans
    (few_budget big r a.rank)
  obtain ⟨s,z,d⟩ := few_large (invPower_pos big _) p u
  refine ⟨s,z,fun i hi => ?_⟩
  have q := (e.orthonormal.norm_eq_one i).le
  obtain ⟨T,b⟩ := a.boost_cut law q fix
  exact ⟨T,b,b.removed_other h (transverse_cont ν (temp_pos big) q M)
    (transverse_le ν _ q M) (d i hi)⟩

omit [DecidableEq (Rot F)] in
theorem boost_projected (big : 6000001 ≤ t) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (T : Submodule ℝ F) :
    meanSq (projected T (boosted t f)) ≤ power t 12880*meanSq (projected T f) := by
  have d := (meanSq_int (projected_cont T c) (projected_le T b)).const_mul (power t 12880)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) d
    (.of_forall fun g => ?_)).trans_eq (integral_const_mul _ _)
  rw [projected,boosted,radial,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (radial_pos (invPower_pos big _) _)),mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (pow_le_pow_left₀ (inv_pos.mpr (radial_pos (invPower_pos big _) _)).le
    (boost_scale big _) 2).trans_eq (by rw [sq,power_mul])

omit [DecidableEq (Rot F)] in
theorem capped_total [Nontrivial F] (big : 6000001 ≤ t) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (∫ g, cappedLoss t g (f g) ∂stdGaussian F) =
      power t 12880*(1-meanSq f)+meanSq (boosted t (fun g => offAxis g (f g))) := by
  have m := meanSq_int c b
  have n := meanSq_int (boost_cont big (offAxis_cont c)) (boost_le big _)
  have j : Integrable (fun g => 1-‖f g‖^2) (stdGaussian F) := (integrable_const (1:ℝ)).sub m
  unfold cappedLoss
  change (∫ g, power t 12880*(1-‖f g‖^2)+‖boosted t (fun g => offAxis g (f g)) g‖^2 ∂stdGaussian F) = _
  rw [integral_add (j.const_mul _) n,integral_const_mul,
    integral_sub (integrable_const (1:ℝ)) m,integral_const,probReal_univ,one_smul]
  rfl

theorem MedianCut.smooth_boost [Nontrivial F] (law : WeakLaw big k P ν)
    (p : ‖x‖ ≤ 1) (fix : correction e ν (temp t) M = M)
    (a : MedianCut big k P (boosted t (transverse ν (temp t) x M)) T) :
    SmoothField big k P (projected Tᗮ (boosted t (transverse ν (temp t) x M))) := by
  have b := boost_le big (transverse ν (temp t) x M)
  refine ⟨projected_cont _ (boost_cont big (transverse_cont ν (temp_pos big) p M)),
    projected_le _ b,fun g h => ?_,fun V hv g => ?_⟩
  · rw [projected,projected,← map_sub]
    exact (Tᗮ.norm_starProjection_apply_le _).trans (boost_transverse_move big ν p M g h)
  · refine (projected_rot (b g) (a.stable _ hv) (law.boost_rot p fix g hv)).trans ?_
    have l : 2 ≤ tower t 103 := le_trans (by norm_num) (tower_big big _ (by decide))
    linarith only [slack_grows big k (by decide : 103 < 104) l,
      slack_mono big k (by decide : 102 ≤ 103),slack_pos big k 102]

theorem capped_negligible (big : 6000001 ≤ t) {j : ℕ} (u : 12880+3 ≤ j) :
    power t 12880*invPower t j ≤ invPower t 3 := by
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul,power_mul]
  exact power_mono big u

end Sketch
end BGT.Gap.Power.Rotations
