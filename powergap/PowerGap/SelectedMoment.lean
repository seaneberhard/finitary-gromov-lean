/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarBounds

/-! Control the covariance for the single remaining input and state the two estimates that would rule it out. -/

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

variable {θ ε : ℝ}

variable [Nontrivial F]

theorem Selected.axis (s : Selected big k u B ν x M T) (z : F) :
    ⟪moment (kept ν t x M T),dyad z⟫ ≤ 4/dR F*‖z‖^2 ∧
    (meanSq (kept ν t x M T)/dR F-2*(tower t 4)⁻¹)*‖Tᗮ.starProjection z‖^2 ≤
      ⟪moment (kept ν t x M T),dyad z⟫ := by
  have c := transverse_cont ν (temp_pos big) s.unit.le M
  have f := boost_cont big c
  have y := boost_le big (transverse ν (temp t) x M)
  obtain ⟨_,v⟩ := s.cut.is_scalar f y
  apply v.bounds f y _ _ z
  · have r := s.cut.rank
    have w := weak_space big s.family.rank
    have j := T.finrank_add_finrank_orthogonal
    unfold dR
    exact_mod_cast (show finrank ℝ F ≤ 2*finrank ℝ Tᗮ by omega)
  · rw [one_div]
    exact (inv_le_inv₀ (tower_pos _ _) dR_pos).mpr (weak_dim big s.family.dim _ (by decide))

theorem Selected.hs (s : Selected big k u B ν x M T) :
    ‖moment (kept ν t x M T)‖^2 ≤ 4/dR F :=
  moment_hs s.smooth.cont s.smooth.bound (div_nonneg (by norm_num) dR_pos.le) fun z => (s.axis z).1

omit [Nontrivial F] [DecidableEq (Rot F)] in
theorem meanSq_split (T : Submodule ℝ F) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    meanSq f = meanSq (projected T f) + meanSq (projected Tᗮ f) := by
  unfold meanSq
  rw [← integral_add (meanSq_int (projected_cont T c) (projected_le T b))
    (meanSq_int (projected_cont Tᗮ c) (projected_le Tᗮ b))]
  exact integral_congr_ae (.of_forall fun g => norm_sq_eq_add_norm_sq_starProjection (f g) T)

omit [DecidableEq (Rot F)] in
theorem loss_total (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (∫ g, lossAt g (f g) ∂stdGaussian F) =
      1-meanSq f+meanSq (fun g => offAxis g (f g)) := by
  have m := meanSq_int c b
  have n := meanSq_int (offAxis_cont c) fun g => (offAxis_small _ _).trans (b g)
  have j : Integrable (fun g => 1-‖f g‖^2) (stdGaussian F) := (integrable_const (1:ℝ)).sub m
  unfold lossAt
  rw [integral_add j n,
    integral_sub (integrable_const (1:ℝ)) m,integral_const,probReal_univ,one_smul]
  rfl

theorem Selected.large (s : Selected big k u B ν x M T)
    (length : 1-meanSq (fieldAt ν (temp t) x M) ≤ invPower t 12888) :
    invPower t 3 < meanSq (kept ν t x M T) := by
  have l := s.loss
  rw [capped_total big (field_fit ν (temp_pos big) s.unit.le M).1
    (fun g => response_le ν _ _ _ s.unit.le)] at l
  let v := transverse ν (temp t) x M
  have c : Continuous v := transverse_cont ν (temp_pos big) s.unit.le M
  have b : ∀ g, ‖v g‖ ≤ 1 := transverse_le ν (temp t) s.unit.le M
  have a := meanSq_split T (boost_cont big c) (boost_le big v)
  change invPower t 2 < power t 12880*(1-meanSq _) + meanSq (boosted t v) at l
  have q := (boost_projected big c b T).trans
    ((mul_le_mul_of_nonneg_left s.removed (power_pos big _).le).trans (capped_negligible big (by decide)))
  have p := (mul_le_mul_of_nonneg_left length (power_pos big 12880).le).trans
    (capped_negligible big (by decide))
  change invPower t 3 < meanSq (projected Tᗮ (boosted t v))
  linarith only [a,l,q,p,invPower_gain big (by decide : 2 < 3) (by norm_num : (3:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations
