/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PolyTest
public import PowerGap.FirstOrder

/-! Expectation of the derivative via a finite difference and the moment comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m n : ℕ} {C D δ : ℝ} {f g : Rot E → ℝ}

variable {law : Law E} {s : ℝ} {V : Rot E} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {t : ℕ}
set_option exponentiation.threshold 25000000

def expect (law : Law E) : (Rot E → ℝ) →ₗ[ℝ] ℝ where
  toFun := law.mean
  map_add' := law.mean_add
  map_smul' a f := by
    simp only [Law.mean,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_comm _ a]

theorem expect_eq (law : Law E) (f : Rot E → ℝ) : expect law f = law.mean f := rfl

theorem expect_bound (law : Law E) (h : ∀ U, |f U| ≤ C) : |expect law f| ≤ C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (law.mean_const C).le
  apply sum_le_sum
  intro i hi
  change |law.mass i * f i.2| ≤ law.mass i*C
  rw [abs_mul,abs_of_nonneg (law.pos _ hi)]
  exact mul_le_mul_of_nonneg_left (h _) (law.pos _ hi)

def changeBy (V : Rot E) : (Rot E → ℝ) →ₗ[ℝ] (Rot E → ℝ) where
  toFun f U := f (V*U)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem MomentLaw.poly (u : MomentLaw law t Q J K) (v : Admissible Q J K V)
    (ord : m ≤ momentOrder t (finrank ℝ E)) (p : PolyTest m C f) :
    |expect law (changeBy V f) - expect law f| ≤ C*(tower t 1164810)⁻¹ := by
  rw [abs_sub_comm]
  apply p (expect law - (expect law).comp (changeBy V)) _ (inv_nonneg.mpr (tower_pos _ _).le)
  intro I _ a x y l r
  exact u V v (a.trans ord) x y l r

theorem Jet.average (b : Jet V s D f g) (law : Law E) (h : 0 ≤ s) :
    s * |expect law g| ≤ |expect law (changeBy V f) - expect law f| + s^2*D := by
  have w : |expect law (changeBy V f-f-s • g)| ≤ s^2*D :=
    expect_bound law (fun U => by rw [← Real.norm_eq_abs]; exact b.rem U)
  rw [map_sub,map_sub,map_smul,smul_eq_mul] at w
  have k := abs_sub (expect law (changeBy V f)-expect law f)
    (expect law (changeBy V f)-expect law f-s*expect law g)
  rw [sub_sub_cancel,abs_mul,abs_of_nonneg h] at k
  exact k.trans (add_le_add le_rfl w)

theorem mean_shift (u : MomentLaw law t Q J K) (v : Admissible Q J K V)
    (ord : m ≤ momentOrder t (finrank ℝ E)) (p : PolyTest m C f) (b : Jet V s D f g) (h : 0 ≤ s) :
    s * |law.mean g| ≤ C*(tower t 1164810)⁻¹ + s^2*D :=
  (b.average law h).trans (add_le_add (u.poly v ord p) le_rfl)

def stride (t : ℕ) := (tower t 1164790)⁻¹

theorem stride_pos (t : ℕ) : 0 < stride t := inv_pos.mpr (tower_pos _ _)

theorem stride_le (t : ℕ) : stride t ≤ 1 := inv_le_one_of_one_le₀ (tower_one _ _)

theorem stride_budget (big : 6000001 ≤ t) (c : C ≤ tower t 1164760) (d : D ≤ tower t 1164760) :
    C*(tower t 1164810)⁻¹ + stride t ^2*D ≤ stride t * (tower t 1164770)⁻¹ := by
  have h : (tower t 1164810)⁻¹ ≤ stride t ^2 := by
    rw [stride,inv_pow]
    apply inv_anti₀ (pow_pos (tower_pos t 1164790) 2)
    exact tower_raise big (by decide) (by omega)
  have e : 2 * tower t 1164760 * tower t 1164770 ≤ tower t 1164790 := by
    have l : 2 ≤ tower t 1164770 :=
      (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    refine le_trans ?_ (tower_raise (k := 1164770) (j := 1164790) (m := 3) big (by decide) (by omega))
    rw [pow_succ,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul l (tower_mono big (a := 1164760) (b := 1164770) (by decide))
      (tower_pos _ _).le (tower_pos _ _).le) (tower_pos _ _).le
  have a : 2 * tower t 1164760 * stride t ≤ (tower t 1164770)⁻¹ := by
    rw [stride,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact e
  refine (add_le_add (mul_le_mul c h (inv_nonneg.mpr (tower_pos _ _).le) (tower_pos _ _).le)
    (mul_le_mul_of_nonneg_left d (sq_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (stride_pos _).le)
  exact le_of_eq (by ring)

theorem integral_derivative (big : 6000001 ≤ t) (u : MomentLaw law t Q J K)
    (v : Admissible Q J K V) (ord : m ≤ momentOrder t (finrank ℝ E)) (p : PolyTest m C f)
    (b : Jet V (stride t) D f g) (c : C ≤ tower t 1164760) (d : D ≤ tower t 1164760) :
    |law.mean g| ≤ (tower t 1164770)⁻¹ :=
  le_of_mul_le_mul_left ((mean_shift u v ord p b (stride_pos _).le).trans
    (stride_budget big c d)) (stride_pos _)

end Sketch
end BGT.Gap.Power.Rotations
