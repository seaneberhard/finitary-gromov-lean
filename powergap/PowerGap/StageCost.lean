/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarBlock

/-! One common bound on the losses of a relative spectral cut and the subsequent polar correction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {B M a g δ τ : ℝ} {d h n r : ℕ}

theorem correction_cost (big : 20 ≤ B) (gp : 0 < g) (inv : g⁻¹ ≤ B)
    (dim : (d:ℝ) ≤ B) (p : 0 ≤ a) :
    cutError d g (a*B) ≤ 2*B^6*a ∧ correctionCost d g (a*B) ≤ 5*B^6*a := by
  have bp : 1 ≤ B := by linarith
  have b : 0 < B := by linarith
  have k : (d:ℝ)^2 ≤ B^2 := pow_le_pow_left₀ (by positivity) dim 2
  have h (x : ℝ) (xp : 0 ≤ x) (xb : x ≤ B^3) :
      (d:ℝ)^2*(x*(2*(a*B))) ≤ 2*B^6*a := by
    refine (mul_le_mul k (mul_le_mul_of_nonneg_right xb
      (show 0 ≤ 2*(a*B) by positivity)) (by positivity) (by positivity)).trans_eq ?_
    ring
  have c : cutError d g (a*B) ≤ 2*B^6*a :=
    h _ (by positivity) (inv.trans (le_self_pow₀ bp (by decide)))
  have i : (g^3)⁻¹ ≤ B^3 := by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) inv 3
  have l : a*B*g⁻¹ ≤ B^6*a := by
    refine (mul_le_mul_of_nonneg_left inv (by positivity : 0 ≤ a*B)).trans ?_
    rw [mul_assoc,← sq,mul_comm a]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bp (by decide)) p
  refine ⟨c,?_⟩
  unfold correctionCost polarError
  linarith only [c,h _ (by positivity) i,l]

def stepError (δ B : ℝ) (h : ℕ) := δ*(B^8)^h

theorem stepError_hold (big : 20 ≤ B) (dp : 0 ≤ δ) (limit : δ*B^24 ≤ τ)
    (low : h ≤ 2) :
    stepError δ B h ≤ B^6*stepError δ B h ∧ 20*B^6*stepError δ B h ≤ τ := by
  have bp : 1 ≤ B := by linarith
  have pos : 0 < B := by linarith
  have p : 0 ≤ stepError δ B h := by unfold stepError; positivity
  refine ⟨le_mul_of_one_le_left p (one_le_pow₀ bp),?_⟩
  calc
    _ ≤ B^2*B^6*stepError δ B h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (big.trans (le_self_pow₀ bp (by decide))) (by positivity)) p
    _ = δ*B^(8+8*h) := by
      rw [stepError,pow_add,pow_mul,← pow_add]
      ring
    _ ≤ δ*B^24 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bp (by omega)) dp
    _ ≤ τ := limit

theorem stepError_grow (big : 20 ≤ B) (dp : 0 ≤ δ) (h : ℕ) :
    20*B^6*stepError δ B h ≤ stepError δ B (h+1) := by
  have bp : 1 ≤ B := by linarith
  have p : 0 ≤ stepError δ B h := by unfold stepError; positivity
  calc
    _ ≤ B^2*B^6*stepError δ B h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (big.trans (le_self_pow₀ bp (by decide))) (by positivity)) p
    _ = _ := by rw [stepError,stepError,pow_succ]; ring

theorem step_small (p : 1 ≤ M) (dim : (d:ℝ) ≤ M) :
    (d:ℝ)*(M^4)⁻¹ ≤ M⁻¹ ∧ √((d:ℝ)*(M^4)⁻¹) ≤ M⁻¹ := by
  have mp : 0 < M := by linarith
  have k : (d:ℝ)*(M^4)⁻¹ ≤ (M⁻¹)^2 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← div_eq_inv_mul]
    field_simp
    exact dim.trans (le_self_pow₀ p (by decide))
  refine ⟨k.trans (by rw [sq]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ p)),?_⟩
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,k⟩)

def scaleStages (rp : 0 < r) (mp : 1 ≤ M) (dim : (n:ℝ) ≤ M)
    (big : 20 ≤ B) (inv : M^4 ≤ B) (dp : 0 ≤ δ) (limit : δ*B^24 ≤ τ)
    (bound : τ ≤ 1) : Stages n r τ where
  g := (M^4)⁻¹
  error := M⁻¹
  track := stepError δ B
  test := fun h => stepError δ B h * B
  rp := rp
  gp := by positivity
  small := inv_le_one_of_one_le₀ (one_le_pow₀ mp)
  ep := by intro h _; unfold stepError; positivity
  dp := by intro h _; unfold stepError; positivity
  gap := fun d le => (step_small mp ((Nat.cast_le.mpr le).trans dim)).1
  root := fun d le => (step_small mp ((Nat.cast_le.mpr le).trans dim)).2
  fit := by
    intro h low d le
    have k := correction_cost big (show 0 < (M^4)⁻¹ by positivity)
      (by rwa [inv_inv]) (((Nat.cast_le.mpr le).trans dim).trans
        ((le_self_pow₀ mp (by decide)).trans inv)) (show 0 ≤ stepError δ B h by
          unfold stepError; positivity)
    obtain ⟨a,b⟩ := stepError_hold big dp limit low
    have c := show 0 ≤ stepError δ B h by unfold stepError; positivity
    linarith only [a,b,c,k.1]
  room := by
    intro h low d le
    have k := correction_cost big (show 0 < (M^4)⁻¹ by positivity)
      (by rwa [inv_inv]) (((Nat.cast_le.mpr le).trans dim).trans
        ((le_self_pow₀ mp (by decide)).trans inv)) (show 0 ≤ stepError δ B h by
          unfold stepError; positivity)
    linarith only [bound,(stepError_hold big dp limit low.le).2,k.2]
  next := by
    intro h low d le
    have k := correction_cost big (show 0 < (M^4)⁻¹ by positivity)
      (by rwa [inv_inv]) (((Nat.cast_le.mpr le).trans dim).trans
        ((le_self_pow₀ mp (by decide)).trans inv)) (show 0 ≤ stepError δ B h by
          unfold stepError; positivity)
    obtain ⟨a,b⟩ := stepError_hold big dp limit low.le
    have c := show 0 ≤ stepError δ B h by unfold stepError; positivity
    linarith only [a,c,k.2,stepError_grow big dp h]

end BGT.Gap.Power.Rotations
