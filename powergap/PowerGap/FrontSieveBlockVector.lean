/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSievePhaseOne
public import Mathlib.Tactic.Abel

/-! Elementary Euclidean norm and a real orthogonal group action. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace RealBlocks
open Phases Sample Matrix
open scoped Matrix

variable {G I B : Type} [Group G] [Fintype I] [DecidableEq I]
  {u v : I → ℝ} {s : Finset I} {x y z : G} {a b : ℝ}

def mag (u : I → ℝ) := Real.sqrt (u ⬝ᵥ u)

omit [DecidableEq I] in
theorem mag_nn (u : I → ℝ) : 0 ≤ mag u := Real.sqrt_nonneg _

omit [DecidableEq I] in
theorem mag_sq (u : I → ℝ) : mag u ^ 2 = u ⬝ᵥ u :=
  Real.sq_sqrt (sum_nonneg fun _ _ => mul_self_nonneg _)

omit [DecidableEq I] in
theorem mag_sub (u v : I → ℝ) : mag (u-v) ≤ mag u + mag v := by
  have z : (u ⬝ᵥ v)^2 ≤ (mag u * mag v)^2 := by
    rw [mul_pow,mag_sq,mag_sq]; exact cs _ _
  have m : -(mag u * mag v) ≤ u ⬝ᵥ v := by
    nlinarith only [z,mul_nonneg (mag_nn u) (mag_nn v)]
  apply le_of_sq_le_sq _ (add_nonneg (mag_nn _) (mag_nn _))
  rw [mag_sq,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm v u]
  linarith only [m,mag_sq u, mag_sq v]

omit [DecidableEq I] in
theorem mag_neg (u : I → ℝ) : mag (-u) = mag u := by
  simp [mag,neg_dotProduct,dotProduct_neg]

omit [DecidableEq I] in
theorem mag_triangle (u v w : I → ℝ) : mag (u-w) ≤ mag (u-v) + mag (v-w) := by
  have a := mag_sub (u-v) (-(v-w))
  rw [mag_neg,sub_neg_eq_add,sub_add_sub_cancel] at a
  exact a

theorem mag_axis (j : I) : mag (Pi.single j (1:ℝ)) = 1 := by
  simp [mag,dotProduct,Pi.single_apply]

def On (s : Finset I) (u : I → ℝ) := ∀ i ∉ s, u i = 0

omit [Fintype I] [DecidableEq I] in
theorem On.sub (x : On s u) (y : On s v) : On s (u-v) := by
  intro i e
  simp only [Pi.sub_apply,x i e,y i e,sub_zero]

omit [Fintype I] in
theorem on_axis {j : I} (h : j ∈ s) : On s (Pi.single j 1) := by
  intro i e
  have n : i ≠ j := fun w => e (w.symm ▸ h)
  simp [n]

/-- No finiteness assumption is made on the acting group. -/
structure Motion (G I : Type) [Group G] [Fintype I] [DecidableEq I] where
  act : G → Matrix I I ℝ
  mul : ∀ x y, act (x*y) = act x * act y
  id : act 1 = 1
  inv : ∀ x, act x⁻¹ = (act x)ᵀ

namespace Motion
variable (F : Motion G I)

def stable (s : Finset I) := ∀ x v, On s v → On s (F.act x *ᵥ v)

theorem whole : F.stable univ := by simp [stable,On]

theorem rot (x : G) : IsRot (F.act x) := by
  constructor
  · rw [← F.inv,← F.mul,mul_inv_cancel,F.id]
  · rw [← F.inv,← F.mul,inv_mul_cancel,F.id]

theorem coords (x : G) : Frame (F.act x) := by
  constructor
  · intro i j
    have v := congrArg (fun M : Matrix I I ℝ => M i j) (F.rot x).rows
    simpa [Matrix.mul_apply,Matrix.one_apply] using v
  · intro i j
    have v := congrArg (fun M : Matrix I I ℝ => M i j) (F.rot x).cols
    simpa [rev,Matrix.mul_apply,Matrix.one_apply] using v

theorem iso (x : G) (v : I → ℝ) : mag (F.act x *ᵥ v) = mag v := by
  unfold mag
  rw [dotProduct_mulVec,← mulVec_transpose, mulVec_mulVec, (F.rot x).cols, one_mulVec]

theorem compose (x y : G) (v : I → ℝ) :
    F.act (x*y) *ᵥ v = F.act x *ᵥ F.act y *ᵥ v := by
  rw [F.mul,mulVec_mulVec]

end Motion
end RealBlocks
end Growth.Sieve
