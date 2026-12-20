/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MatrixTest
public import PowerGap.PolyMean

/-! Joint bounds on the degree, coefficient cost and first-order error of a matrix word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

def wordBudget (t m : ℕ) := (tower t 4)^m

theorem wordBudget_mono (t : ℕ) (l : m ≤ n) : wordBudget t m ≤ wordBudget t n :=
  pow_le_pow_right₀ (tower_one _ _) l

theorem wordBudget_one (t m : ℕ) : 1 ≤ wordBudget t m := one_le_pow₀ (tower_one _ _)

theorem wordBudget_pos (t m : ℕ) : 0 < wordBudget t m := zero_lt_one.trans_le (wordBudget_one _ _)

theorem wordBudget_prod (m n : ℕ) (a : C ≤ tower t 4) :
    C * (wordBudget t m * wordBudget t n) ≤ wordBudget t (m+n+1) := by
  unfold wordBudget
  rw [← pow_add,pow_succ']
  exact mul_le_mul_of_nonneg_right a (pow_nonneg (tower_pos _ _).le _)

theorem four_cost (big : 6000001 ≤ t) : 4 ≤ tower t 4 :=
  (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big big _ (by decide))

structure RealWord (V : Rot E) (t m : ℕ) (u v : Rot E → ℝ) : Prop where
  test : PolyTest m (wordBudget t m) u
  jet : Jet V (stride t) (wordBudget t m) u v

structure MatrixWord (V : Rot E) (t m : ℕ) (f F : Rot E → E →L[ℝ] E) : Prop where
  test : MatrixTest m (wordBudget t m) f
  jet : Jet V (stride t) (wordBudget t m) f F

theorem MatrixWord.weaken (p : MatrixWord V t m f F) (h : m ≤ n) : MatrixWord V t n f F :=
  ⟨p.test.weaken h (wordBudget_mono _ h),p.jet.weaken (wordBudget_mono _ h)⟩

theorem MatrixWord.fixed {X : E →L[ℝ] E} (h : ‖X‖ ≤ 1) :
    MatrixWord V t 0 (fun _ => X) (fun _ => 0) := by
  refine ⟨(MatrixTest.fixed h).weaken le_rfl (wordBudget_one _ _),Jet.const ?_⟩
  exact h.trans (wordBudget_one _ _)

variable [FiniteDimensional ℝ E]

theorem MatrixWord.fixed_mul {X : E →L[ℝ] E} (h : ‖X‖ ≤ 1) (p : MatrixWord V t m f F) :
    MatrixWord V t m (fun U => X*f U) (fun U => X*F U) := by
  constructor
  · intro x y hx hy
    have h' : ‖adjoint X y‖ ≤ 1 := by
      refine ((adjoint X).le_opNorm _).trans ?_
      rw [adjoint.norm_map]
      exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans h
    exact (show (fun U => ⟪(X*f U) x,y⟫) = (fun U => ⟪f U x,adjoint X y⟫) from
      funext fun U => (adjoint_inner_right X (f U x) y).symm) ▸ p.test x (adjoint X y) hx h'
  have c (Y : E →L[ℝ] E) : ‖X*Y‖ ≤ ‖Y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  refine ⟨fun U => (c _).trans (p.jet.val U),fun U => (c _).trans (p.jet.der U),?_⟩
  intro U
  rw [← mul_smul_comm,← mul_sub,← mul_sub]
  exact (c _).trans (p.jet.rem U)

theorem MatrixWord.mul (p : MatrixWord V t m f F) (q : MatrixWord V t n g G)
    (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001) :
    MatrixWord V t (m+n+1) (fun U => f U*g U) (fun U => F U*g U+f U*G U) :=
  ⟨(p.test.mul q.test).weaken (Nat.le_succ _) (wordBudget_prod _ _
     (strong_dim big dim _ (by decide))),
    (p.jet.mul q.jet (stride_pos _).le (stride_le _)).weaken
     (wordBudget_prod _ _ (four_cost big))⟩

theorem MatrixWord.tr [Nontrivial E] (p : MatrixWord V t m f F) :
    RealWord V t m (fun U => tau (f U)) (fun U => tau (F U)) :=
  ⟨p.test.tr,p.jet.map tau tau_norm⟩

omit [FiniteDimensional ℝ E] in
theorem RealWord.weaken (p : RealWord V t m u v) (l : m ≤ n) : RealWord V t n u v :=
  ⟨p.test.weaken l (wordBudget_mono _ l),p.jet.weaken (wordBudget_mono _ l)⟩

section
omit [FiniteDimensional ℝ E]
variable {w z : Rot E → ℝ}

theorem RealWord.mul (p : RealWord V t m u v) (q : RealWord V t n w z) (big : 6000001 ≤ t) :
    RealWord V t (m+n+1) (fun U => u U*w U) (fun U => v U*w U+u U*z U) := by
  refine ⟨(p.test.mul q.test).weaken (Nat.le_succ _) ?_,
    (p.jet.mul q.jet (stride_pos _).le (stride_le _)).weaken
      (wordBudget_prod _ _ (four_cost big))⟩
  unfold wordBudget
  rw [← pow_add]
  exact wordBudget_mono _ (Nat.le_succ _)

theorem RealWord.sub (p : RealWord V t m u v) (q : RealWord V t m w z) (big : 6000001 ≤ t) :
    RealWord V t (m+1) (fun U => u U-w U) (fun U => v U-z U) := by
  have e : wordBudget t m + wordBudget t m ≤ wordBudget t (m+1) := by
    rw [← two_mul,wordBudget,wordBudget,pow_succ']
    exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 4).trans (four_cost big))
      (wordBudget_pos _ _).le
  exact ⟨(p.test.sub q.test).weaken (Nat.le_succ _) e,(p.jet.sub q.jet).weaken e⟩

theorem real_word_sum {I : Type} (a : Finset I) {x y : I → Rot E → ℝ}
    (p : ∀ i ∈ a, RealWord V t m (x i) (y i)) (c : (a.card:ℝ) ≤ tower t 4) :
    RealWord V t (m+1) (fun U => ∑ i ∈ a, x i U) (fun U => ∑ i ∈ a, y i U) := by
  have e : a.card * wordBudget t m ≤ wordBudget t (m+1) := by
    rw [wordBudget,wordBudget,pow_succ']
    exact mul_le_mul_of_nonneg_right c (wordBudget_pos _ _).le
  exact ⟨(poly_sum a (fun i hi => (p i hi).test)).weaken (Nat.le_succ _) e,
    (jet_sum a (fun i hi => (p i hi).jet)).weaken e⟩

theorem RealWord.mean {law : Law E} {J K : E →L[ℝ] E} {Q : Submodule ℝ E}
    (p : RealWord V t m u v) (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : Admissible Q J K V) (l : m ≤ momentOrder t (finrank ℝ E)) :
    |law.mean v| ≤ (tower t 1164770)⁻¹ := by
  have e : wordBudget t m ≤ tower t 1164760 := tensor_power big (l.trans (moment_order_le big _)) (by decide)
  exact integral_derivative big h s l p.test p.jet e e
end
end Sketch
end BGT.Gap.Power.Rotations
