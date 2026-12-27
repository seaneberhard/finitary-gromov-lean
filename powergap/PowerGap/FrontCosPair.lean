/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnTiny

/-! A real diagonal formula for every power difference. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}


theorem cos_diag_inner (h : Diagonal e (cosOp X) c₁) (i : ι) (n : ℕ) :
    ⟪op (X^n) (e i),e i⟫ = turnCos n (c₁ i) := by
  have w := congrArg (fun v => ⟪v,e i⟫) (cosOp_eval h n i)
  simp only [cosOp,← reverse_adj,smul_apply,add_apply,real_inner_smul_left,inner_add_left,
    adjoint_inner_left,real_inner_comm (e i) (op _ (e i)),real_inner_self_eq_norm_sq,
    e.orthonormal.norm_eq_one] at w
  rw [real_inner_comm]
  linarith only [w]

def lagIndex (n k : ℕ) := n-k+(k-n)

omit [FiniteDimensional ℝ E] in
theorem rotate_pair (X : Rot E) (x : E) (n k : ℕ) :
    ⟪op (X^n) x,op (X^k) x⟫ = ⟪op (X^(lagIndex n k)) x,x⟫ := by
  have aux (a b : ℕ) (p : b ≤ a) :
      ⟪op (X^a) x,op (X^b) x⟫ = ⟪op (X^(lagIndex a b)) x,x⟫ := by
    rw [show lagIndex a b = a-b by unfold lagIndex;omega,show X^a = X^b*X^(a-b) by
      rw [← pow_add,Nat.add_sub_of_le p]]
    exact (X^b).inner_map_map ((X^(a-b)) x) x
  rcases le_total k n with p|p
  · exact aux _ _ p
  rw [real_inner_comm,show lagIndex n k = lagIndex k n by unfold lagIndex;omega];exact aux _ _ p

theorem rotate_cosine (h : Diagonal e (cosOp X) c₁) (i : ι) (n k : ℕ) :
    ⟪op (X^n) (e i),op (X^k) (e i)⟫ = turnCos (lagIndex n k) (c₁ i) := by
  rw [rotate_pair,cos_diag_inner h]

end Front
end BGT.Gap.Power.Rotations
