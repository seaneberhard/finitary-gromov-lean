/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGramCollision

/-! A short positive power has substantial trace correlation with a given matrix. -/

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

theorem orbit_inner (X : Rot E) (M : E →L[ℝ] E) (p : n ≤ k) :
    ⟪vec (op (X^n)*M),vec (op (X^k)*M)⟫ =
      realTr (adjoint M * (op (X^(k-n))*M)) := by
  rw [vec_trace,transpose_mul,reverse_adj,mul_assoc,← mul_assoc (op (X^n)⁻¹),
    ← map_mul,show (X^n)⁻¹*X^k = X^(k-n) by
      rw [inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le p]]

theorem orbit_collision (X : Rot E) (M : E →L[ℝ] E) (p : 0 ≤ a)
    (h : ∀ j : ℕ, 0 < j → j ≤ (finrank ℝ E)^2 →
      |realTr (adjoint M * (op (X^j)*M))| ≤ a) :
    ‖M‖^2 ≤ ((dR E)^2+1)*a := by
  let N := (finrank ℝ E)^2+1
  let v (i : Fin N) := vec (op (X^i.val)*M)
  have e (i j : Fin N) (p : i < j) : |⟪v i,v j⟫| ≤ a := by
    unfold v
    rw [orbit_inner X M p.le]
    exact h _ (by omega) (by unfold N at *;omega)
  have r (i j : Fin N) (p : i ≠ j) : |⟪v i,v j⟫| ≤ a := by
    rcases lt_or_gt_of_ne p with l|l
    · exact e i j l
    have h' : ⟪v i,v j⟫ = ⟪v j,v i⟫ := real_inner_comm (v j) (v i)
    exact (congrArg abs h').le.trans (e j i l)
  have g : finrank ℝ (E ⊗[ℝ] E) < N := by
    rw [finrank_tensorProduct,← sq];exact Nat.lt_succ_self _
  have f := gram_collision v g p (b:=‖vec M‖^2)
    (fun i => by unfold v;rw [hs_left_op]) r
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_lt_vec _) _).trans (f.trans_eq
    (by simp only [N,dR,Nat.cast_add,Nat.cast_pow,Nat.cast_one]))

end Front
end BGT.Gap.Power.Rotations
