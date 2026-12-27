/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTravelDesign

/-! A nonnegative trace polynomial detects a large singular value. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}


def tailTrace (M : E →L[ℝ] E) (k : ℕ) := realTr ((adjoint M*M)^k)

theorem tail_trace_data (M : E →L[ℝ] E) (k : ℕ) :
    ∃ a : Fin (finrank ℝ E) → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ ‖M‖^2) ∧
      (∀ c : ℝ, 0 ≤ c → (∀ i, a i ≤ c) → ‖M‖^2 ≤ c) ∧
      tailTrace M k = ∑ i, (a i)^k := by
  obtain ⟨b,a,d,h⟩ := gram_diagonal (Y:=M)
  have u : ‖adjoint M*M‖ = ‖M‖^2 := (norm_adjoint_comp_self M).trans (sq _).symm
  refine ⟨a,h,fun i => (le_abs_self _).trans ((d.eval_le i).trans_eq u),?_,?_⟩
  · intro c p v
    exact u.symm.le.trans (diagonal_bound b b _ a d.eval p fun i => ⟨h i,v i⟩)
  have e (i : Fin (finrank ℝ E)) (l : ℕ) : ((adjoint M*M)^l) (b i) = (a i)^l • b i := by
    induction l with
    | zero => rw [pow_zero,pow_zero,one_smul];rfl
    | succ l ih =>
      rw [pow_succ,pow_succ]
      change ((adjoint M*M)^l) ((adjoint M*M) (b i)) = _
      rw [d.eval,map_smul,ih,smul_smul,mul_comm]
  rw [tailTrace,realTr_basis b]
  exact sum_congr rfl fun i _ => by
    rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,mul_one]

theorem tail_trace_bounds (M : E →L[ℝ] E) (k : ℕ) :
    0 ≤ tailTrace M k ∧ tailTrace M k ≤ dR E * (‖M‖^2)^k := by
  obtain ⟨a,p,q,_,e⟩ := tail_trace_data M k
  rw [e]
  refine ⟨sum_nonneg fun i _ => pow_nonneg (p _) _,?_⟩
  exact (sum_le_sum fun i _ => pow_le_pow_left₀ (p i) (q i) k).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];rfl)

theorem tail_trace_lower (p : 0 ≤ a) (q : a < ‖M‖) (k : ℕ) :
    (a^2)^k ≤ tailTrace M k := by
  obtain ⟨b,h,_,u,e⟩ := tail_trace_data M k
  have v : ∃ i, a^2 < b i := by
    by_contra! g
    exact (pow_lt_pow_left₀ q p (by decide : 2 ≠ 0)).not_ge (u _ (sq_nonneg _) g)
  obtain ⟨i,g⟩ := v
  rw [e]
  exact (pow_le_pow_left₀ (sq_nonneg _) g.le k).trans (single_le_sum
    (f:=fun i => (b i)^k) (fun i _ => pow_nonneg (h _) _) (mem_univ i))

end Front
end BGT.Gap.Power.Rotations
