/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLagSum

/-! The weighted cosine energy is controlled by the projected traces. -/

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


theorem swap_double (l : ℕ) (f : ι → ι → ℕ → ℕ → ℝ) :
    (∑ i, ∑ j, ∑ n ∈ range l, ∑ k ∈ range l, f i j n k) =
      ∑ n ∈ range l, ∑ k ∈ range l, ∑ i, ∑ j, f i j n k := by
  let A := (univ : Finset ι) ×ˢ (univ : Finset ι)
  let B := range l ×ˢ range l
  have a := sum_comm (s:=A) (t:=B) (f:=fun i n => f i.1 i.2 n.1 n.2)
  simpa only [A,B,sum_product] using a

theorem cos_energy (h : Diagonal e (cosOp X) c₁) (P : Submodule ℝ E) (l : ℕ) :
    ∑ i, ∑ j, cosWeight e P i * cosWeight e P j * cosKernel l (c₁ i) (c₁ j) ≤
      (l:ℝ)*(2*∑ n ∈ range l, realTr (P.starProjection * op (X^n))^2) := by
  refine le_trans ?_ (lag_total (fun k => realTr (P.starProjection * op (X^k))^2)
    (fun _ => sq_nonneg _) l)
  simp only [cosKernel,mul_sum]
  rw [swap_double]
  apply le_of_eq
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro k _
  rw [cos_weight_power h,sq,sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end Front
end BGT.Gap.Power.Rotations
