/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlMean

/-! Expressing matrix entries of a conjugate as sums of degree two tests. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]


omit [FiniteDimensional ℝ E] in
theorem carry_entry (e : OrthonormalBasis (Fin n) ℝ E) (M : E →L[ℝ] E)
    (x y : E) (U : Rot E) :
    ⟪carryOp M U x,y⟫ =
      ∑ i, testProd ![e i,M (e i)] ![x,y] U := by
  change ⟪U (M (U.symm x)),y⟫ = _
  rw [← e.sum_repr' (U.symm x)]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,testProd,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  refine sum_congr rfl fun i _ => ?_
  rw [← U.inner_map_map (e i) (U.symm x),U.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
theorem carry_average (e : OrthonormalBasis (Fin n) ℝ E) (M : E →L[ℝ] E)
    (x y : E) (law : Law E) (f : Rot E → Rot E) :
    ⟪law.mean (fun U => carryOp M (f U)) x,y⟫ =
      ∑ i, law.mean (fun U => testProd ![e i,M (e i)] ![x,y] (f U)) := by
  simp only [Law.mean,_root_.sum_apply,smul_apply,sum_inner,real_inner_smul_left,
    carry_entry e,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]

end Front
end BGT.Gap.Power.Rotations
