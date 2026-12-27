/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDescentPrice

/-! Iterating the short commutator step until the trace is small. -/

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


def SquareStep (D T : Finset (Rot E)) (J : E →L[ℝ] E) (t n q : ℕ) : Prop :=
  ∀ l, 150000 ≤ l → l ≤ 170000 → ∀ X ∈ normalRange D T q (heightN t l*n),
    ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), SquaresBias 2 (1/10^40) J X Y

theorem SquareStep.descend (s : SquareStep D T J t n q)
    (x : X ∈ normalRange D T q (heightN t 150000*n)) (a : 1/100 < bias J X)
    (d : 1/10^28 ≤ 1-bias J X) :
    ∃ i ≤ 20000, ∃ Y ∈ normalRange D T q (heightN t (150000+i)*n),
      1/20000 ≤ bias J Y ∧ bias J Y ≤ 1/100 := by
  by_contra! bad
  have induct (i : ℕ) (h : i ≤ 20000) :
      ∃ Y ∈ normalRange D T q (heightN t (150000+i)*n),
        1/100 < bias J Y ∧ (201/200)^i*(1/10^28) ≤ 1-bias J Y := by
    induction i with
    | zero => exact ⟨X,x,a,by rw [pow_zero,one_mul]; exact d⟩
    | succ i ih =>
      obtain ⟨Y,y,b,c⟩ := ih (by omega)
      obtain ⟨Z,z,v⟩ := s _ (by omega) (by omega) Y y
      have g : 1/20000 ≤ bias J Z := by
        linarith only [v.lower,pow_le_pow_left₀ (by norm_num) b.le 2]
      refine ⟨Z,z,bad (i+1) h _ z g,?_⟩
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 201/200)).trans
        (deficit_step b ((deficit_base _).trans c) v.upper)
  obtain ⟨Y,_,_,b⟩ := induct 20000 le_rfl
  exact deficit_limit.not_ge (b.trans (sub_le_self _ (norm_nonneg _)))

end Front
end BGT.Gap.Power.Rotations
