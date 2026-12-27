/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCodeExtract

/-! Keep the initial entropy after passing to normalized distance. -/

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


omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem AtMost.letter (h : 1 ∈ A₁) (v : X ∈ T) (p : 1 ≤ n) : AtMost A₁ T n X := by
  refine ⟨1,p,?_⟩
  simpa using (NormalWord.letter h v)

theorem FieldDesign.initial (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) :
    ∃ A ⊆ T, HSSeparated A (1/10^11) ∧
      2^(finrank ℝ E*t^27187899) < A.card := by
  have y := z.big
  have h : 6000001 ≤ t := by omega
  have one : 1 ∈ (relatives s B)^windowN t 22710000 η := one_mem_pow (rel_one z.ne)
  have v := inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big h 22704000 (by decide))
  obtain ⟨A,a,b,c⟩ := m.code_extract z
    (fun _ x => AtMost.letter one x (height_pos _ _)) m.apart
    (by linarith only [v]) (by norm_num : (10:ℝ)+1/20000 ≤ 2^20*(1/20000))
  refine ⟨A,a,b,?_⟩
  have d := z.high
  have p : 80 ≤ finrank ℝ E := by
    have e : t ≤ t^53999000 := Nat.le_self_pow (by decide) _
    omega
  have j : t^27187899+1 ≤ t^27187900 :=
    Nat.pow_lt_pow_right (by omega) (by decide)
  have e := Nat.mul_le_mul_left (finrank ℝ E) j
  rw [mul_add,mul_one] at e
  by_contra! k
  refine m.many.not_ge (c.trans ((Nat.mul_le_mul_right _ k).trans ?_))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Front
end BGT.Gap.Power.Rotations
