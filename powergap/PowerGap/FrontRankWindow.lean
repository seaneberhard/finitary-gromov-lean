/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExtField

/-! A rank increment small for all subsequent affordable restrictions and all admissible field projections. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


def Allowed (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (r b : ℕ) (θ : ℕ → ℝ) (i : ℕ) (a : Finset I × Submodule ℝ E) :=
  Shrink s a.1 (2^(i*b)) ∧ finrank ℝ a.2 ≤ r ∧
    forbidden J K a.2 = a.2 ∧ Fixed (relatives a.1 B) id a.2.starProjection (θ i)

structure WindowAt (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (r b N : ℕ) (θ : ℕ → ℝ) (i : ℕ) (u : Finset I) (P : Submodule ℝ E) : Prop where
  step : i < N
  sub : Shrink s u (2^(i*b))
  rank : finrank ℝ P ≤ r
  field : forbidden J K P = P
  fixed : Fixed (relatives u B) id P.starProjection (θ i)
  next : ∀ v, Shrink u v (2^b) → ∀ C : Submodule ℝ E,
    finrank ℝ C ≤ r → forbidden J K C = C →
      Fixed (relatives v B) id C.starProjection (θ (i+1)) →
        ∀ j, finrank ℝ P + j ≤ finrank ℝ C → N*j ≤ r

theorem select_window (ne : s.Nonempty) (np : 0 < N) (pos : 0 ≤ θ 0) :
    ∃ (i : ℕ) (u : Finset I) (P : Submodule ℝ E), WindowAt s B J K r b N θ i u P := by
  have seed : Allowed s B J K r b θ 0 (s,⊥) := by
    refine ⟨stay ne _,by simp,?_,?_⟩
    · change forbidden J K (⊥ : Submodule ℝ E) = ⊥
      simp [forbidden]
    · intro X _
      simp only [commError,starProjection_bot,zero_mul,mul_zero,sub_self,norm_zero]
      exact pos
  obtain ⟨i,h,⟨u,P⟩,⟨a,k,f,g⟩,z⟩ :=
    rank_increment (Allowed s B J K r b θ) (fun y => finrank ℝ y.2)
      r N np (fun _ _ _ y => y.2.1) ⟨_,seed⟩
  refine ⟨i,u,P,h,a,k,f,g,?_⟩
  intro v sub C rk field fixed
  exact z (v,C) ⟨by rw [Nat.succ_mul]; exact add_cost a sub,rk,field,fixed⟩


end Front
end BGT.Gap.Power.Rotations
