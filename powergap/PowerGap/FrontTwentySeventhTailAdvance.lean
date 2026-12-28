/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTailClique

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Renewal at the common cutoff for the later interval and spreading. -/

section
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

def LateAdvance (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q j w : ℕ) : Prop :=
  ∀ l, 3 ≤ l → l ≤ 130000 → ∀ X ∈ normalRange D T q (heightN t l*n), LightAt X t j →
    ∀ k ≤ 40000000, invPower t k ≤ |tau (P.starProjection*op X)| →
    w < k+k+1+1000 ∧ ∀ i ≤ 14216441, k+k+1 ≤ w+(i+2) → Signal D T J P t n q (l+2) (i+4) 6480000

theorem Platform.late_advance (v : Platform (relatives s B) T t n
      (reachField η (tower t 26268770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26268770)))
    (g : ProbeSpace t) (rate : Rate b₀ w e) (pay : CountAt (relatives s B) T η t j b₀) :
    LateAdvance (relatives s B) T J P t n (reachField η (tower t 26268770)) j w := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  intro l lo hi X x light k low u
  have a := v.1
  have f := a.span.trans (height_le z.big (by decide : 26225774 ≤ 26231270))
  have r := Nat.mul_le_mul_right n (height_le z.big (by omega : l ≤ 240000))
  have d : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X light (range_normal one x z.big (r.trans f)) A₁
    (fun _ b => range_normal one (a.small.sub b) z.big (d.trans f)) a.small.sep
  have y := range_le one (Nat.mul_le_mul_right n (height_le z.big (by omega : l ≤ 200000))) x
  obtain ⟨j₀,t₀⟩ := v.retain z.big g one sym rate y low u sub sep p
  refine ⟨j₀,?_⟩
  intro i b c
  obtain ⟨C₁,q₁,q₂,q₃,q₄⟩ := t₀ i c
  exact v.late_signal m z h (a.kept z.big one sym lo x q₁) q₂ q₃ q₄
    (by omega) (by omega) (by omega)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
