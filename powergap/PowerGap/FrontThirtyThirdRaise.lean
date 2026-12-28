/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyThirdTailEnd
public import PowerGap.FrontThirtyThirdTestSeed

/-! Pass a phase-sensitive trace through the middle count and the later power iteration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyThird
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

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

theorem Platform.raise_test [Nontrivial E] {W : Rot E}
    (v : Platform (relatives s B) T t n (reachField η (tower t 26388770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26388770)))
    (g : ProbeSpace t) (pay : CountAt (relatives s B) T η t 7620000 16943504)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26388770)) (heightN t 1000*n))
    (light : LightAt X t 7620000) (comm : ∀ Y ∈ A₁, Commute (op W) (op Y))
    (u : invPower t 9639000 ≤ |tau (P.starProjection*op (W*X))|) :
    Signal (relatives s B) T J P t n (reachField η (tower t 26388770)) 1002 9500000 6655500 := by
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  have a := v.1
  have f := a.span.trans (height_le z.big (by decide : 26345774 ≤ 26351270))
  have r := Nat.mul_le_mul_right n (height_le z.big (by decide : 1000 ≤ 240000))
  have d : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X light (range_normal one x z.big (r.trans f)) A₁
    (fun _ b => range_normal one (a.small.sub b) z.big (d.trans f)) a.small.sep
  have y := range_le one (Nat.mul_le_mul_right n (height_le z.big (by decide : 1000 ≤ 200000))) x
  have t₀ := v.retain_test z.big g one sym rate_middle y comm (by decide : 9639000 ≤ 40000000)
    u sub sep p
  obtain ⟨C₁,q₁,q₂,q₃,q₄⟩ := t₀.2 9499996 (by decide)
  exact v.late_signal m z h (a.kept z.big one sym (by decide : 3 ≤ 1000) x q₁) q₂ q₃ q₄
    (by decide) (by decide) (by decide)

theorem Signal.too_large [Nontrivial E] (first : Signal D T J P t n q 1002 9500000 6655500)
    (a : LateAdvance D T J P t n q 13311000 18035300)
    (b : LateAdvance D T J P t n q 7620000 10236500)
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (high : t^73199000 < finrank ℝ E) : False := by
  have step {l k m : ℕ} (u : Signal D T J P t n q l k 6655500)
      (r : 3 ≤ l) (z : l ≤ 120000) (d : LateImproves k m 6655500 18035300) :=
    (u.balance h s v big g base one high r (by omega) (by decide)).late_next
      a a b p one big r z d
  have k₂ := step first (by decide) (by decide)
    (by unfold LateImproves; decide : LateImproves 9500000 4300000 6655500 18035300)
  have k₃ := step k₂.2 (by decide) (by decide)
    (by unfold LateImproves; decide : LateImproves 4300000 0 6655500 18035300)
  exact (by decide : ¬4 ≤ 0) k₃.1

end ThirtyThird
end Front
end BGT.Gap.Power.Rotations
