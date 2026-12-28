/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhPowerEnd
public import PowerGap.FrontTwentySeventhTailAdvance

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Iteration entirely in the later interval. -/

section
open Sketch
variable {o : ℕ}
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

theorem LateAdvance.output (h : LateAdvance D T J P t n q j w)
    (r : 3 ≤ l) (h₁ : l ≤ 130000) (x : X ∈ normalRange D T q (heightN t l*n))
    (a : LightAt X t j) (k₁ : k ≤ 40000000)
    (u : invPower t k ≤ |tau (P.starProjection*op X)|)
    (lo : m = 0 ∨ 4 ≤ m) (hi : m ≤ 14216445) (d : k+k+1001 ≤ w+m) :
    4 ≤ m ∧ Signal D T J P t n q (l+2) m 6480000 := by
  obtain ⟨b,f⟩ := h l r h₁ X x a k k₁ u
  have g := f (m-4) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 4 ≤ m)] at g
  exact ⟨by omega,g⟩

end

section
open Sketch
variable {o : ℕ}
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

def LateImproves (k m o w : ℕ) : Prop :=
  (m = 0 ∨ 4 ≤ m) ∧ m ≤ 14216445 ∧ k ≤ 40000000 ∧
  k+k+1001 ≤ w+m ∧ 2*min k o+1001 ≤ 10818400+m ∧
  (min k 4000000+min k 4000000+1000)+(min k 4000000+min k 4000000+1000)+1001 ≤ 17686100+m

theorem PowerOptions.late_next (u : PowerOptions D T J P t n q l k o)
    (adv : LateAdvance D T J P t n q (o+o) w)
    (peak : LateAdvance D T J P t n q 12960000 17686100)
    (mid : LateAdvance D T J P t n q 8000000 10818400) (p : SpreadStep D T J P t n q)
    (one : 1 ∈ D) (big : 120000000 ≤ t)
    (lo : 3 ≤ l) (hi : l ≤ 120000) (r : LateImproves k m o w) :
    4 ≤ m ∧ Signal D T J P t n q (l+4) m 6480000 := by
  obtain ⟨X,x,b,c⟩ := u
  obtain ⟨g,h,e,d,f,y⟩ := r
  rcases c with c|⟨v,c⟩|⟨v,b₁,b₂⟩
  · obtain ⟨k₁,k₂⟩ := adv.output (by omega) (by omega) x c e b g h d
    exact ⟨k₁,k₂.grow one big (by omega)⟩
  · have q₁ : min k o ≤ 40000000 := by omega
    obtain ⟨k₁,k₂⟩ := mid.output (by omega) (by omega) x c q₁ (trace_min b v) g h (by omega)
    exact ⟨k₁,k₂.grow one big (by omega)⟩
  have s : TwoTraces J X := by
    refine ⟨b₁.trans (by norm_num),?_⟩
    rw [bias,map_pow] at b₂
    exact b₂.trans (by norm_num)
  obtain ⟨Y,z,u₁,u₂⟩ := p (l+1) (by omega) (by omega) X x s (min k 4000000)
    (by omega) (trace_min b v)
  have q₂ : min k 4000000+min k 4000000+1000 ≤ 40000000 := by clear * - k; omega
  have q₃ : (min k 4000000+min k 4000000+1000)+(min k 4000000+min k 4000000+1000)+1001
      ≤ 17686100+m := y
  exact peak.output (l:=l+2) (m:=m) (by omega) (by omega) z u₁ q₂ u₂ g h q₃

end

section
open Sketch
variable {o : ℕ}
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

def LateBound (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q : ℕ) :=
  ∀ X ∈ normalRange D T q (heightN t 20000*n), LightAt X t 12960000 →
    ¬ invPower t 15121000 ≤ |tau (P.starProjection*op X)|

theorem late_bound [Nontrivial E]
    (a : LateAdvance D T J P t n q 12960000 17686100)
    (b : LateAdvance D T J P t n q 8000000 10818400)
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (high : t^70479000 < finrank ℝ E) : LateBound D T P t n q := by
  intro X x l raw
  have first := a.output (m:=13600000) (by decide) (by decide)
    x l (by decide : 15121000 ≤ 40000000) raw (by decide) (by decide) (by decide)
  have step {l k m : ℕ} (u : Signal D T J P t n q l k 6480000)
      (r : 3 ≤ l) (z : l ≤ 120000) (d : LateImproves k m 6480000 17686100) :=
    (u.balance h s v big g base one high r (by omega) (by decide)).late_next
      a a b p one big r z d
  have k₁ := step first.2 (by decide) (by decide)
    (by unfold LateImproves; decide : LateImproves 13600000 10500000 6480000 17686100)
  have k₂ := step k₁.2 (by decide) (by decide)
    (by unfold LateImproves; decide : LateImproves 10500000 4300000 6480000 17686100)
  have k₃ := step k₂.2 (by decide) (by decide)
    (by unfold LateImproves; decide : LateImproves 4300000 0 6480000 17686100)
  exact (by decide : ¬4 ≤ 0) k₃.1

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
