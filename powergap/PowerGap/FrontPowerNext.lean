/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerTransfer

/-! A deterministic bound for the next trace in every branch. -/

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


def Improves (k m : ℕ) : Prop :=
  (m = 0 ∨ 4 ≤ m) ∧ m ≤ 13850001 ∧ k ≤ 40000000 ∧
  k+k+1001 ≤ 17600000+m ∧ 2*min k 6600000+1001 ≤ 7050000+m ∧
  (min k 5750000+min k 5750000+100000)+(min k 5750000+min k 5750000+100000)+1001 ≤ 17600000+m

theorem PowerOptions.next (u : PowerOptions D T J P t n q l k)
    (a : Selection D T J P t n q) (p : SpreadStep D T J P t n q)
    (one : 1 ∈ D) (big : 120000000 ≤ t)
    (lo : 3 ≤ l) (hi : l ≤ 120000) (r : Improves k m) :
    4 ≤ m ∧ Signal D T J P t n q (l+4) m := by
  obtain ⟨X,x,b,c⟩ := u
  obtain ⟨g,h,e,d,f,y⟩ := r
  rcases c with c|⟨v,c⟩|⟨v,b₁,b₂⟩
  · obtain ⟨k₁,k₂⟩ := a.2.1.output (by omega) (by omega) x c e b g h d
    exact ⟨k₁,k₂.grow one big (by omega)⟩
  · have q₁ : min k 6600000 ≤ 40000000 := by omega
    obtain ⟨k₁,k₂⟩ := a.2.2.output (by omega) (by omega) x c q₁ (trace_min b v) g h (by omega)
    exact ⟨k₁,k₂.grow one big (by omega)⟩
  have s : TwoTraces J X := by
    refine ⟨b₁.trans (by norm_num),?_⟩
    rw [bias,map_pow] at b₂
    exact b₂.trans (by norm_num)
  obtain ⟨Y,z,u₁,u₂⟩ := p (l+1) (by omega) (by omega) X x s (min k 5750000)
    (by omega) (trace_min b v)
  have q₂ : min k 5750000+min k 5750000+100000 ≤ 40000000 := by clear * - k; omega
  have q₃ : (min k 5750000+min k 5750000+100000)+(min k 5750000+min k 5750000+100000)+1001
      ≤ 17600000+m := y
  exact a.2.1.output (l:=l+2) (m:=m) (by omega) (by omega) z u₁ q₂ u₂ g h q₃

end Front
end BGT.Gap.Power.Rotations
