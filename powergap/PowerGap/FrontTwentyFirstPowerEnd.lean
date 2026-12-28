/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentyFirstPowerLight

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentyFirst

/-! The alternatives after power balancing on the chosen summand. -/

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

open Sketch.Spectrum

def PowerOptions (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q l k o : ℕ) : Prop :=
  ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), invPower t k ≤ |tau (P.starProjection*op Y)| ∧
    (LightAt Y t (o+o) ∨ (invPower t o ≤ |tau (P.starProjection*op Y)| ∧
      LightAt Y t 9700000) ∨ (invPower t 4850000 ≤ |tau (P.starProjection*op Y)| ∧
        bias J Y ≤ 1/100 ∧ bias J (Y^2) ≤ 1/100))

theorem Signal.balance [Nontrivial E] (w : Signal D T J P t n q l k o)
    (h : HighLaw D T J t n q) (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (high : t^69219000 < finrank ℝ E) (lo : 3 ≤ l) (hi : l ≤ 140000) (valid : 4850000 ≤ o ∧ o ≤ 9763000) :
    PowerOptions D T J P t n q l k o := by
  obtain ⟨X,x,r,a⟩ := w
  have p : 0 < orderTime t o := pow_pos (pow_pos (by omega : 0 < t) _) _
  have c {r : ℕ} (le : r ≤ orderTime t o) := h.step s big valid one x lo hi le
  rcases power_choice big valid base r (c (r:=1) p) P with small|⟨i,b⟩
  · refine ⟨X,range_le one (Nat.mul_le_mul_right n (height_le big (by omega : l ≤ l+1))) x,
      a,Or.inl ?_⟩
    have f := shifted_light big g v.trace high (by omega : (o+o) ≤ 69219000) small
    rwa [pow_one] at f
  obtain ⟨d,e,f,m⟩ := b.strengths big r
  rw [strength,pow_one] at d
  have ip : i ≤ orderTime t o := b.2.1
  refine ⟨X^i,power_inside big valid one x lo ip,a.trans d,Or.inr ?_⟩
  rcases le_total (strength P X i) (invPower t 4850000) with y|y
  · exact Or.inl ⟨e,shifted_light big g v.trace high (by decide) (b.sum big valid base (c ip) y)⟩
  exact Or.inr ⟨y,f,m⟩

end

/-! The trace and spread assertion needed in the remaining range. -/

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

def SpreadStep (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q : ℕ) : Prop :=
  ∀ l, 3 ≤ l → l ≤ 180000 → ∀ X ∈ normalRange D T q (heightN t l*n), TwoTraces J X →
    ∀ k ≤ 4850000, invPower t k ≤ |tau (P.starProjection*op X)| →
    ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), LightAt Y t 11440000 ∧
      invPower t (k+k+1000) ≤ |tau (P.starProjection*op Y)|

theorem Signal.grow (h : Signal D T J P t n q l k o) (one : 1 ∈ D)
    (big : 120000000 ≤ t) (m : l ≤ j) : Signal D T J P t n q j k o := by
  obtain ⟨X,x,w,v⟩ := h
  exact ⟨X,range_le one (Nat.mul_le_mul_right n (height_le big m)) x,w,v⟩

theorem Advance.output (h : Advance D T J P t n q j w)
    (r : 3 ≤ l) (h₁ : l ≤ 130000) (x : X ∈ normalRange D T q (heightN t l*n))
    (a : LightAt X t j) (k₁ : k ≤ 40000000)
    (u : invPower t k ≤ |tau (P.starProjection*op X)|)
    (lo : m = 0 ∨ 4 ≤ m) (hi : m ≤ 15736573) (d : k+k+1001 ≤ w+m) :
    4 ≤ m ∧ Signal D T J P t n q (l+2) m 5720000 := by
  obtain ⟨b,f⟩ := h l r h₁ X x a k k₁ u
  have g := f (m-4) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 4 ≤ m)] at g
  exact ⟨by omega,g⟩

theorem trace_min {k j t : ℕ} {x : ℝ} (u : invPower t k ≤ x)
    (v : invPower t j ≤ x) : invPower t (min k j) ≤ x := by
  rcases le_total k j with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

end

/-! A deterministic bound for the next trace in every branch. -/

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

def Improves (k m o w : ℕ) : Prop :=
  (m = 0 ∨ 4 ≤ m) ∧ m ≤ 15736573 ∧ k ≤ 40000000 ∧
  k+k+1001 ≤ w+m ∧ 2*min k o+1001 ≤ 13107700+m ∧
  (min k 4850000+min k 4850000+1000)+(min k 4850000+min k 4850000+1000)+1001 ≤ 15540900+m

theorem PowerOptions.next (u : PowerOptions D T J P t n q l k o)
    (adv : Advance D T J P t n q (o+o) w)
    (long : Advance D T J P t n q 11440000 15540900)
    (mid : Advance D T J P t n q 9700000 13107700) (p : SpreadStep D T J P t n q)
    (one : 1 ∈ D) (big : 120000000 ≤ t)
    (lo : 3 ≤ l) (hi : l ≤ 120000) (r : Improves k m o w) :
    4 ≤ m ∧ Signal D T J P t n q (l+4) m 5720000 := by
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
  obtain ⟨Y,z,u₁,u₂⟩ := p (l+1) (by omega) (by omega) X x s (min k 4850000)
    (by omega) (trace_min b v)
  have q₂ : min k 4850000+min k 4850000+1000 ≤ 40000000 := by clear * - k; omega
  have q₃ : (min k 4850000+min k 4850000+1000)+(min k 4850000+min k 4850000+1000)+1001
      ≤ 15540900+m := y
  exact long.output (l:=l+2) (m:=m) (by omega) (by omega) z u₁ q₂ u₂ g h q₃

end

/-! Termination of the iteration, conditional on the two remaining matrix implications. -/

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

theorem Selection.forbid [Nontrivial E] (a : Selection D T J P t n q)
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (high : t^69219000 < finrank ℝ E) : False := by
  have first := (a.1.balance h s v big g base one high (by decide) (by decide)
    (by decide)).next a.2.1 a.2.2.1 a.2.2.2 p one big (by decide) (by decide)
      (by unfold Improves; decide : Improves 21073105 15457300 9763000 26690500)
  have step {l k m : ℕ} (x : Signal D T J P t n q l k 5720000)
      (r : 3 ≤ l) (u : l ≤ 120000) (d : Improves k m 5720000 15540900) :=
    (x.balance h s v big g base one high r (by omega) (by decide)).next
      a.2.2.1 a.2.2.1 a.2.2.2 p one big r u d
  have k1 := step first.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 15457300 15375300 5720000 15540900)
  have k2 := step k1.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 15375300 15211300 5720000 15540900)
  have k3 := step k2.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 15211300 14883300 5720000 15540900)
  have k4 := step k3.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 14883300 14227300 5720000 15540900)
  have k5 := step k4.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 14227300 12915300 5720000 15540900)
  have k6 := step k5.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 12915300 10291300 5720000 15540900)
  have k7 := step k6.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 10291300 5043300 5720000 15540900)
  have k8 := step k7.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 5043300 3862700 5720000 15540900)
  have x := step k8.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 3862700 0 5720000 15540900)
  exact (by decide : ¬4 ≤ 0) x.1

end

end TwentyFirst
end Front
end BGT.Gap.Power.Rotations
