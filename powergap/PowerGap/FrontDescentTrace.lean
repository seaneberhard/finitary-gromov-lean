/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDescentBias

/-! Projected trace after one more squaring. -/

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


theorem Shield.strong [Nontrivial E] (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (a : 1/20000 ≤ bias J X)
    (g : SquaresBias 2 (1/10^40) J X Y) :
    invPower t 2 ≤ |tau (P.starProjection*op Y)| := by
  have b : 6000001 ≤ t := by omega
  have u : invPower t 2 ≤ 1/10^15 := by
    have y : (120000000:ℝ) ≤ t := by exact_mod_cast big
    rw [invPower,power,Nat.cast_pow]
    exact (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) y 2)).trans (by norm_num)
  have e := corner_error v.rk (by omega) (op Y)
  rw [axis_orthogonal_op,mul_sub,mul_one,map_sub,tau_comm (op Y)] at e
  have h : |tau (op Y)-tau (P.starProjection*op Y)| ≤ invPower t 2 := by
    refine (e.trans (mul_le_of_le_one_right (by positivity) (norm_op Y))).trans ?_
    rw [← Nat.cast_pow]
    exact invPower_mono b (by decide : 2 ≤ 50000)
  linarith only [u,g.real,(abs_le.mp h).2,pow_le_pow_left₀ (by norm_num) a 2,
    le_abs_self (tau (P.starProjection*op Y))]

theorem SquareStep.high [Nontrivial E] (s : SquareStep D T J t n q)
    (a : TwoGains D T P t n q H) (v : Shield D t n q Q P)
    (p : SpreadStep D T J P t n q) (o : 1 ∈ D) (big : 120000000 ≤ t) :
    HighLaw D T J t n q := by
  intro X x k
  by_contra! bad
  obtain ⟨i,u,Y,y,b,c⟩ := s.descend x k bad.le
  obtain ⟨Z,z,f⟩ := s _ (by omega) (by omega) Y y
  obtain ⟨V,h,g,l⟩ := p _ (by omega) (by omega) Z z (f.second c) 2 (by decide) (v.strong big b f)
  have r := range_le o (Nat.mul_le_mul_right n
    (height_le big (by omega : 150000+i+1+1 ≤ 200000))) h
  exact (a.1.excludes r g (by decide : 2+2+100000 ≤ 40000000) (by decide)).not_ge l

end Front
end BGT.Gap.Power.Rotations
