/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGaugeStep

/-! Numerical input to the finite counting theorem on an orthogonal direct sum. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}


structure BandPlan (d n : ℕ) where
  a : ℝ
  b : ℝ
  c : ℝ
  η : ℝ
  t : ℕ
  k : ℕ
  j : ℕ
  l : ℕ
  e : ℕ
  J : ℕ
  h : ℕ
  z : ℕ
  N : ℕ
  p : ℕ
  u : ℕ
  w : ℕ
  v : ℕ
  H : ℕ → ℕ
  K : ℕ → ℕ
  q : ℕ → ℕ
  hc : 0 < c
  ha : 0 ≤ a
  hb : 0 ≤ b
  small : 2*(b+2*a) < c^2
  many : 2 < (t:ℝ)*c^2
  budget : (d:ℝ) ≤ k*a
  jk : 0 < j
  scale : (k:ℝ) ≤ (j:ℝ)^2*c
  dyadic : l = 2^e
  dim : (d:ℝ)^2 ≤ 2^l
  enough : 128*(l:ℝ)^2 ≤ J*b^2
  eta : 0 ≤ η
  pos : 0 < J
  blocks : d ≤ 2^h
  fit : t*(1+4*(h+z)) ≤ N
  precision : (4^N*(2*η))^2 ≤ b/2
  depth : (2*Phases.pulse z)^2 ≤ c
  hp : 0 < p
  hw : 0 < w
  grid : (d:ℝ) ≤ (w:ℝ)^2 * (27*c)
  last : 2^(v*4)*(8*w+1)^(d^2) < 2^(q u)
  cost : ∀ i < u, 2*(2^(v*4)*(8*(k+1)*j+1)^k) < 2^(H i)
  price : ∀ i < u, K i ≤ H i
  saving : ∀ i < u, (2*J)^(2*t)*H i ≤ q i
  fine : η ≤ ((p:ℝ)^100)⁻¹
  step : ∀ i < u, CoveredProducts p n (2^(K i)) (q (i+1))

def BandPlan.span {d n : ℕ} (B : BandPlan d n) := (4^B.N*B.p)^B.u

theorem BandPlan.miss {d n r : ℕ} (B : BandPlan d n) (h : (r:ℝ) ≤ B.c*d) :
    (2*Phases.pulse B.z)^2*d + 4*r ≤ (27*B.c)*d := by
  linarith only [h,mul_le_mul_of_nonneg_right B.depth (Nat.cast_nonneg (α:=ℝ) d),
    Nat.cast_nonneg (α:=ℝ) r]

end Front
end BGT.Gap.Power.Rotations
