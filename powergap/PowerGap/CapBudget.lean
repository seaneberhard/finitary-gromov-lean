/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapBroad

/-! The two local charges supplied by the same original cover, using different word lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

open scoped Classical
variable {P J y : ℕ} [FiniteDimensional ℝ E] [Nontrivial E]
    {u : Model E} {d f : Finset u.idx}

variable {Base β γ : ℕ}

def envelope (P t J : ℕ) := (P^4+P^4)*2^(t^16*J)

structure Fees (n t P k l c Base β : ℕ) (ε δ : ℝ) where
  q : ℕ
  m : ℕ
  g : ℕ
  B : ℕ
  h : ℕ
  h₀ : ℕ
  w : ℕ
  w₀ : ℕ
  y : ℕ
  y₀ : ℕ
  big : 6000001 ≤ t
  low : t^4 ≤ n
  hi : n ≤ 2^t
  fineK : k+t^7 ≤ 2^(t^2)
  ks : 1 ≤ q
  slots : 1+B*q ≤ m
  width : m ≤ n
  gain : 32*n^3 ≤ 2^q
  kn : q ≤ n
  words : m^g ≤ n^6
  enough₀ : (t^12+3)*n^2 < B^g
  enough : (t^3*2^h+3)*n^2 < B^g
  steps : 2*(separationIndex g+1) ≤ t
  clock : 2^h₀ = t^10
  wp₀ : 1 ≤ w₀
  wn₀ : w₀ ≤ n
  wp : 1 ≤ w
  wn : 2^h*w ≤ n
  positive : 0 ≤ δ
  len₀ : envelope P t w₀*2 ≤ l
  fit₀ : (envelope P t w₀:ℝ)*(2*δ)+((l:ℝ)^100)⁻¹ ≤ ((2:ℝ)^(t^16*w₀))⁻¹
  len : (P^4*2+P^4*2)*2^(t^16*(2^h*w)) ≤ l
  fit : ((l:ℝ)^100)⁻¹ ≤ ((2:ℝ)^(t^16*(2^h*w)))⁻¹
  short : ((P^4:ℕ):ℝ)*(2*δ) ≤ invPower n 300
  rad : 2*invPower n (100*2^h)+2*(((P^4:ℕ):ℝ)*(2*δ)) ≤ ε
  size₀ : c ≤ y₀*w₀
  size : c ≤ y*(2^h*w)
  cost₀ : moveCost n t y₀ g m h₀ ≤ β
  cost : cellCost n t y g m h ≤ Base

set_option maxHeartbeats 800000 in
theorem Fees.carries (a : Fees n t P k l c Base β ε δ)
    (dim : finrank ℝ E ≤ n) (num : W.card ≤ 2^c)
    (cover : ∀ U ∈ (symmetric G)^l, ∃ Z ∈ W, ‖op U - Z‖ ≤ ((l:ℝ)^100)⁻¹) :
    Carries G P t k n Base β ε δ := by
  intro u C one sub lift
  have pos : 0 ≤ 2*δ := by have := a.positive; positivity
  have nn := a.big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans a.low)
  have sqd := Nat.pow_le_pow_left dim 2
  constructor
  · have env := lift.model_cover pos a.len₀ a.fit₀ cover
    have fee : moveCost (finrank ℝ E) t a.y₀ a.g a.m a.h₀ ≤ β := by
      refine le_trans ?_ a.cost₀
      unfold moveCost
      gcongr
    intro D i r b d e inv j len S f ne inside sep tight
    obtain ⟨T,h,m,p⟩ := moves_from_cover u.actions sub a.big a.low a.hi dim a.fineK a.ks
      a.slots a.width a.gain a.kn a.words ((Nat.mul_le_mul_left _ sqd).trans_lt a.enough₀)
      a.steps a.clock a.wp₀ a.wn₀ one (l:=P^4) (w:=a.w₀) (centers:=W) env
      (num.trans (Nat.pow_le_pow_right (by decide) a.size₀)) b d e inv len ne inside sep tight
    exact ⟨T,h,m,p.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) fee))⟩
  have fee : cellCost (finrank ℝ E) t a.y a.g a.m a.h ≤ Base := by
    refine le_trans ?_ a.cost
    unfold cellCost
    gcongr
  have env : ∀ U ∈ (symmetric G)^((P^4*2+P^4*2)*2^(t^16*(2^a.h*a.w))), ∃ Z ∈ W,
      ‖op U - Z‖ ≤ ((2:ℝ)^(t^16*(2^a.h*a.w)))⁻¹ := by
    intro U u'
    obtain ⟨Z,z,c⟩ := cover U (pow_subset_pow_right (mem_insert_self _ _) a.len u')
    exact ⟨Z,z,c.trans a.fit⟩
  have pp := invPower_pos nn (100*2^a.h)
  apply lift.price_cells pos a.short (by positivity : 0 ≤ 2*invPower n (100*2^a.h)) a.rad
  have p := double_cells a.big a.low a.hi dim a.ks a.slots a.width a.gain a.kn a.words
    ((Nat.mul_le_mul_left _ sqd).trans_lt a.enough) a.steps a.wp a.wn (mem_insert_self _ _)
    (symmetric_inverse G) (l:=P^4*2) env (num.trans (Nat.pow_le_pow_right (by decide) a.size))
    le_rfl
  exact fun S s d X x close => (p S s d X x close).trans (Nat.pow_le_pow_right (by decide) fee)

end Front
end BGT.Gap.Power.Rotations
