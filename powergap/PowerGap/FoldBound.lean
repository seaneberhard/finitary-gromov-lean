/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldHalt

/-! Covering a direct sum with the frozen summands already quiet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace ShortProbes
open Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

variable [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq J]
  {v D R z B w y u g Base W₀ : ℕ} {centers : Finset (E →L[ℝ] E)}

theorem direct_quiet (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ 2^t)
    (dim : finrank ℝ E ≤ n)
    (ks : 1 ≤ q) (slots : 1+B*q ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^q)
    (kn : q ≤ n) (words : m^g ≤ n^6) (enough : (t^3*2^h+3)*(finrank ℝ E)^2 < B^g)
    (steps : 2*(separationIndex g+1) ≤ t) (wp : 1 ≤ w) (wn : 2^h*w ≤ n)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (cover : ∀ U ∈ C^((l+l)*2^(t^16*(2^h*w))), ∃ Z ∈ centers,
      ‖op U - Z‖ ≤ ((2:ℝ)^(t^16*(2^h*w)))⁻¹)
    (size : centers.card ≤ 2^(y*(2^h*w))) (rad : 2*invPower n (100*2^h) ≤ ε)
    (clock : 2^u = t^10) (fits : (t^12+3)*(finrank ℝ E)^2 < B^g)
    (fine : k+t^7 ≤ 2^(t^2)) (cells : cellCost (finrank ℝ E) t y g m h ≤ Base)
    (inside : S ⊆ C) (sep : UDSeparated S (invPower n 300))
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (wp₀ : 0 < W₀) (len : W₀^r ≤ l) (endpt : (n^60)^3 < (v/2)^r*Base)
    (products : wordRate t^z*p*c.card ≤ W₀) (reach : 2*wordRate t^z ≤ W₀)
    (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ) (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (fineBits boundDim v R u))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*moveCost (finrank ℝ E) t y g m u ≤ Base)
    (faithful : ∀ U ∈ H, Motion P (b ∪ c) U (((2:ℝ)^k)⁻¹) → ud U 1 ≤ ((2:ℝ)^k)⁻¹)
    (precision : ((2:ℝ)^k)⁻¹+((2:ℝ)^k)⁻¹ ≤ invPower n 300)
    (hold : ∀ X ∈ C^l, Motion P b X (1/2000))
    (payoff : (boundDim*(2*v^R)*c.card+moveCost (finrank ℝ E) t y g m u)*cardRate t^z < Base) :
    S.card < 2^Base := by
  by_contra! large
  obtain ⟨T,d,t₁,t₂,last⟩ := joint_cover act sub big lo hi dim ks slots width gain kn
    words enough steps wp wn one sym cover size rad clock fits fine cells inside sep large
    norm pos non room wp₀ len endpt products reach slack small allow ind dims prec pr start
    first vg wage rich
  have pl : 1 ≤ 2^h*w := wp.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have shift : MoveAt C P l t k (invPower n 300) (moveCost (finrank ℝ E) t y g m u) :=
    move_from_cover act sub big lo hi dim fine ks slots width gain kn words fits
      steps clock pl wn one sym cover size
  have smallT := halt sub faithful precision shift hold d t₁ t₂
  have a := last.trans (Nat.pow_le_pow_left smallT (cardRate t^z))
  rw [← pow_mul] at a
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) payoff).not_ge a

end ShortProbes
end BGT.Gap.Power.Rotations
