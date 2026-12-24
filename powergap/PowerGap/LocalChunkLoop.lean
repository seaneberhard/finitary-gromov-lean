/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalRates
public import PowerGap.FineShadow
public import PowerGap.LocalChunkVolume

/-! Across all bit scales the alphabet loses one logarithmic factor per step. The same global product count pays at each step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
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
  {v D R z B : ℕ}

theorem chunk_loop (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^14900000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (time : 2*(m*wordRate t^z) ≤ l)
    (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ A ⊆ C^(q*c.card), UDSeparated A ε → A.card ≤ 2^(v*B))
    (len : m*wordRate t^z*p ≤ q) (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ)
    (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (fineBits boundDim v R u))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*(t^16*n) ≤ B)
    (a : ℕ) (limit : a ≤ z) :
    ∃ T ⊆ C^(m*wordRate t^a), UDSeparated T (invPower n 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^shadowBits boundDim v R (z-a))) ∧
      2^B ≤ T.card^(cardRate t^a) := by
  induction a with
  | zero =>
    rw [pow_zero,mul_one,Nat.sub_zero,pow_zero]
    exact ⟨S,inside,sep,fun _ h => chunk_volume (dims _ h) (shadow_start vg start allow),
      by simpa using many⟩
  | succ a ih =>
    obtain ⟨A,d,e,f,g⟩ := ih (by omega)
    have cp : 0 < cardRate t := by unfold cardRate;positivity
    have wp : 0 < wordRate t := by unfold wordRate;positivity
    have an : A.Nonempty := by
      by_contra! h
      rw [h,card_empty,zero_pow (by positivity)] at g
      exact (by positivity : 0 < 2^B).not_ge g
    let j := z-(a+1)
    have step : z-a = j+1 := by unfold j;omega
    rw [step] at f
    obtain ⟨u,u₀⟩ := find_scale pr first j
    have ml : m*wordRate t^(a+1) ≤ m*wordRate t^z :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right wp limit)
    have tx := (Nat.mul_le_mul_left 2 ml).trans time
    have lx := (Nat.mul_le_mul_right p ml).trans len
    rw [pow_succ,← mul_assoc m,word_rate] at lx
    rw [pow_succ,← mul_assoc m,word_rate,show ∀ r : ℕ, 2*(r*2^(t^8)) =
      r*(2^(t^8)+2^(t^8)) from fun _ => by ring] at tx
    obtain ⟨T,w,y,a₁,i,h,s⟩ := reduce_cover act sub one sym big lo hi dim sm fine gap
      tx an d e f norm pos non room bound lx slack small (ind u u₀.lower) dims prec
    rw [pow_succ,← mul_assoc m,word_rate,pow_succ]
    have wc : 4*cardRate t^a ≤ 4*cardRate t^z :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right cp (by omega))
    refine ⟨T,w,y,fun i h => ?_,next_payment (by omega : 2 ≤ t) g s
      (mark_charge (by omega) (wc.trans wage) (shadow_fine (m:=boundDim) u₀.left) h)
      ((Nat.mul_le_mul wc (Nat.mul_le_mul_left _ dim)).trans rich)⟩
    obtain ⟨V,hv,b⟩ := a₁ i h
    exact ⟨V,hv.trans (Nat.pow_le_pow_right (by decide) (shadow_done boundDim u₀)),b⟩

end Sketch
end BGT.Gap.Power.Rotations
