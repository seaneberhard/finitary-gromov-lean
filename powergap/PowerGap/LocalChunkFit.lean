/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkAll
public import PowerGap.LocalFitAux

/-! Explicit simultaneous packing on small summands. The only smaller-dimensional input is CoveredProducts at the given parameter. -/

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
variable {u : ℕ}
set_option exponentiation.threshold 25000000

theorem all_small_chunks (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^14600000 ≤ u) (hi : u ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^815275)) (invPower (u^3000001) 5) (wordEps (u^815275)))
    (pay : FineCells (C^(2^(u^815275))) (wordEps (101*u^815100)) (invPower (u^3000001) 5) (2^B))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^3000001) 5)) (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (rp : 0 < R) (rmax : R ≤ 3000001) (start : D < R+1450003)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ x ≥ v, CoveredProducts p boundDim (2^(boundDim*x^R)) (fineBits boundDim v R x))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (blocks : c.card ≤ u^3000001)
    (base : u ≤ v^2) (pp : 0 < p) (cost : p ≤ 2^(u^815100)) (rich : u*u^3000001 ≤ B) :
    ∃ T ⊆ C^(2^(u^815275)), UDSeparated T (invPower (u^3000001) 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^(boundDim*(2*v^R)))) ∧ 2^B ≤ T.card^u := by
  have tp : 0 < t := by omega
  have up := (pow_pos tp _).trans_le lo
  have vg : 9900001 ≤ v := by
    by_contra! e
    have a := (Nat.pow_le_pow_left big 3).trans ((Nat.pow_le_pow_right tp
      (by decide : 3 ≤ 14600000)).trans (lo.trans base))
    have h := a.trans (Nat.pow_le_pow_left e.le 2)
    exact (by decide : ¬ (6000001:ℕ)^3 ≤ 9900001^2) h
  obtain ⟨a,b,d,f,h,j,g⟩ := local_inputs big lo hi
  obtain ⟨x,y,q⟩ := local_windows big d b blocks cost f
  obtain ⟨z,r⟩ := local_wage big lo base
  have bx := (Nat.mul_le_mul_left 2 blocks).trans (local_word_count big d b)
  have v₀ : 16 ≤ v := by omega
  have en := local_endpoint v₀ base (lt_of_lt_of_le (by positivity) rich)
  obtain ⟨sl,sm,pr⟩ := wordEps_fit g pp cost
  have w := (Nat.mul_le_mul_right (u^3000001) r).trans rich
  rw [mul_assoc (4*cardRate t^1450003)] at w
  obtain ⟨T,e₁,e₂,e₃,e₄⟩ := all_chunks act sub one sym big a b dim (wordEps_mono j) h
    gap pay inside sep many norm (wordEps_pos _).le (wordEps_pos _).le (wordEps_dbl g bx)
    (by positivity) x en y q sl sm allow ind dims pr rp start (by omega) v₀ z w
  have full : 0 < T.card := by
    by_contra! bad
    have cp : 0 < cardRate t := by unfold cardRate;positivity
    rw [show T.card = 0 by omega,zero_pow (by positivity)] at e₄
    exact (by positivity : 0 < 2^B).not_ge e₄
  refine ⟨T,e₁,e₂,e₃,e₄.trans (Nat.pow_le_pow_right full ?_)⟩
  have lr := (Nat.le_mul_of_pos_right _ (pow_pos tp 16)).trans r
  omega

end Sketch
end BGT.Gap.Power.Rotations
