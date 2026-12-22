/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkWindow
public import PowerGap.TermLoop

/-! Uniform local packing theorem on a family of summands. No independent multiplication of projection counts is assumed. -/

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

variable {w : ℕ}

theorem all_chunks_actual (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^14350000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (pay : FineCells (C^l) ε (invPower n 5) (2^B))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower n 5)) (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (wp : 0 < w) (len : w^r ≤ l) (endpt : n^3 < (v/2)^r*B)
    (products : wordRate t^z*p*c.card ≤ w) (reach : 2*wordRate t^z ≤ w)
    (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ) (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (fineBits boundDim v R u))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*(t^16*finrank ℝ E) ≤ B) :
    ∃ T ⊆ C^l, UDSeparated T (invPower n 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^(boundDim*(2*v^R)))) ∧
      2^B ≤ T.card^(cardRate t^z) := by
  obtain ⟨m,A,b,ml,g,a,e,y,h⟩ := chunk_window one big lo hi dim vg wp endpt len pay
    inside sep many
  have tx : 2*(m*wordRate t^z) ≤ l := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left m reach).trans ml
  have lx : m*wordRate t^z*p*c.card ≤ m*w := by
    rw [mul_assoc m,mul_assoc m]
    exact Nat.mul_le_mul_left m products
  obtain ⟨T,d,v₀,q,h₀⟩ := chunk_loop_actual act sub one sym big lo hi dim sm fine gap tx
    a e y norm pos non room (fun _ u z => h _ (u.trans (pow_subset_pow_right one lx)) z)
    le_rfl slack small allow ind dims prec pr start first vg wage (rich.trans g) z le_rfl
  simp only [Nat.sub_self,shadowBits,Nat.add_zero] at q
  exact ⟨T,d.trans (pow_subset_pow_right one (by omega)),v₀,q,
    (Nat.pow_le_pow_right (by decide) g).trans h₀⟩

end Sketch
end BGT.Gap.Power.Rotations
