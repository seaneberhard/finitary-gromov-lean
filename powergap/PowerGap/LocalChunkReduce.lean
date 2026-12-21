/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkDescend
public import PowerGap.LocalChunkLocalize

/-! One reduction of the simultaneous coarse covering costs. The number of marked blocks is charged to full products once. -/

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
  {L d B : ℕ}

theorem reduce_cover (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13900000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (time : (m+m)*(2^(t^8)+2^(t^8)) ≤ l)
    (ne : S.Nonempty) (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (cover : ∀ i ∈ c, Shadow P i S (1/2000) (2^M))
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ A ⊆ C^(q*c.card), UDSeparated A ε → A.card ≤ 2^B)
    (len : (m+m)*2^(t^8)*p ≤ q) (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ)
    (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000) (ih : CoveredProducts p d (2^L) N)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ d)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹) :
    ∃ T ⊆ C^((m+m)*2^(t^8)), UDSeparated T (invPower n 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^L)) ∧ ∃ j : ℕ, N*j ≤ B ∧
      S.card ≤ 2^(M*j)*(T.card^(t^4)*2^(t^16*finrank ℝ E)) := by
  obtain ⟨b,h,u,w⟩ := mark_price act sub one norm pos non room bound (2^N)
  obtain ⟨A,x,y⟩ := cluster_many (b := b) ne (fun _ v => cover _ (h v))
  obtain ⟨T,j,v,s⟩ := cluster_transfer act sub one sym big lo hi dim sm fine gap time
    x.2.1 (x.1.trans inside) (fun _ a _ b e => sep _ (x.1 a) _ (x.1 b) e) y
  refine ⟨T,j.trans (filter_subset _ _),v,chunk_descend act sub one sym j (by positivity)
    len slack small ih dims prec (Nat.one_le_pow _ _ (by decide)) w,b.card,?_,?_⟩
  · rw [← pow_mul] at u
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u
  rw [pow_mul]
  exact x.2.2.trans (Nat.mul_le_mul_left _ s)

end Sketch
end BGT.Gap.Power.Rotations
