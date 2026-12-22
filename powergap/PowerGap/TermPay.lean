/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermTransfer

/-! The numerical inputs to each transfer. -/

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
set_option exponentiation.threshold 90000000
variable [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq J]
  {v D R z B : ℕ}
variable {u : ℕ}
set_option exponentiation.threshold 90000000

def TermPayment (u B a q : ℕ) : Prop :=
  q ≤ u^3000001 ∧ ∃ v D R p m : ℕ, 0 < R ∧ R ≤ 3000001 ∧ D < R+844003 ∧
    m ≤ v^D ∧ (∀ x ≥ v, CoveredProducts p m (2^(m*x^R)) (fineBits m v R x)) ∧
    u^3 ≤ v ∧ 0 < p ∧ p ≤ 2^(u^843000) ∧ a ≤ m ∧ m*(2*v^R)*q ≤ B

theorem TermPayment.transfer
    (price : TermPayment u B n c.card)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^14350000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^843030)) (invPower (u^18000000) 5) (wordEps (u^843018)))
    (pay : FineCells (C^(2^(u^843018))) (wordEps (101*u^843000)) (invPower (u^18000000) 5) (2^(u^3*B)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5)) (many : 2^(u^3*B) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ n)
    (rich : u*u^3000001 ≤ B) :
    ∃ W ⊆ nearby P c C (2^(u^843030)) (wordEps (u^843048)),
      UDSeparated W (invPower (u^18000000) 5) ∧ 2^B ≤ W.card := by
  obtain ⟨blocks,v,D,R,p,m,rp,rmax,start,allow,ind,reach,pp,cost,a,b⟩ := price
  obtain ⟨W,l,f,e,s⟩ := terminal_transfer act sub one sym big lo hi dim gap pay inside sep
    many norm rp rmax start allow ind (fun i j => (dims i j).trans a) blocks reach pp cost rich b
  exact ⟨W,fun _ x => mem_filter.mpr ⟨l x,e _ x⟩,f,s⟩

theorem TermPayment.mono (h : TermPayment u B n q)
    (fine : B ≤ z) (small : m ≤ n) (count : r ≤ q) : TermPayment u z m r := by
  obtain ⟨blocks,v,D,R,p,l,g,s,t,a,b,c,d,e,f,w⟩ := h
  exact ⟨count.trans blocks,v,D,R,p,l,g,s,t,a,b,c,d,e,small.trans f,
    (Nat.mul_le_mul_left _ count).trans (w.trans fine)⟩

end Sketch
end BGT.Gap.Power.Rotations
