/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermPay
public import PowerGap.PlaneLetters

/-! Successive transfers on two families of summands. -/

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

variable {L : Type} {F'' : L → Type} [DecidableEq L] [∀ i, NormedAddCommGroup (F'' i)]
  [∀ i, InnerProductSpace ℝ (F'' i)] [∀ i, FiniteDimensional ℝ (F'' i)]
  {H' : Subgroup (Rot E)} {R' : ∀ i, Rot E → Rot (F'' i)} {b' : Finset L}

theorem terminal_window (up : 2 ≤ u) :
    2^(u^765610)*2^(u^765610) ≤ (2:ℕ)^(u^765616) ∧
      ((↑(2^(u^765610) : ℕ)):ℝ)*wordEps (u^765628) ≤ wordEps (u^765622) := by
  have d (x y : ℕ) (h : x < y) : u^x+u^x ≤ u^y := by
    rw [← two_mul]
    exact (Nat.mul_le_mul_right _ up).trans ((pow_succ' u x).symm.trans_le
      (Nat.pow_le_pow_right (by omega) h))
  constructor
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (d _ _ (by decide))
  exact wordEps_mul le_rfl ((Nat.add_le_add_right
    (Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 765610 ≤ 765622)) _).trans
      (d _ _ (by decide)))

set_option maxHeartbeats 800000 in
theorem terminal_chain
    (first : TermPayment u B n c.card) (second : TermPayment u B m b'.card)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (act' : Actions H' R') (sub' : ∀ X ∈ C, X ∈ H')
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^14900000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^765616)) (invPower (u^18000000) 5) (wordEps (u^765598)))
    (pay : FineCells (C^(2^(u^765616))) (wordEps (101*u^765580)) (invPower (u^18000000) 5) (2^B))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5))
    (many : 2^(u^3*(u^3*B)) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (norm' : ∀ i ∈ b', ∀ U ∈ H', ∀ V ∈ H', ud (R' i U) (R' i V) ≤ ud U V)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ n)
    (dims' : ∀ i ∈ b', finrank ℝ (F'' i) ≤ m)
    (rich : u*u^3000001 ≤ B) :
    ∃ W ⊆ C^(2^(u^765616)), UDSeparated W (invPower (u^18000000) 5) ∧
      (∀ X ∈ W, Motion P c X (wordEps (u^765622))) ∧
      (∀ X ∈ W, Motion R' b' X (wordEps (u^765622))) ∧ 2^B ≤ W.card := by
  have tu := (Nat.le_self_pow (by decide : (14900000:ℕ) ≠ 0) t).trans lo
  have up : 2 ≤ u := by omega
  have pos : 0 < u := by omega
  have cmp (x y : ℕ) (h : x ≤ y) : (2:ℕ)^(u^x) ≤ 2^(u^y) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right pos h)
  have b₀ : B ≤ u^3*B := Nat.le_mul_of_pos_left _ (by positivity)
  have b₁ := Nat.mul_le_mul_left (u^3) b₀
  have smaller := pow_subset_pow_right one (cmp 765610 765616 (by decide))
  obtain ⟨T₁,h₁,y₁,e₁⟩ := (first.mono b₀ le_rfl le_rfl).transfer act sub one sym
    big lo hi dim (fun _ x h _ y => gap _ (smaller x) h _ (smaller y))
    (fun A a d X x g => (pay A (a.trans (pow_subset_pow_right one
      (cmp _ _ (by decide)))) d X x g).trans (Nat.pow_le_pow_right (by decide) (b₀.trans b₁)))
    inside sep many norm dims (rich.trans b₀)
  have a : symmetric T₁ ⊆ C^(2^(u^765610)) :=
    sym_subset one sym (h₁.trans (filter_subset _ _))
  have st : 1 ∈ symmetric T₁ ∧ (symmetric T₁)⁻¹ = symmetric T₁ ∧ T₁ ⊆ symmetric T₁ :=
    addInverses_properties T₁
  obtain ⟨limit,small⟩ := terminal_window up
  have words : (symmetric T₁)^(2^(u^765610)) ⊆ C^(2^(u^765616)) :=
    fun _ x => pow_subset_pow_right one limit (word_charge a x)
  obtain ⟨W,v,f,r⟩ := second.transfer act' (fun _ x => closed_word sub' (a x))
    st.1 st.2.1 big lo hi dim (gap.words one a limit)
    (fun A l d X x g => (pay A (l.trans ((pow_subset_pow_right st.1
      (cmp 765598 765610 (by decide))).trans words)) d X x g).trans
        (Nat.pow_le_pow_right (by decide) b₀))
    st.2.2 y₁ e₁ norm' dims' rich
  have inside' := v.trans (filter_subset _ _)
  have z := inside'.trans (nearby_powers act sub one sym h₁ (wordEps_pos _).le limit small)
  refine ⟨W,inside'.trans words,f,fun _ x => (mem_filter.mp (z x)).2,fun _ x => ?_,r⟩
  exact (mem_filter.mp (v x)).2.mono
    (wordEps_mono (Nat.pow_le_pow_right pos (by decide)))

end Sketch
end BGT.Gap.Power.Rotations
