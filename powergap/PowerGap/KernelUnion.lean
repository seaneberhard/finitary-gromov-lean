/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelLeaf
public import PowerGap.KernelPrice

/-! The number of restrictions does not multiply the covering cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
  {w h d M : ℕ}


variable {u t L a x y : ℕ} [Nontrivial E] [DecidableEq J]
set_option exponentiation.threshold 25000000

set_option maxHeartbeats 850000 in
theorem kernel_union (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t)
    (lo : t^13900000 ≤ u) (hi : u ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (sm : δ ≤ wordEps (t^8)) (fine : 104*a+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower (u^3000001) 5) δ)
    (time : 2^(L+L) ≤ l) (p : t^12 ≤ a) (q : 120000000*a ≤ L)
    (sparse : SparseWords C l (invPower (u^3000001) 5) (2^(u^3000004)))
    (inside : A ⊆ C) (sa : UDSeparated A (invPower (u^3000001) 5)) (many : 2^(u^3000010) ≤ A.card)
    (yes : S ⊆ C^(2^L)) (sep : UDSeparated S (invPower (u^3000001) 5))
    (blocks : b.card ≤ u^3000001) (cv : ∀ i ∈ b, Shadow P i S (1/2000) (2^x))
    (size : 2^y ≤ S.card^u) (scope : (x+u^3000009)*u < y) :
    ∃ V ⊆ C^l, UDSeparated V (invPower (u^3000001) 5) ∧
      Cluster P b V (1/2000+1/2000) ∧ 2^(u^3000004) < V.card := by
  have tp : 0 < t := by omega
  have top := (Nat.pow_le_pow_left hi 3000001).trans
    (Nat.pow_le_pow_right (by positivity) (by decide : 3000001 ≤ 13900000))
  have up := (pow_pos tp _).trans_le lo
  have h := kernel_budget one sym big lo hi dim sparse inside sa many
  have ne : S.Nonempty := by
    apply card_pos.mp
    by_contra! small
    rw [show S.card = 0 by omega,zero_pow up.ne'] at size
    exact (by positivity : 0 < 2^y).not_ge size
  have he := local_power_size big top (by decide : 1 ≤ 6130)
  rw [pow_one] at he
  obtain ⟨t₀,t₁⟩ := tree_duration big p q
  have tree := h.tree (b := b) (r := (2^L+2^L)*2^(t^8)) act sub (wordEps_pos (104*a)).le
    (Nat.succ_le_of_lt (by positivity))
    (fun c s short => gather_leaf act sub one sym big lo hi dim sm fine gap (t₀.trans time)
      ne yes sep (fun i v => cv i (s v)) short size scope)
    (blocks.trans he) (t₁.trans time)
  obtain ⟨V,v,k,d⟩ := tree.mono one (Subset.refl _) (t₁.trans time) (tree_accuracy big p)
  refine ⟨V,v.trans (filter_subset _ _),k,?_,
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right up (by decide))) d⟩
  intro i ib X hx Y hy
  exact (ud.tri _ 1 _).trans (add_le_add ((mem_filter.mp (v hx)).2 i ib)
    ((ud.symm _ _).le.trans ((mem_filter.mp (v hy)).2 i ib)))

end Sketch
end BGT.Gap.Power.Rotations
