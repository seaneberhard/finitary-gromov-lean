/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelScales

/-! A separate large cell and a high precision approximation at each leaf. -/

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


variable {u t L a x y : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

omit [Nontrivial E] [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem shadow_leaf (ne : S.Nonempty) (cv : ∀ i ∈ b, Shadow P i S (1/2000) (2^x))
    (few : b.card ≤ 1) (size : 2^y ≤ S.card^u) (scope : (x+u^3000009)*u < y) :
    ∃ A ⊆ S, A.Nonempty ∧ Cluster P b A (1/2000+1/2000) ∧ 2^(u^3000009) < A.card := by
  obtain ⟨A,s,q⟩ := cluster_many ne cv
  have e : (2^x)^b.card ≤ 2^x := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (show 0 < 2^x by positivity) few)
  exact ⟨A,s.1,s.2.1,q,leaf_cardinality size scope
    (s.2.2.trans (Nat.mul_le_mul_right _ e))⟩

set_option maxHeartbeats 600000 in
theorem gather_leaf (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t)
    (lo : t^14350000 ≤ u) (hi : u ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (sm : δ ≤ wordEps (t^8)) (fine : 104*a+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower (u^3000001) 5) δ)
    (time : (2^L+2^L)*(2^(t^8)+2^(t^8)) ≤ l)
    (ne : S.Nonempty) (yes : S ⊆ C^(2^L)) (sep : UDSeparated S (invPower (u^3000001) 5))
    (cv : ∀ i ∈ b, Shadow P i S (1/2000) (2^x))
    (few : b.card ≤ 1) (size : 2^y ≤ S.card^u) (scope : (x+u^3000009)*u < y) :
    Gather P b C ((2^L+2^L)*2^(t^8)) (wordEps (104*a))
      (invPower (u^3000001) 5) (2^(u^3000007)) := by
  obtain ⟨V,d,v,c,f⟩ := shadow_leaf ne cv few size scope
  have tp : 0 < t := by omega
  have j₀ := (Nat.pow_le_pow_right tp (by decide : 4 ≤ 14350000)).trans lo
  have tu := (Nat.le_self_pow (by decide : 4 ≠ 0) t).trans j₀
  have top := (Nat.pow_le_pow_left hi 3000001).trans
    (Nat.pow_le_pow_right (by positivity) (by decide : 3000001 ≤ 14350000))
  have au := j₀.trans (Nat.le_self_pow (by decide : (3000001:ℕ) ≠ 0) _)
  have cut := (Nat.pow_le_pow_right tp (by decide : 16 ≤ 14350000)).trans lo
  obtain ⟨T,w,p,h⟩ := cluster_transfer act sub one sym big au top dim sm fine gap time
    v (d.trans yes) (fun _ i _ j => sep _ (d i) _ (d j)) c
  refine ⟨T,w,p,?_⟩
  by_contra! e
  exact f.not_ge (h.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _)).trans
    (restore_tree_pay (big.trans tu) j₀ cut dim)))

end Sketch
end BGT.Gap.Power.Rotations
