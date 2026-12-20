/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalPrior
public import PowerGap.LocalRootSize
public import PowerGap.LocalRootCompare
public import PowerGap.LocalChunkFit
public import PowerGap.LocalChunkCap

/-! Application of the conditional smaller-parameter packing input to the selected summands of a large-dimensional cell. -/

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
variable {Q T₀ e a : ℕ}

theorem chunk_induction (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (big : 2^k ≤ u) (size : 2^64 ≤ k) (large : 6000003 ≤ Q)
    (low : Q ≤ T₀) (hi : T₀ ≤ u) (e₀ : 2771800 ≤ e) (a₀ : a ≤ 370000)
    (le : u^e*Q^3000001 ≤ T₀^3000001)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^1163900)) (invPower (u^3000001) 5) (wordEps (u^1163900)))
    (pay : FineCells (C^(2^(u^1163900))) (wordEps (101*u^1163700))
      (invPower (u^3000001) 5) (2^(u^(e+1164000-a))))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^3000001) 5))
    (many : 2^(u^(e+1164000-a)) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (ind : ShorterPacking Q T₀)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ 2*u^(e-1163850))
    (blocks : c.card ≤ u^(1164100-a)) :
    ∃ A ⊆ C^(2^(u^1163900)), UDSeparated A (invPower (u^3000001) 5) ∧
      Cluster P c A (1/2000+1/2000) ∧ 2^(u^3000004) < A.card := by
  obtain ⟨t,s,g,h⟩ := choose_local_log big size
  obtain ⟨v,y,x,d,b,w⟩ := root_bounds large low hi e₀ le
  have up : 0 < u := by omega
  have qp : 0 < Q := by omega
  obtain ⟨f,r⟩ := root_prices up w
  have l : 2*u^(e-1163850) ≤ v^3000001 := (Nat.le_mul_of_pos_right _
    (pow_pos qp 3000001)).trans d
  have pr : u*u^3000001 ≤ u^(e+1164000-a) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right up (by omega)
  obtain ⟨W,z,p,q,j⟩ := all_small_chunks act sub one sym s g h dim gap pay inside sep many
    norm l (fun X Xv => ind v y x X Xv _ (by positivity) d) dims
    (blocks.trans (Nat.pow_le_pow_right up (by omega))) b (by positivity)
    (Nat.pow_le_pow_right (by decide) r) pr
  exact cluster_cap z p q j up (root_final (by omega : 6000001 ≤ u) f blocks a₀ e₀)

end Sketch
end BGT.Gap.Power.Rotations
