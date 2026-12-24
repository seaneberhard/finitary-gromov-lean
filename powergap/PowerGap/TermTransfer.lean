/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermChunks
public import PowerGap.TermPrice
public import PowerGap.TermTicks

/-! A simultaneous record and transfer on a family of spectral summands. -/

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

set_option maxHeartbeats 600000 in
theorem terminal_transfer (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^14900000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^765610)) (invPower (u^18000000) 5) (wordEps (u^765598)))
    (pay : FineCells (C^(2^(u^765598))) (wordEps (101*u^765580)) (invPower (u^18000000) 5) (2^(u^3*B)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5)) (many : 2^(u^3*B) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (rp : 0 < R) (rmax : R ≤ 3000001) (start : D < R+765760)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ x ≥ v, CoveredProducts p boundDim (2^(boundDim*x^R)) (fineBits boundDim v R x))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (blocks : c.card ≤ u^3000001)
    (reach : u^3 ≤ v) (pp : 0 < p) (cost : p ≤ 2^(u^765580)) 
    (rich : u*u^3000001 ≤ B) (price : boundDim*(2*v^R)*c.card ≤ B) :
    ∃ W ⊆ C^(2^(u^765610)), UDSeparated W (invPower (u^18000000) 5) ∧
      (∀ X ∈ W, Motion P c X (wordEps (u^765628))) ∧ 2^B ≤ W.card := by
  have tp : 0 < t := by omega
  have tu := (Nat.le_self_pow (by decide : (14900000:ℕ) ≠ 0) t).trans lo
  have up : 4 ≤ u := by omega
  have uu : 0 < u := by omega
  have bp : 0 < B := (by positivity : 0 < u*u^3000001).trans_le rich
  have limit : 2^(u^765598) ≤ (2:ℕ)^(u^765610) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right uu (by decide))
  have g : CentralGap C (2^(u^765598)) (invPower (u^18000000) 5) (wordEps (u^765598)) :=
    fun _ x h _ y => gap _ (pow_subset_pow_right one limit x) h _ (pow_subset_pow_right one limit y)
  obtain ⟨A,s,f,h,r⟩ := terminal_chunks act sub one sym big lo hi dim g pay inside sep many
    norm rp rmax (by omega) allow ind dims blocks reach pp cost
    (rich.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have an : A.Nonempty := by
    apply card_pos.mp
    by_contra! no
    rw [show A.card = 0 by omega,zero_pow uu.ne'] at r
    exact (by positivity : 0 < 2^(u^3*B)).not_ge r
  obtain ⟨Y,pY,gY⟩ := cluster_many an h
  obtain ⟨lo',hi',_,_,_,w,_⟩ := terminal_inputs big lo hi
  obtain ⟨fine,time⟩ := terminal_long big lo hi
  obtain ⟨W,l,v',b'⟩ := cluster_transfer act sub one sym big lo' hi'
    (dim.trans (Nat.pow_le_pow_right uu (by decide))) (wordEps_mono w)
    fine gap time pY.2.1 (pY.1.trans s)
    (fun _ x _ y ne => f _ (pY.1 x) _ (pY.1 y) ne) gY
  have time' := (Nat.mul_le_mul_left (2^(u^765598)+2^(u^765598))
    (Nat.le_add_right (2^(t^8)) (2^(t^8)))).trans time
  refine ⟨W,(l.trans (filter_subset _ _)).trans (pow_subset_pow_right one time'),v',
    fun _ x => (mem_filter.mp (l x)).2,?_⟩
  refine terminal_price up bp ((Nat.pow_le_pow_right tp (by decide : 4 ≤ 14900000)).trans lo)
    ?_ price r (pY.2.2.trans_eq (mul_comm _ _)) b'
  exact (Nat.mul_le_mul ((Nat.pow_le_pow_right tp (by decide : 16 ≤ 14900000)).trans lo)
    dim).trans rich

end Sketch
end BGT.Gap.Power.Rotations
