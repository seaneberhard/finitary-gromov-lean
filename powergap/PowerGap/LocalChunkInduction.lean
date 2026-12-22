/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalPrior
public import PowerGap.LocalChunkFit
public import PowerGap.KernelUnion

/-! Packing on small summands followed by a balanced tree of approximate kernels. -/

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

/-- A local packing scale for up to u^b projections, each of
dimension at most 2u^r. The precision and the payment are separate requirements. -/
def LocalPayment (u r b B : ℕ) :=
  3000013 ≤ B ∧ b ≤ 3000001 ∧
  ∃ v p D R : ℕ, 0 < R ∧ R ≤ 3000001 ∧ D < R+1422003 ∧
    u ≤ v^2 ∧ 0 < p ∧ p ≤ 2^(u^851700) ∧ 2*u^r ≤ v^D ∧
    (∀ x ≥ v, CoveredProducts p (2*u^r) (2^(2*u^r*x^R)) (fineBits (2*u^r) v R x)) ∧
    (2*u^r*(2*v^R)+u^3000009)*u < u^B

theorem make_payment {b₁ B₁ x : ℕ}
    (big : 6000001 ≤ u) (sz : 3000013 ≤ B₁) (ct : b₁ ≤ 3000001)
    (pr : 0 < R) (top : R ≤ 3000001) (depth : D < R+1422003)
    (base : u ≤ v^2) (pp : 0 < p) (words : p ≤ 2^(u^851700)) (fit : 2*u^r ≤ v^D)
    (ind : ∀ y ≥ v, CoveredProducts p (2*u^r) (2^(2*u^r*y^R)) (fineBits (2*u^r) v R y))
    (cost : v^R ≤ u^x) (budget : r+x+3 ≤ B₁) :
    LocalPayment u r b₁ B₁ := by
  refine ⟨by omega,ct,v,p,D,R,pr,top,depth,base,pp,words,fit,ind,?_⟩
  have up : 1 < u := by omega
  have a := Nat.mul_le_mul_left (u^r) cost
  rw [← pow_add] at a
  have z := a.trans (Nat.pow_le_pow_right up.le (by omega : r+x ≤ B₁-3))
  have h := Nat.pow_le_pow_right up.le (by omega : 3000009 ≤ B₁-3)
  have y : 2*u^r*(2*v^R)+u^3000009 ≤ u^(B₁-2) := by
    have w := Nat.mul_le_mul_right (u^(B₁-3)) (by omega : 5 ≤ u)
    rw [← pow_succ',show B₁-3+1=B₁-2 by omega] at w
    rw [show 2*u^r*(2*v^R)=4*(u^r*v^R) by ring]
    omega
  refine (Nat.mul_le_mul_right u y).trans_lt ?_
  rw [← pow_succ]
  exact Nat.pow_lt_pow_right up (by omega)

set_option maxHeartbeats 900000 in
theorem chunk_induction (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (big : 2^k ≤ u) (size : 2^64 ≤ k)
    {b₁ r₁ B₁ : ℕ} (prior : LocalPayment u r₁ b₁ B₁)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^851900)) (invPower (u^3000001) 5) (wordEps (u^851900)))
    (pay : FineCells (C^(2^(u^851900))) (wordEps (101*u^851700))
      (invPower (u^3000001) 5) (2^(u^(B₁))))
    (sparse : SparseWords C (2^(u^851900)) (invPower (u^3000001) 5) (2^(u^3000004)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^3000001) 5))
    (many : 2^(u^(B₁)) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ 2*u^(r₁))
    (blocks : c.card ≤ u^(b₁)) :
    ∃ A ⊆ C^(2^(u^851900)), UDSeparated A (invPower (u^3000001) 5) ∧
      Cluster P c A (1/2000+1/2000) ∧ 2^(u^3000004) < A.card := by
  obtain ⟨t,s,g,h⟩ := choose_local_log big size
  obtain ⟨sz,ct,v,p,D,R,rp,rt,dep,base,pp,lw,fit,ind,spend⟩ := prior
  have up : 0 < u := lt_of_lt_of_le (by positivity) big
  have pr : u*u^3000001 ≤ u^B₁ := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right up (by omega)
  obtain ⟨_,_,ep,win,acc,tm,_⟩ := local_inputs s g h
  have ub : 2 ≤ u := (by omega : 2 ≤ t).trans
    ((Nat.le_self_pow (by decide : (14350000:ℕ) ≠ 0) t).trans g)
  have len : u^851875 ≤ u^851900 := Nat.pow_le_pow_right up (by decide)
  have subw : C^(2^(u^851875)) ⊆ C^(2^(u^851900)) :=
    pow_subset_pow_right one (Nat.pow_le_pow_right (by decide) len)
  have cg : CentralGap C (2^(u^851875)) (invPower (u^3000001) 5) (wordEps (u^851875)) :=
    fun X x z Y y => (gap X (subw x) z Y (subw y)).trans (wordEps_mono len)
  have fc : FineCells (C^(2^(u^851875))) (wordEps (101*u^851700))
      (invPower (u^3000001) 5) (2^(u^B₁)) := fun A a => pay A (a.trans subw)
  have ok := blocks.trans (Nat.pow_le_pow_right up ct)
  obtain ⟨W,z,a₁,q,j⟩ := all_small_chunks act sub one sym s g h dim cg fc inside sep many
    norm rp rt dep fit ind dims ok base pp lw pr
  have time : 2^(u^851875+u^851875) ≤ 2^(u^851900) := by
    apply Nat.pow_le_pow_right (by decide)
    rw [← two_mul]
    refine (Nat.mul_le_mul_right _ ub).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right up (by decide)
  exact kernel_union act sub one sym s g h dim (wordEps_mono (tm.trans len)) acc gap time
    ep win sparse inside sep
    ((Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right up (by omega : 3000010 ≤ B₁))).trans many)
    z a₁ ok q j spend

end Sketch
end BGT.Gap.Power.Rotations
