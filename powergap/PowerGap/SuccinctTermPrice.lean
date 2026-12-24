/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FineShadow
public import PowerGap.PilotPrelude
public import PowerGap.RankPacking
public import PowerGap.SuccinctAbelianScale
public import PowerGap.SuccinctGramMean
public import PowerGap.SuccinctJetRoom
public import PowerGap.SuccinctKernelUnion
public import PowerGap.SuccinctLocalFitCount
public import PowerGap.SuccinctLocalLadder
public import PowerGap.SuccinctSparseProjection
public import PowerGap.SuccinctSpectralMinor

/-! Packing on small summands followed by a balanced tree of approximate kernels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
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
  ∃ v p D R : ℕ, 0 < R ∧ R ≤ 3000001 ∧ D < R+877003 ∧
    u ≤ v^2 ∧ 0 < p ∧ p ≤ 2^(u^479700) ∧ 2*u^r ≤ v^D ∧
    (∀ x ≥ v, CoveredProducts p (2*u^r) (2^(2*u^r*x^R)) (fineBits (2*u^r) v R x)) ∧
    (2*u^r*(2*v^R)+u^3000009)*u < u^B

theorem make_payment {b₁ B₁ x : ℕ}
    (big : 6000001 ≤ u) (sz : 3000013 ≤ B₁) (ct : b₁ ≤ 3000001)
    (pr : 0 < R) (top : R ≤ 3000001) (depth : D < R+877003)
    (base : u ≤ v^2) (pp : 0 < p) (words : p ≤ 2^(u^479700)) (fit : 2*u^r ≤ v^D)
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
    (gap : CentralGap C (2^(u^479900)) (invPower (u^3000001) 5) (wordEps (u^479900)))
    (pay : FineCells (C^(2^(u^479900))) (wordEps (101*u^479700))
      (invPower (u^3000001) 5) (2^(u^(B₁))))
    (sparse : SparseWords C (2^(u^479900)) (invPower (u^3000001) 5) (2^(u^3000004)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^3000001) 5))
    (many : 2^(u^(B₁)) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ 2*u^(r₁))
    (blocks : c.card ≤ u^(b₁)) :
    ∃ A ⊆ C^(2^(u^479900)), UDSeparated A (invPower (u^3000001) 5) ∧
      Cluster P c A (1/2000+1/2000) ∧ 2^(u^3000004) < A.card := by
  obtain ⟨t,s,g,h⟩ := choose_local_log big size
  obtain ⟨sz,ct,v,p,D,R,rp,rt,dep,base,pp,lw,fit,ind,spend⟩ := prior
  have up : 0 < u := lt_of_lt_of_le (by positivity) big
  have pr : u*u^3000001 ≤ u^B₁ := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right up (by omega)
  obtain ⟨_,_,ep,win,acc,tm,_⟩ := local_inputs s g h
  have ub : 2 ≤ u := (by omega : 2 ≤ t).trans
    ((Nat.le_self_pow (by decide : (13700000:ℕ) ≠ 0) t).trans g)
  have len : u^479875 ≤ u^479900 := Nat.pow_le_pow_right up (by decide)
  have subw : C^(2^(u^479875)) ⊆ C^(2^(u^479900)) :=
    pow_subset_pow_right one (Nat.pow_le_pow_right (by decide) len)
  have cg : CentralGap C (2^(u^479875)) (invPower (u^3000001) 5) (wordEps (u^479875)) :=
    fun X x z Y y => (gap X (subw x) z Y (subw y)).trans (wordEps_mono len)
  have fc : FineCells (C^(2^(u^479875))) (wordEps (101*u^479700))
      (invPower (u^3000001) 5) (2^(u^B₁)) := fun A a => pay A (a.trans subw)
  have ok := blocks.trans (Nat.pow_le_pow_right up ct)
  obtain ⟨W,z,a₁,q,j⟩ := all_small_chunks act sub one sym s g h dim cg fc inside sep many
    norm rp rt dep fit ind dims ok base pp lw pr
  have time : 2^(u^479875+u^479875) ≤ 2^(u^479900) := by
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Applying the smaller-parameter hypothesis on a common plane, with a return map for the resulting cluster. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)] [DecidableEq (Rot P)] [Nontrivial P]
variable {I : Type} {F' : I → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq I]
  {H₀ : Subgroup (Rot P)} {R : ∀ i, Rot P → Rot (F' i)} {c : Finset I}
  {C₀ : Finset (Rot P)} {Q₀ T₀ e i t : ℕ} {σ : ℝ}

set_option exponentiation.threshold 25000000

theorem PlaneBounds.induct
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ
      (invPower (t^3000001) 5) (wordEps (t^479900)))
    (act : Actions H₀ R) (sub : ∀ X ∈ C₀, X ∈ H₀)
    (lift : ∀ X ∈ (addInverses C₀)^(2^(t^479900)),
      ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (big : 2^k ≤ t) (size : 2^64 ≤ k)
    (fund : LocalPayment t (e-h₁) (h₁+4-i) (e+J₁-i)) (dim : finrank ℝ E ≤ t^3000001)
    (precision : wordEps (t^479900) ≤ wordEps (101*t^479700))
    (price : (l+3)*2 ≤ t^(e+J₁-i))
    (b₁ : 500*dR Pᗮ ≤ dR P) (sm : σ ≤ 1/1000)
    (ok : wordEps (t^479900) ≤ invPower (t^3000001) 5)
    (cheap : (l+3)*2+8 ≤ t^3000004)
    (sep : UDSeparated C₀ (invPower (t^3000001) 5))
    (many : 2^(t^(e+J₁-i)) ≤ C₀.card)
    (norm : ∀ j ∈ c, ∀ U ∈ H₀, ∀ V ∈ H₀, ud (R j U) (R j V) ≤ ud U V)
    (dims : ∀ j ∈ c, finrank ℝ (F' j) ≤ 2*t^(e-h₁))
    (blocks : c.card ≤ t^(h₁+4-i)) :
    ∃ A : Finset (Rot P), (∀ X ∈ A, X ∈ H₀) ∧
      (∀ X ∈ A, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ) ∧
      UDSeparated A (invPower (t^3000001) 5) ∧
      Cluster R c A (1/2000+1/2000) ∧ 2^(t^3000004) < A.card := by
  obtain ⟨one,sym,incl⟩ := addInverses_properties C₀
  obtain ⟨gap,pay⟩ := p.restrictions lift precision price
  have h := addInverses_inside sub
  obtain ⟨A,z,y⟩ := chunk_induction act h one sym big size fund
    (P.finrank_le.trans dim) gap pay (p.sparse b₁ sm ok lift cheap) incl sep many norm dims blocks
  exact ⟨A,fun X x => closed_word h (z x),fun X x => lift _ (z x),y⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Combine approximate kernels on the common invariant summands and return a large separated cluster to the original dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot E)] [Nontrivial E]
  {t ℓ : ℕ} {A₀ L : Finset (Rot E)}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot P)] [Nontrivial P] {Q₀ T₀ e i : ℕ}

set_option maxHeartbeats 600000 in
theorem PlaneBounds.no_cluster
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ
      (invPower (t^3000001) 5) (wordEps (t^479900)))
    (f : Spectrum.Selection (angleValues N) g (t^(e-h₁)) c)
    (sub : ∀ X ∈ B₀, X ∈ subspaceGroup (axesIn N c))
    (lift : ∀ X ∈ (addInverses B₀)^(2^(t^479900)),
      ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (big : 2^k ≤ t) (size : 2^64 ≤ k)
    (fund : LocalPayment t (e-h₁) (h₁+4-i) (e+J₁-i)) (dim : finrank ℝ E ≤ t^3000001)
    (precision : wordEps (t^479900) ≤ wordEps (101*t^479700))
    (price : (l+3)*2 ≤ t^(e+J₁-i))
    (sep : UDSeparated B₀ (invPower (t^3000001) 5))
    (blocks : c.card ≤ t^(h₁+4-i))
    (code : 1000000*r ≤ finrank ℝ E) (tiny : σ ≤ 1/1000)
    (fit : 2*σ+1/1000 ≤ 1/2) (ok : wordEps (t^479900) ≤ invPower (t^3000001) 5)
    (test : 4*(dR E*invPower t (ℓ+3)) ≤ (c.card:ℝ)*(t^(e-h₁):ℕ))
    (cheap : 20*finrank ℝ E+(l+3)*2 ≤ t^3000004)
    (room : ℓ+8 < 311577) (rank : t^2122996 ≤ finrank ℝ E)
    (one : 1 ∈ L) (mem : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t ℓ J L) :
    B₀.card < 2^(t^(e+J₁-i)) := by
  by_contra! many
  have dimP : 500*dR Pᗮ ≤ dR P := by
    have z := p.plane.codim
    have x := P.finrank_add_finrank_orthogonal
    unfold dR
    exact_mod_cast (by omega : 500*finrank ℝ Pᗮ ≤ finrank ℝ P)
  have cheap' : (l+3)*2+8 ≤ t^3000004 := by have dp : 0 < finrank ℝ E := finrank_pos; omega
  obtain ⟨A,a,y,v,z,n⟩ := p.induct (actions_inside (axesIn N c)) sub lift big size fund dim precision price dimP tiny ok cheap' sep many (c := univ)
    (fun j _ => action_metric j)
    (fun j _ => (axesIn_rank N j).le.trans (f.dims _ j.property).2) (by
      rw [card_univ,Fintype.card_coe]
      exact blocks)
  have nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) n)
  obtain ⟨B,b,eq,ne,mass,u⟩ := p.return_cluster f fit ok nonempty a y v z
  have hi : invPower t (ℓ+3) ≤ meanScore B := by
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left (test.trans mass)
      (by norm_num : (0:ℝ) < 4)) dR_pos
  have tb : 6000001 ≤ t :=
    (by decide : 6000001 ≤ 2^23).trans
      ((Nat.pow_le_pow_right (by decide) (by omega : 23 ≤ k)).trans big)
  have q := p.concentration room tb rank one mem ctr bad b ne hi u
  rw [eq] at q
  exact n.not_ge (q.trans (Nat.pow_le_pow_right (by decide) cheap))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Dimension and scale inequalities for the inductive conjugacy-cell bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {t e i l d q k Q₀ T₀ : ℕ} {ξ χ ω σ w : ℝ}

set_option exponentiation.threshold 25000000

structure SummandBudget (t e i K₁ h₁ J₁ p₁ d r l q : ℕ) (ε σ ω ξ χ g w : ℝ) : Prop where
  small : ε < 1
  trace : (d:ℝ)*((t^K₁:ℕ)*(2*ε)+(t^K₁:ℕ)*(2*ε)) + (160:ℝ)*r ≤ χ
  trim : ((t^K₁:ℕ):ℝ)*χ^2 ≤ (d:ℝ)^2
  cost : 16*((t^K₁:ℕ):ℝ)^2*w ≤ 1
  cover : 384*d*p₁ < t^(e-h₁)*t^K₁
  pos : 0 < g
  span : (d:ℝ)*g ≤ w
  many : 4*(160*r) + 8*q*t^(e-h₁) ≤ 3*d
  fit : (d:ℝ)^2 * (g⁻¹ * (9*ε)) ≤ ξ
  pinch : q*(2*ξ) ≤ 1/2
  price : 2*ε+4*q*ξ ≤ ω
  nn : 0 ≤ ω
  single : ω ≤ σ
  length : ((2^(t^479900):ℕ):ℝ)*ω ≤ σ
  precision : wordEps (t^479900) ≤ wordEps (101*t^479700)
  labels : (l+3)*2 ≤ t^(e+J₁-i)
  blocks : q ≤ t^(h₁+4-i)
  codim : 1000000*r ≤ d
  tiny : σ ≤ 1/1000
  relax : 2*σ+1/1000 ≤ 1/2
  slack : wordEps (t^479900) ≤ invPower (t^3000001) 5
  test : 4*((d:ℝ)*invPower t (i-3+3)) ≤ (q:ℝ)*(t^(e-h₁):ℕ)
  cheap : 20*d+(l+3)*2 ≤ t^3000004
  room : (i-3)+8 < 311577
  rank : t^2122996 ≤ d
  hi : d ≤ t^3000001

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Separate the dimension bounds from the calculations with tower scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


structure Parameters (t e i d a K₁ h₁ J₁ p₁ z₁ : ℕ) : Prop where
  big : 6000001 ≤ t
  lo : 2122996 ≤ e
  low : t^e ≤ d
  high : d ≤ t^(e+1)
  hi : d ≤ t^3000001
  start : 20 ≤ i
  stop : i ≤ 311557
  span : 2*a+K₁+2 ≤ 2*e
  ranges : i ≤ h₁ ∧ h₁ ≤ K₁ ∧ K₁ ≤ 480000
  mass : 384*d*p₁ < t^(e-h₁)*t^K₁
  reserve : 3000013 ≤ e+J₁-i
  fee : e+J₁-i < e+z₁

theorem step (big : 6000001 ≤ t) (le : k < j) (num : i ≤ 6000001) :
    i*t^k ≤ t^j := by
  refine (Nat.mul_le_mul_right _ (num.trans big)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) le

theorem scaled_polynomial_le_tower (big : 6000001 ≤ t) (l : k ≤ 25000000) (j : ℕ) (large : 3 ≤ j) :
    (↑(t^k:ℕ):ℝ) ≤ tower t j := by
  have tp : 1 ≤ t := by omega
  have room : k ≤ t^2 := by
    exact l.trans ((by decide : 25000000 ≤ (6000001:ℕ)^2).trans (Nat.pow_le_pow_left big 2))
  have b : t^k ≤ (2:ℕ)^(t^j) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ room).trans
      ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right tp large)))
  unfold tower
  exact_mod_cast b

theorem cap (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) ≤ tower t 3 :=
  (Nat.cast_le.mpr dim).trans (scaled_polynomial_le_tower big (by decide) _ (by decide))

theorem pay (big : 6000001 ≤ t) (le : k ≤ 25000000) (num : x ≤ 80000)
    (large : 4 < j) (room : i < j) :
    x*power t k*(tower t j)⁻¹ ≤ (tower t i)⁻¹ :=
  tower_fraction big large room (tower_times big (tower_up big 3 (by decide) num)
    (scaled_polynomial_le_tower big le 3 (by decide)) (by decide) (by decide) (Nat.cast_nonneg _))

theorem unit (big : 6000001 ≤ t) (h : 2 ≤ k) : (tower t k)⁻¹ ≤ 1/80000 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (tower_big big k h)

theorem tower_nat (t k : ℕ) : ((2^(t^k):ℕ):ℝ) = tower t k := by
  rw [tower,Nat.cast_pow,Nat.cast_ofNat]

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Conversion between exponential precision and polynomial separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


def termE (u i : ℕ) := (tower u i)⁻¹

theorem termE_pos (u i : ℕ) : 0 < termE u i := inv_pos.mpr (tower_pos _ _)
theorem termE_mono (big : 6000001 ≤ u) (h : i ≤ j) : termE u j ≤ termE u i :=
  inv_anti₀ (tower_pos _ _) (tower_mono big h)

theorem termE_gain (big : 6000001 ≤ u) (lt : i < j) (high : 2 < j) :
    100*termE u j ≤ termE u i :=
  tower_fraction big high lt (tower_up big _ le_rfl (by norm_num))

theorem termE_power (big : 6000001 ≤ u) (max : k ≤ 120000000) (l : 4 ≤ i) :
    100*termE u i ≤ invPower u k := by
  have room : k ≤ u^2 :=
    max.trans ((by decide : 120000000 ≤ (6000001:ℕ)^2).trans (Nat.pow_le_pow_left big 2))
  have b : (u^k : ℕ) ≤ (2:ℕ)^(u^3) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := u)).le k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ room).trans
      (pow_succ' u 2).symm.le)
  have m : power u k ≤ tower u 3 := by unfold power tower;exact_mod_cast b
  refine (termE_gain big (by omega : 3 < i) (by omega)).trans ?_
  exact inv_anti₀ (power_pos big _) m

theorem terminal_inter (big : 6000001 ≤ u) (hi : 4 ≤ i) (le : i < j)
    (k : ℕ) (max : k ≤ 25000000) :
    100*power u k*termE u j ≤ termE u i :=
  Summand.pay big max (by norm_num) (by omega) le

theorem terminal_metric (u k : ℕ) : invPower (u^k) 5 = invPower u (k*5) := by
  rw [invPower,invPower,power,power,pow_mul]

theorem terminal_count (big : 6000001 ≤ u) (h : d ≤ u^3000001) :
    2*(d:ℝ)*wordEps (u^479592) ≤ invPower (u^18000000) 5 := by
  rw [terminal_metric]
  change 2*(d:ℝ)*termE u 479592 ≤ invPower u 90000000
  have w : (d:ℝ) ≤ power u 3000001 := Nat.cast_le.mpr h
  have v := terminal_inter big (by decide : 4 ≤ 10) (by decide : 10 < 479592)
    3000001 (by decide)
  have z := termE_power big (by decide : 90000000 ≤ 120000000) (by decide : 4 ≤ 10)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num : (2:ℝ) ≤ 100) w (by positivity) (by norm_num))
    (termE_pos _ _).le) ?_
  linarith only [v,z,termE_pos u 10]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Across all bit scales the alphabet loses one logarithmic factor per step. The same global product count pays at each step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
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

theorem chunk_loop_actual (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13700000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (time : 2*(m*wordRate t^z) ≤ l)
    (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ A ⊆ C^(q*c.card), UDSeparated A ε → A.card ≤ 2^(v*B))
    (len : m*wordRate t^z*p ≤ q) (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ)
    (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (fineBits boundDim v R u))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*(t^16*finrank ℝ E) ≤ B)
    (a : ℕ) (limit : a ≤ z) :
    ∃ T ⊆ C^(m*wordRate t^a), UDSeparated T (invPower n 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^shadowBits boundDim v R (z-a))) ∧
      2^B ≤ T.card^(cardRate t^a) := by
  induction a with
  | zero =>
    rw [pow_zero,mul_one,Nat.sub_zero,pow_zero]
    exact ⟨S,inside,sep,fun _ h => chunk_volume (dims _ h) (shadow_start vg start allow),
      by simpa using many⟩
  | succ a ih =>
    obtain ⟨A,d,e,f,g⟩ := ih (by omega)
    have cp : 0 < cardRate t := by unfold cardRate;positivity
    have wp : 0 < wordRate t := by unfold wordRate;positivity
    have an : A.Nonempty := by
      by_contra! h
      rw [h,card_empty,zero_pow (by positivity)] at g
      exact (by positivity : 0 < 2^B).not_ge g
    let j := z-(a+1)
    have step : z-a = j+1 := by unfold j;omega
    rw [step] at f
    obtain ⟨u,u₀⟩ := find_scale pr first j
    have ml : m*wordRate t^(a+1) ≤ m*wordRate t^z :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right wp limit)
    have tx := (Nat.mul_le_mul_left 2 ml).trans time
    have lx := (Nat.mul_le_mul_right p ml).trans len
    rw [pow_succ,← mul_assoc m,word_rate] at lx
    rw [pow_succ,← mul_assoc m,word_rate,show ∀ r : ℕ, 2*(r*2^(t^8)) =
      r*(2^(t^8)+2^(t^8)) from fun _ => by ring] at tx
    obtain ⟨T,w,y,a₁,i,h,s⟩ := reduce_cover act sub one sym big lo hi dim sm fine gap
      tx an d e f norm pos non room bound lx slack small (ind u u₀.lower) dims prec
    rw [pow_succ,← mul_assoc m,word_rate,pow_succ]
    have wc : 4*cardRate t^a ≤ 4*cardRate t^z :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right cp (by omega))
    refine ⟨T,w,y,fun i h => ?_,next_payment (by omega : 2 ≤ t) g s
      (mark_charge (by omega) (wc.trans wage) (shadow_fine (m:=boundDim) u₀.left) h)
      ((Nat.mul_le_mul_right _ wc).trans rich)⟩
    obtain ⟨V,hv,b⟩ := a₁ i h
    exact ⟨V,hv.trans (Nat.pow_le_pow_right (by decide) (shadow_done boundDim u₀)),b⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Uniform local packing theorem on a family of summands. No independent multiplication of projection counts is assumed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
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
    (hi : n ≤ (2^t)^13700000) (dim : finrank ℝ E ≤ n)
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! The local test at a finer polynomial resolution. The cardinality parameter is unchanged. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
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
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 90000000
variable {t i b : ℕ}
set_option exponentiation.threshold 90000000
variable {v u d B L R A : ℕ}

theorem terminal_endpoint (vg : 16 ≤ v) (reach : u^3 ≤ v) (b : 0 < B) :
    (u^18000000)^3 < (v/2)^40000000*B := by
  have z : v ≤ (v/2)^2 := by
    have a : v ≤ 3*(v/2) := by omega
    exact a.trans (by rw [sq];exact Nat.mul_le_mul_right _ (by omega))
  have p := Nat.pow_le_pow_left (reach.trans z) 18000000
  rw [← pow_mul,← pow_mul,mul_comm 3 18000000] at p
  rw [← pow_mul]
  exact lt_of_le_of_lt p ((Nat.pow_lt_pow_right (by omega : 1 < v/2)
    (by decide : 2*18000000 < 40000000)).trans_le (Nat.le_mul_of_pos_right _ b))

theorem terminal_inputs (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t) :
    t^4 ≤ u^18000000 ∧ u^18000000 ≤ (2^t)^13700000 ∧ t^12 ≤ u^479550 ∧
    120000000*u^479550 ≤ u^479568 ∧ 104*u^479550+t^7 ≤ 2^(t^2) ∧
    t^8 ≤ u^479568 ∧ 0 < u^479550 := by
  have tp : 0 < t := by omega
  have up := (pow_pos tp _).trans_le lo
  have weak := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) u).trans hi
  have b : t^12 ≤ u^479550 := (Nat.pow_le_pow_right tp
    (by decide : 12 ≤ 13700000)).trans (lo.trans (Nat.le_self_pow
      (by decide : (479550:ℕ) ≠ 0) u))
  have q : 120000000 ≤ u := (by decide : 120000000 ≤ 6000001^2).trans ((Nat.pow_le_pow_left
    big 2).trans ((Nat.pow_le_pow_right tp (by decide : 2 ≤ 13700000)).trans lo))
  have c : 120000000*u^479550 ≤ u^479568 :=
    (Nat.mul_le_mul_right (u^479550) q).trans ((pow_succ' u 479550).symm.trans_le
      (Nat.pow_le_pow_right up (by decide : 479550+1 ≤ 479568)))
  refine ⟨(Nat.pow_le_pow_right tp (by decide : 4 ≤ 13700000)).trans (lo.trans
      (Nat.le_self_pow (by decide : (18000000:ℕ) ≠ 0) u)),
    ?_, b,c,?_,(Nat.pow_le_pow_right tp (by decide : 8 ≤ 12)).trans (b.trans
      (Nat.pow_le_pow_right up (by decide))),by positivity⟩
  · rw [show 18000000 = 2*9000000 by decide,pow_mul]
    exact (Nat.pow_le_pow_left hi _).trans (Nat.pow_le_pow_right (by positivity) (by decide))
  have w := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 12)).trans b
  refine le_trans (by omega : 104*u^479550+t^7 ≤ u^479568) ((Nat.pow_le_pow_left weak _).trans ?_)
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Simultaneous covers inside the final interval at fine polynomial separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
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

theorem terminal_chunks (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^479568)) (invPower (u^18000000) 5) (wordEps (u^479568)))
    (pay : FineCells (C^(2^(u^479568))) (wordEps (101*u^479550)) (invPower (u^18000000) 5) (2^B))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5)) (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (rp : 0 < R) (rmax : R ≤ 3000001) (start : D < R+877003)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ x ≥ v, CoveredProducts p boundDim (2^(boundDim*x^R)) (fineBits boundDim v R x))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (blocks : c.card ≤ u^3000001)
    (reach : u^3 ≤ v) (pp : 0 < p) (cost : p ≤ 2^(u^479550)) (rich : u*u^3000001 ≤ B) :
    ∃ T ⊆ C^(2^(u^479568)), UDSeparated T (invPower (u^18000000) 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^(boundDim*(2*v^R)))) ∧ 2^B ≤ T.card^u := by
  have tp : 0 < t := by omega
  have up := (pow_pos tp _).trans_le lo
  have base : u ≤ v^2 := ((Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) u).trans reach).trans (Nat.le_self_pow (by decide) _)
  have vg : 9900001 ≤ v := by
    by_contra! e
    have a := (Nat.pow_le_pow_left big 3).trans ((Nat.pow_le_pow_right tp
      (by decide : 3 ≤ 13700000)).trans (lo.trans base))
    have h := a.trans (Nat.pow_le_pow_left e.le 2)
    exact (by decide : ¬ (6000001:ℕ)^3 ≤ 9900001^2) h
  obtain ⟨a,b,d,f,h,j,g⟩ := terminal_inputs big lo hi
  have short := (Nat.pow_le_pow_right up (by decide : 3000001 ≤ 18000000)).trans b
  obtain ⟨x,y,q⟩ := local_windows big d short blocks cost f
  obtain ⟨z,r⟩ := local_wage big lo base
  have bx := (Nat.mul_le_mul_left 2 blocks).trans (local_word_count big d short)
  have v₀ : 16 ≤ v := by omega
  have en := terminal_endpoint v₀ reach (lt_of_lt_of_le (by positivity) rich)
  obtain ⟨sl,sm,pr⟩ := wordEps_fit g pp cost
  have w := (Nat.mul_le_mul_right (u^3000001) r).trans rich
  rw [mul_assoc (4*cardRate t^877003)] at w
  obtain ⟨T,e₁,e₂,e₃,e₄⟩ := all_chunks_actual act sub one sym big a b (dim.trans (Nat.pow_le_pow_right up (by decide))) (wordEps_mono j) h
    gap pay inside sep many norm (wordEps_pos _).le (wordEps_pos _).le (wordEps_dbl g bx)
    (by positivity) x en y q sl sm allow ind dims pr rp start (by omega) v₀ z ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dim)).trans w)
  have full : 0 < T.card := by
    by_contra! bad
    have cp : 0 < cardRate t := by unfold cardRate;positivity
    rw [show T.card = 0 by omega,zero_pow (by positivity)] at e₄
    exact (by positivity : 0 < 2^B).not_ge e₄
  refine ⟨T,e₁,e₂,e₃,e₄.trans (Nat.pow_le_pow_right full ?_)⟩
  have lr := (Nat.le_mul_of_pos_right _ (pow_pos tp 16)).trans r
  omega

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Count the labels retained through a simultaneous cover and transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 90000000
variable {u t d x y z q a b : ℕ}

theorem terminal_price (big : 4 ≤ u) (bp : 0 < b) (tm : t^4 ≤ u)
    (dim : t^16*d ≤ b) (price : a*q ≤ b)
    (init : 2^(u^3*b) ≤ x^u) (coarse : x ≤ y*(2^a)^q)
    (move : y ≤ z^(t^4)*2^(t^16*d)) : 2^b ≤ z := by
  by_contra! h
  have bound := init.trans (Nat.pow_le_pow_left
    (coarse.trans (Nat.mul_le_mul_right _ (move.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left h.le _))))) u)
  rw [← pow_mul,← pow_add,← pow_mul,← pow_add,← pow_mul] at bound
  have first : b*t^4+t^16*d+a*q ≤ (u+2)*b := by
    rw [add_mul,mul_comm u,two_mul]
    have g := Nat.mul_le_mul_left b tm
    omega
  have last : u+2 < u^2 := by nlinarith
  have lim := Nat.mul_lt_mul_of_pos_right (first.trans_lt
    (Nat.mul_lt_mul_of_pos_right last bp)) (show 0 < u by omega)
  rw [mul_right_comm (u^2),← pow_succ] at lim
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lim).not_ge bound

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
