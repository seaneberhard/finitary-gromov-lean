/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndAbelianScale
public import PowerGap.TightEndLocalChunkCell
public import PowerGap.TightEndLocalFitCount

/-! All alphabet changes and all products used to mark summands fit in one window of words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

set_option exponentiation.threshold 50000000
variable {t i b : ℕ}
set_option exponentiation.threshold 50000000
variable {v u d B L R A : ℕ}

theorem local_word_price (big : 6000001 ≤ t) (high : t^12 ≤ A) :
    wordRate t^905003 ≤ 2^A := by
  unfold wordRate
  rw [← pow_succ',← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have a : t^8+1 ≤ t^9 := by
    have b := Nat.mul_le_mul_left (t^8) (show 2 ≤ t by omega)
    have p := Nat.one_le_pow 8 t (by omega)
    rw [← pow_succ,show 8+1 = (9:ℕ) by rfl] at b
    omega
  refine (Nat.mul_le_mul a (by omega : 905003 ≤ t)).trans ?_
  rw [← pow_succ]
  exact (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 9+1 ≤ 12)).trans high

theorem local_word_count (big : 6000001 ≤ t) (high : t^12 ≤ A)
    (small : n ≤ (2^t)^13700000) :
    2*n ≤ 2^A := by
  have a := local_power_size big small (by decide : 1 ≤ 6130)
  rw [pow_one] at a
  refine (Nat.mul_le_mul_left 2 a).trans ?_
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 3 < 12)).trans_le high

theorem local_windows (big : 6000001 ≤ t) (high : t^12 ≤ A)
    (small : n ≤ (2^t)^13700000) (d : m ≤ n) (cost : p ≤ 2^A) (cap : 120000000*A ≤ L) :
    (2^(3*A))^40000000 ≤ 2^L ∧ wordRate t^905003*p*m ≤ 2^(3*A) ∧
      2*wordRate t^905003 ≤ 2^(3*A) := by
  have a := local_word_price big high
  have g := local_word_count big high small
  constructor
  · rw [← pow_mul,show 3*A*40000000 = 120000000*A by ring]
    exact Nat.pow_le_pow_right (by decide) cap
  constructor
  · refine (Nat.mul_le_mul (Nat.mul_le_mul a cost) (show m ≤ 2^A by omega)).trans_eq ?_
    rw [← pow_add,← pow_add,show A+A+A = 3*A by omega]
  refine (Nat.mul_le_mul_left 2 a).trans ?_
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have x := Nat.one_le_pow 12 t (by omega)
  omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Elementary dyadic comparisons for the four displacement scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}
set_option exponentiation.threshold 25000000
variable {v u d B L R A : ℕ}

def wordEps (A : ℕ) : ℝ := ((2:ℝ)^A)⁻¹

theorem wordEps_pos (A : ℕ) : 0 < wordEps A := by unfold wordEps;positivity

theorem wordEps_mono (le : A ≤ L) : wordEps L ≤ wordEps A := by
  unfold wordEps
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le)

theorem wordEps_mul (w : p ≤ 2^A) (le : A+k ≤ L) :
    (p:ℝ)*wordEps L ≤ wordEps k := by
  rw [wordEps,wordEps,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (2^k) w).trans
    ((pow_add (2:ℕ) A k).symm.trans_le (Nat.pow_le_pow_right (by decide) le))

theorem wordEps_dbl (x : 0 < A) (w : 2*m ≤ 2^A) :
    wordEps (101*A) + 2*(m:ℝ)*wordEps (102*A) ≤ wordEps (100*A) := by
  have a := wordEps_mul w (by omega : A+101*A ≤ 102*A)
  push_cast at a
  refine (add_le_add le_rfl a).trans ?_
  rw [← two_mul]
  exact_mod_cast wordEps_mul (by decide : 2 ≤ (2:ℕ)^1) (by omega : 1+100*A ≤ 101*A)

theorem wordEps_fit (x : 0 < A) (pp : 0 < p) (w : p ≤ 2^A) :
    (p:ℝ)*wordEps (104*A) ≤ wordEps (102*A) ∧ wordEps (104*A) ≤ 1/2000 ∧
      wordEps (100*A) ≤ ((p:ℝ)^100)⁻¹ := by
  refine ⟨wordEps_mul w (by omega),?_,?_⟩
  · exact (wordEps_mono (by omega : 11 ≤ 104*A)).trans (by norm_num [wordEps])
  unfold wordEps
  rw [mul_comm,pow_mul]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast Nat.pow_le_pow_left w 100

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Compare the ambient, logarithmic, word and displacement scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}
set_option exponentiation.threshold 25000000
variable {v u d B L R A : ℕ}

theorem local_inputs (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u ≤ 2^t) :
    t^4 ≤ u^3000001 ∧ u^3000001 ≤ (2^t)^13700000 ∧ t^12 ≤ u^492700 ∧
    120000000*u^492700 ≤ u^492875 ∧ 104*u^492700+t^7 ≤ 2^(t^2) ∧
    t^8 ≤ u^492875 ∧ 0 < u^492700 := by
  have tp : 0 < t := by omega
  have a := (Nat.le_self_pow (by decide : (13700000:ℕ) ≠ 0) t).trans lo
  have up : 0 < u := by omega
  have b : t^12 ≤ u^492700 := (Nat.pow_le_pow_right tp
    (by decide : 12 ≤ 13700000)).trans (lo.trans (Nat.le_self_pow
      (by decide : (492700:ℕ) ≠ 0) u))
  have q : 120000000 ≤ u := (by decide : 120000000 ≤ 6000001^2).trans ((Nat.pow_le_pow_left
    big 2).trans ((Nat.pow_le_pow_right tp (by decide : 2 ≤ 13700000)).trans lo))
  have c : 120000000*u^492700 ≤ u^492875 :=
    (Nat.mul_le_mul_right (u^492700) q).trans ((pow_succ' u 492700).symm.trans_le
      (Nat.pow_le_pow_right up (by decide : 492700+1 ≤ 492875)))
  refine ⟨(Nat.pow_le_pow_right tp (by decide : 4 ≤ 13700000)).trans (lo.trans
      (Nat.le_self_pow (by decide : (3000001:ℕ) ≠ 0) u)),
    (Nat.pow_le_pow_left hi 3000001).trans (Nat.pow_le_pow_right (by positivity) (by decide)),
    b,c,?_,(Nat.pow_le_pow_right tp (by decide : 8 ≤ 12)).trans (b.trans
      (Nat.pow_le_pow_right up (by decide))),by positivity⟩
  have w := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 12)).trans b
  refine le_trans (by omega : 104*u^492700+t^7 ≤ u^492875) ((Nat.pow_le_pow_left hi _).trans ?_)
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Explicit simultaneous packing on small summands. The only smaller-dimensional input is CoveredProducts at the given parameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

theorem all_small_chunks (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^492875)) (invPower (u^3000001) 5) (wordEps (u^492875)))
    (pay : FineCells (C^(2^(u^492875))) (wordEps (101*u^492700)) (invPower (u^3000001) 5) (2^B))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^3000001) 5)) (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (rp : 0 < R) (rmax : R ≤ 3000001) (start : D < R+905003)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ x ≥ v, CoveredProducts p boundDim (2^(boundDim*x^R)) (fineBits boundDim v R x))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (blocks : c.card ≤ u^3000001)
    (base : u ≤ v^2) (pp : 0 < p) (cost : p ≤ 2^(u^492700)) (rich : u*u^3000001 ≤ B) :
    ∃ T ⊆ C^(2^(u^492875)), UDSeparated T (invPower (u^3000001) 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^(boundDim*(2*v^R)))) ∧ 2^B ≤ T.card^u := by
  have tp : 0 < t := by omega
  have up := (pow_pos tp _).trans_le lo
  have vg : 9900001 ≤ v := by
    by_contra! e
    have a := (Nat.pow_le_pow_left big 3).trans ((Nat.pow_le_pow_right tp
      (by decide : 3 ≤ 13700000)).trans (lo.trans base))
    have h := a.trans (Nat.pow_le_pow_left e.le 2)
    exact (by decide : ¬ (6000001:ℕ)^3 ≤ 9900001^2) h
  obtain ⟨a,b,d,f,h,j,g⟩ := local_inputs big lo hi
  obtain ⟨x,y,q⟩ := local_windows big d b blocks cost f
  obtain ⟨z,r⟩ := local_wage big lo base
  have bx := (Nat.mul_le_mul_left 2 blocks).trans (local_word_count big d b)
  have v₀ : 16 ≤ v := by omega
  have en := local_endpoint v₀ base (lt_of_lt_of_le (by positivity) rich)
  obtain ⟨sl,sm,pr⟩ := wordEps_fit g pp cost
  have w := (Nat.mul_le_mul_right (u^3000001) r).trans rich
  rw [mul_assoc (4*cardRate t^905003)] at w
  obtain ⟨T,e₁,e₂,e₃,e₄⟩ := all_chunks act sub one sym big a b dim (wordEps_mono j) h
    gap pay inside sep many norm (wordEps_pos _).le (wordEps_pos _).le (wordEps_dbl g bx)
    (by positivity) x en y q sl sm allow ind dims pr rp start (by omega) v₀ z w
  have full : 0 < T.card := by
    by_contra! bad
    have cp : 0 < cardRate t := by unfold cardRate;positivity
    rw [show T.card = 0 by omega,zero_pow (by positivity)] at e₄
    exact (by positivity : 0 < 2^B).not_ge e₄
  refine ⟨T,e₁,e₂,e₃,e₄.trans (Nat.pow_le_pow_right full ?_)⟩
  have lr := (Nat.le_mul_of_pos_right _ (pow_pos tp 16)).trans r
  omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A pair of approximate kernels gives words close on the union of their indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

def Gather (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (C : Finset (Rot E))
    (r : ℕ) (σ η : ℝ) (N : ℕ) :=
  ∃ A ⊆ nearby P b C r σ, UDSeparated A η ∧ N < A.card

omit [FiniteDimensional ℝ E]
theorem Gather.mono (v : Gather P b C r σ η N) (one : 1 ∈ C)
    (sub : c ⊆ b) (le : r ≤ l) (s : σ ≤ δ) :
    Gather P c C l δ η N := by
  obtain ⟨A,a,u,z⟩ := v
  refine ⟨A,?_,u,z⟩
  intro X x
  obtain ⟨inC,q⟩ := mem_filter.mp (a x)
  exact mem_filter.mpr ⟨pow_subset_pow_right one le inC,fun _ i => (q _ (sub i)).trans s⟩

omit [DecidableEq (Rot E)] in
theorem Motion.pair [DecidableEq J] (act : Actions H P) (x : X ∈ H) (y : Y ∈ H)
    (a : Motion P b X σ) (z : Motion P c Y σ) :
    Motion P (b ∪ c) ⁅Y,X⁆ (σ+σ) := by
  intro i v
  rcases mem_union.mp v with u|u
  · exact act.short y x a _ u
  rw [act.bracket i y x,ce.comm,ce.symm,← ce.comm,← act.bracket i x y]
  exact act.short x y z _ u

theorem near_pair [DecidableEq J] (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (pos : 0 ≤ σ)
    (hp : 1 ≤ p) (len : 4*p ≤ w)
    (a : A ⊆ nearby P b C r σ) (x : X ∈ (insert 1 A)^p)
    (y : Y ∈ nearby P c C r σ) :
    ⁅Y,X⁆ ∈ nearby P (b ∪ c) C (r*w) (w*σ) := by
  have t : insert 1 A ⊆ nearby P b C r σ :=
    insert_subset (mem_filter.mpr ⟨one_mem_pow one,act.zero pos⟩) a
  have u : insert 1 A ⊆ C^r := t.trans (filter_subset _ _)
  have xp := word_charge u x
  obtain ⟨yp,f⟩ := mem_filter.mp y
  have g := act.word (fun _ h => closed_word sub (u h)) (fun _ h => (mem_filter.mp (t h)).2) x
  refine mem_filter.mpr ⟨?_,?_⟩
  · rw [commutatorElement_def]
    refine pow_subset_pow_right one ?_ (sym_word_mul (sym_word_mul (sym_word_mul yp xp)
      (sym_word_inv sym yp)) (sym_word_inv sym xp))
    have m := Nat.mul_le_mul_left r len
    have d : r ≤ r*p := by simpa using Nat.mul_le_mul_left r hp
    rw [show r*(4*p)=4*(r*p) by ring] at m
    omega
  · have h : σ ≤ p*σ := le_mul_of_one_le_left pos (by exact_mod_cast hp)
    refine (Motion.pair act (closed_word sub xp) (closed_word sub yp) g (f.mono h)).mono ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : p+p ≤ w)) pos

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A second commutator recovers the size of the family at each binary join. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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


variable [Nontrivial E] [DecidableEq J]
variable {M₀ : ℕ}

/-- The same probe list size and the same reserve of separated elements can be used
at every height. The accuracy and word length change by a factor at most w on each use. -/
structure KernelBudget (C S : Finset (Rot E)) (l w N : ℕ) (η : ℝ) : Prop where
  unit : 1 ∈ C
  sym : C⁻¹ = C
  pos : 0 ≤ η
  enough : 4 ≤ w
  inside : S ⊆ C
  separated : UDSeparated S η
  tests : ∃ (p j m : ℕ) (ε : ℝ), 1 ≤ p ∧ 4*p ≤ w ∧ η+η ≤ ε ∧
    ProbeCost E p j ε 1 ∧ SparseWords C l η m ∧ 0 < m ∧
    (2^(112*finrank ℝ E)*m)^j*(2^(112*finrank ℝ E)*m) ≤ N ∧
    N^j*(2^(112*finrank ℝ E)*m) < S.card

theorem SparseWords.join (h : SparseWords C l η m) (pr : ProbeCost E p j ε 1)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (pos : 0 ≤ η) (small : η+η ≤ ε)
    (hp : 1 ≤ p) (len : 4*p ≤ w)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (err : 0 ≤ σ) (time : r*w ≤ l)
    (a : Gather P b C r σ η (2^(112*finrank ℝ E)*m))
    (t : Gather P c C r σ η (N^j*(2^(112*finrank ℝ E)*m))) (high : 0 < N) :
    Gather P (b ∪ c) C (r*w) (w*σ) η N := by
  obtain ⟨A,u,v,g⟩ := a
  obtain ⟨B,x,y,z⟩ := t
  have d : r+r ≤ l := by
    rw [← mul_two]
    exact (Nat.mul_le_mul_left r (by omega : 2 ≤ w)).trans time
  have e : A ⊆ C^l := u.trans ((filter_subset _ _).trans
    (pow_subset_pow_right one (by omega : r ≤ l)))
  obtain ⟨X,f,T,i,k,big⟩ := h.grow pr one sym pos small e v
    (x.trans (filter_subset _ _)) y d high g z
  refine ⟨T,?_,k,big⟩
  intro Z q
  obtain ⟨Y,j₁,rfl⟩ := mem_image.mp (i q)
  exact near_pair act sub one sym err hp len u f (x j₁)

omit [Nontrivial E] [DecidableEq J] [FiniteDimensional ℝ E] in
theorem Gather.lower (a : Gather P b C r σ η N) (le : M ≤ N) :
    Gather P b C r σ η M := by
  obtain ⟨A,x,y,z⟩ := a
  exact ⟨A,x,y,le.trans_lt z⟩

theorem KernelBudget.step (v : KernelBudget C S l w N η)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (err : 0 ≤ σ) (rp : 1 ≤ r) (time : r*w*w ≤ l)
    (a : Gather P b C r σ η N) (t : Gather P c C r σ η N) :
    Gather P (b ∪ c) C (r*w*w) (w*(w*σ)) η N := by
  obtain ⟨p,j,m,ε,hp,len,small,pr,h,mp,rate,rich⟩ := v.tests
  have wp : 1 ≤ w := by omega
  have rw₁ : r ≤ r*w := by simpa using Nat.mul_le_mul_left r wp
  have rw₂ : r*w ≤ r*w*w := by simpa using Nat.mul_le_mul_left (r*w) wp
  let L := 2^(112*finrank ℝ E)*m
  have lp : 0 < L := by unfold L; positivity
  have ln : L ≤ N := (Nat.le_mul_of_pos_left _ (pow_pos lp j)).trans rate
  have g := h.join pr v.unit v.sym v.pos small hp len act sub err (rw₂.trans time)
    (a.lower ln) (t.lower rate) lp
  have f : Gather P ∅ C (r*w) (w*σ) η (N^j*L) := by
    refine ⟨S,?_,v.separated,rich⟩
    intro X x
    refine mem_filter.mpr ⟨?_,fun i u => (notMem_empty i u).elim⟩
    exact pow_subset_pow_right v.unit (rp.trans rw₁) (by rw [pow_one];exact v.inside x)
  have end₁ := h.join pr v.unit v.sym v.pos small hp len act sub
    (by positivity) time g f (lp.trans_le ln)
  rwa [union_empty] at end₁

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Balanced binary union of the lists of summands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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


variable [Nontrivial E] [DecidableEq J]

theorem KernelBudget.tree (v : KernelBudget C S l w N η)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (err : 0 ≤ σ) (rp : 1 ≤ r)
    (leaf : ∀ a ⊆ b, a.card ≤ 1 → Gather P a C r σ η N)
    (count : b.card ≤ 2^h) (time : r*(w*w)^h ≤ l) :
    Gather P b C (r*(w*w)^h) (((w:ℝ)*w)^h*σ) η N := by
  induction h generalizing b with
  | zero =>
    rw [pow_zero] at count
    simpa only [pow_zero,mul_one,one_mul] using leaf _ (Subset.refl _) count
  | succ h ih =>
    obtain ⟨a,ab,ac⟩ := exists_subset_card_eq (min_le_right (2^h) b.card)
    have u : a.card ≤ 2^h := ac.le.trans (min_le_left _ _)
    have z : (b \ a).card ≤ 2^h := by
      rw [card_sdiff_of_subset ab,ac]
      rw [pow_succ] at count
      omega
    have le := v.enough
    have inc : 1 ≤ w := by omega
    have pos : 1 ≤ r*(w*w)^h :=
      Nat.succ_le_of_lt (by positivity)
    rw [pow_succ,← mul_assoc r,← mul_assoc] at time
    have w₀ : r*(w*w)^h ≤ l := by
      exact le_trans (Nat.le_mul_of_pos_right _ inc)
        (le_trans (Nat.le_mul_of_pos_right _ inc) time)
    have left := ih (fun x y => leaf x (y.trans ab)) u w₀
    have right := ih (fun x y => leaf x (y.trans sdiff_subset)) z w₀
    have pair := v.step act sub (by positivity) pos time left right
    have eq : a ∪ (b \ a) = b := by
      ext j
      simp only [Finset.mem_union,Finset.mem_sdiff]
      exact ⟨fun x => x.elim (fun a' => ab a') And.left,fun x =>
        or_iff_not_imp_left.mpr fun y => ⟨x,y⟩⟩
    rw [eq] at pair
    rw [pow_succ,pow_succ ((w:ℝ)*w),← mul_assoc r,← mul_assoc]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using pair

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Costs for one leaf and the logarithmic number of binary steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

variable {u t d x y z f : ℕ}
set_option exponentiation.threshold 25000000

theorem restore_tree_pay (big : 6000001 ≤ u) (j₀ : j ≤ u)
    (cut : f ≤ u) (dim : d ≤ u^3000001) :
    (2^(u^3000007))^j*2^(f*d) ≤ 2^(u^3000009) := by
  have a : 1 < u := by omega
  rw [← pow_mul,← pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  have b := Nat.mul_le_mul_left (u^3000007) j₀
  rw [← pow_succ] at b
  have c := Nat.mul_le_mul cut dim
  rw [← pow_succ'] at c
  refine (Nat.add_le_add b (c.trans (Nat.pow_le_pow_right a.le
    (by decide : 3000002 ≤ 3000008)))).trans ?_
  rw [← two_mul,pow_succ' u 3000008]
  exact Nat.mul_le_mul_right _ a

theorem leaf_cardinality (size : 2^y ≤ z^u)
    (scope : (x+u^3000009)*u < y) (cell : z ≤ 2^x*d) : 2^(u^3000009) < d := by
  by_contra! le
  have g := size.trans (Nat.pow_le_pow_left (cell.trans (Nat.mul_le_mul_left (2^x) le)) u)
  rw [← pow_add,← pow_mul] at g
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) scope).not_ge g

theorem tree_duration {a L : ℕ} (big : 6000001 ≤ t) (p : t^12 ≤ a)
    (q : 120000000*a ≤ L) :
    ((2^L+2^L)*(2^(t^8)+2^(t^8)) ≤ 2^(L+L)) ∧
    (2^L+2^L)*2^(t^8)*(2^(t^8)*2^(t^8))^(t^3) ≤ 2^(L+L) := by
  have tp : 0 < t := by omega
  have ap := (pow_pos tp 12).trans_le p
  have t₀ := (Nat.pow_le_pow_right tp (by decide : 8 ≤ 12)).trans p
  have b := (Nat.pow_le_pow_right tp (by decide : 11 ≤ 12)).trans p
  have k : (t^8+t^8)*t^3 = 2*t^11 := by ring
  refine ⟨?_,?_⟩
  · rw [← two_mul,← two_mul,← pow_succ',← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← two_mul,← pow_succ',← pow_add,← pow_add,← pow_mul,← pow_add,k]
    exact Nat.pow_le_pow_right (by decide) (by omega)


theorem tree_accuracy {a : ℕ} (big : 6000001 ≤ t) (p : t^12 ≤ a) :
    ((((2^(t^8):ℕ):ℝ))*((2^(t^8):ℕ):ℝ))^(t^3) * wordEps (104*a) ≤ 1/2000 := by
  have tp : 0 < t := by omega
  have ap := (pow_pos tp 12).trans_le p
  have b := (Nat.pow_le_pow_right tp (by decide : 11 ≤ 12)).trans p
  have k : (t^8+t^8)*t^3 = 2*t^11 := by ring
  have h := wordEps_mul (le_refl (2^(2*t^11):ℕ)) (by omega : 2*t^11+11 ≤ 104*a)
  rw [← Nat.cast_mul,← Nat.cast_pow,← pow_add,← pow_mul,k]
  exact h.trans (by norm_num [wordEps])

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A separate large cell and a high precision approximation at each leaf. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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
    (lo : t^13700000 ≤ u) (hi : u ≤ 2^t)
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
  have j₀ := (Nat.pow_le_pow_right tp (by decide : 4 ≤ 13700000)).trans lo
  have tu := (Nat.le_self_pow (by decide : 4 ≠ 0) t).trans j₀
  have top := (Nat.pow_le_pow_left hi 3000001).trans
    (Nat.pow_le_pow_right (by positivity) (by decide : 3000001 ≤ 13700000))
  have au := j₀.trans (Nat.le_self_pow (by decide : (3000001:ℕ) ≠ 0) _)
  have cut := (Nat.pow_le_pow_right tp (by decide : 16 ≤ 13700000)).trans lo
  obtain ⟨T,w,p,h⟩ := cluster_transfer act sub one sym big au top dim sm fine gap time
    v (d.trans yes) (fun _ i _ j => sep _ (d i) _ (d j)) c
  refine ⟨T,w,p,?_⟩
  by_contra! e
  exact f.not_ge (h.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _)).trans
    (restore_tree_pay (big.trans tu) j₀ cut dim)))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The word probes and the restoring step cost only powers of the logarithm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

variable {u t d : ℕ}
set_option exponentiation.threshold 25000000

theorem order_kernel_cost (big : 6000001 ≤ u) (dim : d ≤ u^3000001) (j₀ : j ≤ u) :
    let L := 2^(112*d)*2^(u^3000004)
    let base := 2^(u^3000007)
    L^j*L ≤ base ∧ base^j*L < 2^(u^3000010) := by
  have up : 1 < u := by omega
  have a : 112*d ≤ u^3000004 := by
    exact (Nat.mul_le_mul (by omega : 112 ≤ u) dim).trans
      ((pow_succ' u 3000001).symm.trans_le (Nat.pow_le_pow_right up.le (by decide)))
  have b (i : ℕ) : u^i+u^i < u^(i+1) := by
    rw [← two_mul,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have top : 112*d+u^3000004 ≤ u^3000005 := (Nat.add_le_add a le_rfl).trans (b 3000004).le
  have v (k : ℕ) : u^k*j ≤ u^(k+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ j₀
  dsimp only
  rw [← pow_add,← pow_mul,← pow_add,← pow_mul,← pow_add]
  constructor
  · refine Nat.pow_le_pow_right (by decide) ?_
    have r := (Nat.mul_le_mul_right j top).trans (v 3000005)
    have s := top.trans (Nat.pow_le_pow_right up.le (by decide : 3000005 ≤ 3000006))
    exact (Nat.add_le_add r s).trans (b 3000006).le
  · apply Nat.pow_lt_pow_right (by decide)
    exact ((Nat.add_le_add (v 3000007)
      (top.trans (Nat.pow_le_pow_right up.le (by decide : 3000005 ≤ 3000008)))).trans_lt
        (b 3000008)).trans_le (Nat.pow_le_pow_right up.le (by decide))

theorem order_kernel_probe (big : 6000001 ≤ t) (hi : n ≤ (2^t)^13700000) :
    4*(n^6130)^(t^4) ≤ 2^(t^8) := by
  have t₀ : 2 ≤ t^7 := (by omega : 2 ≤ t).trans (Nat.le_self_pow (by decide) _)
  have x : 2*t^7 ≤ t^8 := (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans_eq
    (pow_succ' t 7).symm
  refine (Nat.mul_le_mul_left 4 (local_probe_size big hi)).trans ?_
  rw [show 4 = (2:ℕ)^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem kernel_budget [Nontrivial E] (one : 1 ∈ C) (sym : C⁻¹ = C)
    (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (sparse : SparseWords C l (invPower (u^3000001) 5) (2^(u^3000004)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^3000001) 5))
    (many : 2^(u^3000010) ≤ S.card) :
    KernelBudget C S l (2^(t^8)) (2^(u^3000007)) (invPower (u^3000001) 5) := by
  have tp : 0 < t := by omega
  have j₀ := (Nat.pow_le_pow_right tp (by decide : 4 ≤ 13700000)).trans lo
  have tu := (Nat.le_self_pow (by decide : 4 ≠ 0) t).trans j₀
  have ub := big.trans tu
  have un : u ≤ u^3000001 := Nat.le_self_pow (by decide) _
  have nb := ub.trans un
  have top := (Nat.pow_le_pow_left hi 3000001).trans
    (Nat.pow_le_pow_right (by positivity) (by decide : 3000001 ≤ 13700000))
  have w := order_kernel_probe big top
  have pr := probe_cost_scale (E := E) nb dim (j₀.trans un)
    (local_cost_gain big nb top) (by decide : 0+4 ≤ 990)
  rw [show invPower (u^3000001) 0 = 1 by simp [invPower,power]] at pr
  obtain ⟨a,b⟩ := order_kernel_cost ub dim j₀
  have g : 1 ≤ ((u^3000001)^6130)^(t^4) := one_le_pow₀ (one_le_pow₀ (one_le_pow₀ (by omega)))
  refine ⟨one,sym,(invPower_pos nb _).le,by omega,inside,sep,
    _,_,_,_,g,w,?_,pr,sparse,by positivity,a,b.trans_le many⟩
  rw [← two_mul]
  exact invPower_gain nb (by decide : 4 < 5) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The number of restrictions does not multiply the covering cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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
    (lo : t^13700000 ≤ u) (hi : u ≤ 2^t)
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
    (Nat.pow_le_pow_right (by positivity) (by decide : 3000001 ≤ 13700000))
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
end BGT.Gap.Power.Rotations.TightEnd
end
