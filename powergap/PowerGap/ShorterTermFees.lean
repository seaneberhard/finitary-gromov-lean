/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BriefOrbitExclusion
public import PowerGap.BriskOrbitExclusion
public import PowerGap.CompactOrbitExclusion
public import PowerGap.FineShadow
public import PowerGap.PilotPrelude
public import PowerGap.ShorterLocalFitCount
public import PowerGap.ShorterSmallInitial
public import PowerGap.ShorterTermPrice
public import PowerGap.TightRound

/-! Choose a logarithmic parameter for the finer separation and fit the subsequent transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 90000000
variable {u t k : ℕ}

theorem terminal_slope (high : 64 ≤ k) :
    13700000*(k+2)+1 ≤ 2^k := by
  induction k,high using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ]
    omega

theorem terminal_log_bound (high : 2^64 ≤ t) :
    (2*t)^13700000 ≤ 2^(t-1) := by
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) high
  have p := terminal_slope a
  have w := Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le) _).trans ?_
  rw [← pow_succ',← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem terminal_log (high : 2^k ≤ u) (large : 2^64 ≤ k) :
    ∃ t : ℕ, 6000001 ≤ t ∧ t^13700000 ≤ u ∧ u^2 ≤ 2^t := by
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) high
  have e := terminal_log_bound (show 2^64 ≤ Nat.log 2 u+1 by omega)
  rw [Nat.add_sub_cancel] at e
  refine ⟨2*(Nat.log 2 u+1),by omega,e.trans (Nat.pow_log_le_self 2
    (show u ≠ 0 from (lt_of_lt_of_le (by positivity) high).ne')),?_⟩
  rw [mul_comm 2,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le 2

theorem terminal_long (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t) :
    u^518098+t^7 ≤ 2^(t^2) ∧
    (2^(u^518068)+2^(u^518068))*(2^(t^8)+2^(t^8)) ≤ 2^(u^518080) := by
  have tp : 0 < t := by omega
  have up : 6 ≤ u := (show 6 ≤ t by omega).trans
    ((Nat.le_self_pow (by decide) t).trans lo)
  have c : t^8 ≤ u^518068 := (Nat.pow_le_pow_right tp (by decide : 8 ≤ 13700000)).trans
    (lo.trans (Nat.le_self_pow (by decide) _))
  have d : 1 ≤ u^518068 := one_le_pow₀ (by omega)
  constructor
  · have f := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 8)).trans c
    have g := (Nat.pow_le_pow_right (by omega : 0 < u)
      (by decide : 518068 ≤ 518098))
    have h := Nat.mul_le_mul_right (u^518098) (show 2 ≤ u by omega)
    refine (show u^518098+t^7 ≤ u*u^518098 by omega).trans ?_
    rw [← pow_succ']
    have a := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) u).trans hi
    refine (Nat.pow_le_pow_left a _).trans ?_
    rw [← pow_mul,sq t]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  rw [← two_mul,← two_mul,← pow_succ',← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have v := Nat.mul_le_mul_right (u^518068) up
  refine (show u^518068+1+(t^8+1) ≤ u*u^518068 by omega).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A simultaneous record and transfer on a family of spectral summands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

set_option maxHeartbeats 600000 in
theorem terminal_transfer (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^518080)) (invPower (u^18000000) 5) (wordEps (u^518068)))
    (pay : FineCells (C^(2^(u^518068))) (wordEps (101*u^518050)) (invPower (u^18000000) 5) (2^(u^3*B)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5)) (many : 2^(u^3*B) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (rp : 0 < R) (rmax : R ≤ 3000001) (start : D < R+518230)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ x ≥ v, CoveredProducts p boundDim (2^(boundDim*x^R)) (fineBits boundDim v R x))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (blocks : c.card ≤ u^3000001)
    (reach : u^3 ≤ v) (pp : 0 < p) (cost : p ≤ 2^(u^518050)) 
    (rich : u*u^3000001 ≤ B) (price : boundDim*(2*v^R)*c.card ≤ B) :
    ∃ W ⊆ C^(2^(u^518080)), UDSeparated W (invPower (u^18000000) 5) ∧
      (∀ X ∈ W, Motion P c X (wordEps (u^518098))) ∧ 2^B ≤ W.card := by
  have tp : 0 < t := by omega
  have tu := (Nat.le_self_pow (by decide : (13700000:ℕ) ≠ 0) t).trans lo
  have up : 4 ≤ u := by omega
  have uu : 0 < u := by omega
  have bp : 0 < B := (by positivity : 0 < u*u^3000001).trans_le rich
  have limit : 2^(u^518068) ≤ (2:ℕ)^(u^518080) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right uu (by decide))
  have g : CentralGap C (2^(u^518068)) (invPower (u^18000000) 5) (wordEps (u^518068)) :=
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
  have time' := (Nat.mul_le_mul_left (2^(u^518068)+2^(u^518068))
    (Nat.le_add_right (2^(t^8)) (2^(t^8)))).trans time
  refine ⟨W,(l.trans (filter_subset _ _)).trans (pow_subset_pow_right one time'),v',
    fun _ x => (mem_filter.mp (l x)).2,?_⟩
  refine terminal_price up bp ((Nat.pow_le_pow_right tp (by decide : 4 ≤ 13700000)).trans lo)
    ?_ price r (pY.2.2.trans_eq (mul_comm _ _)) b'
  exact (Nat.mul_le_mul ((Nat.pow_le_pow_right tp (by decide : 16 ≤ 13700000)).trans lo)
    dim).trans rich

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The numerical inputs to each transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

def TermPayment (u B a q : ℕ) : Prop :=
  q ≤ u^3000001 ∧ ∃ v D R p m : ℕ, 0 < R ∧ R ≤ 3000001 ∧ D < R+518230 ∧
    m ≤ v^D ∧ (∀ x ≥ v, CoveredProducts p m (2^(m*x^R)) (fineBits m v R x)) ∧
    u^3 ≤ v ∧ 0 < p ∧ p ≤ 2^(u^518050) ∧ a ≤ m ∧ m*(2*v^R)*q ≤ B

theorem TermPayment.transfer
    (price : TermPayment u B n c.card)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^518080)) (invPower (u^18000000) 5) (wordEps (u^518068)))
    (pay : FineCells (C^(2^(u^518068))) (wordEps (101*u^518050)) (invPower (u^18000000) 5) (2^(u^3*B)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5)) (many : 2^(u^3*B) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ n)
    (rich : u*u^3000001 ≤ B) :
    ∃ W ⊆ nearby P c C (2^(u^518080)) (wordEps (u^518098)),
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Rescaling an independent packing statement. The length and the fine
cover may be controlled by different input parameters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module

namespace Sketch
set_option exponentiation.threshold 25000000

variable {a b i j u v x y : ℕ}

/-- A shorter dimension scale for the local counting argument. -/
def NestedScale (u : ℕ) : Prop :=
  ∀ v ≥ u, ∀ m : ℕ, m ≤ v^500000 → v^500000 ≤ 2*m → ∀ x ≥ v,
      CoveredProducts (2^(v^101088)) m (2^(m*x^409344)) (fineBits m v 409344 x)

theorem cutoff_power (ha : 24 ≤ a) (hb : 14*a ≤ b) :
    2*5456004+1 ≤ 6000001+2^a ∧ (6000001+2^a)^7 ≤ 6000001+2^b := by
  have h : 2*5456004+1 ≤ 2^a :=
    (by decide : 2*5456004+1 ≤ (2:ℕ)^24).trans (Nat.pow_le_pow_right (by decide) ha)
  have t : 6000001+2^a ≤ (2^a)^2 := by
    rw [sq]
    exact (show 6000001+2^a ≤ 2*2^a by omega).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,(Nat.pow_le_pow_left t 7).trans ?_⟩
  rw [← pow_mul,← pow_mul,show a*(2*7) = 14*a by omega]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans (Nat.le_add_left _ _)

theorem nested_round (big : 2*5456004+1 ≤ a) (lower : a^7 ≤ v) :
    ∃ w : ℕ, a ≤ w ∧ v^909352 ≤ w^5456004 ∧ w^5456004 ≤ v^909353 := by
  have ap : 0 < a := by omega
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans lower
  have high : a^5456004 ≤ v^909352 := by
    refine le_trans ?_ (Nat.pow_le_pow_left lower 909352)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ap (by decide)
  obtain ⟨w,hw,lo,hi⟩ := Fractional.round (by decide) big high
  refine ⟨w,hw,lo,hi.trans ?_⟩
  rw [show 909353=909352+1 by decide,pow_succ' v 909352]
  exact Nat.mul_le_mul_right _ (by omega)

theorem nested_compare (p : 0 < v) (bound : a^5456004 ≤ v^909353)
    (fit : 909353*i ≤ 5456004*j) : a^i ≤ v^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5456004:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_left bound i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right p fit))

theorem nested_dim (p : 0 < v) (low : v^909352 ≤ a^5456004)
    (fit : i*5456004 ≤ 909352*j) : v^i ≤ a^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5456004:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_right p fit).trans
    ((pow_mul v 909352 j).le.trans (Nat.pow_le_pow_left low j))

theorem nested_scale (big : 2*5456004+1 ≤ a) (lower : a^7 ≤ u)
    (h' : ∀ w ≥ a, ∀ z ≥ w, CoveredProducts (2^(w^606500)) (w^2999941)
      (2^(z^5455940)) (z^5456004)) :
    NestedScale u := by
  intro v le
  have up : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < a) 7) lower
  have vp : 0 < v := up.trans_le le
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans (lower.trans le)
  obtain ⟨w,aw,wlo,whi⟩ := nested_round big (lower.trans le)
  have height : 2^(w^606500) ≤ 2^(v^101088) :=
    Nat.pow_le_pow_right (by decide) (nested_compare vp whi (by decide))
  have size : v^500000 ≤ w^2999941 := nested_dim vp wlo (by decide)
  intro m dim wide
  refine fineBits_cover (G:=409343) (by omega) (by omega) (by decide) wide ?_ dim
  intro x vx
  have xp : 0 < x := vp.trans_le vx
  obtain ⟨z,_,zlo,zhi⟩ := nested_round big (lower.trans (le.trans vx))
  have hi : (max w z)^5456004 ≤ x^909353 := by
    rcases le_total w z with b|b
    · rwa [max_eq_right b]
    rw [max_eq_left b]
    exact whi.trans (Nat.pow_le_pow_left vx _)
  have cost : (max w z)^5455940 ≤ x^(500000+409343) :=
    nested_compare xp hi (by decide)
  have fine : x^(500000+409343+4) ≤ (max w z)^5456004 :=
    (Nat.pow_le_pow_right xp (by decide : 500000+409343+4 ≤ 909352)).trans
      (zlo.trans (Nat.pow_le_pow_left (le_max_right _ _) _))
  intro F _ _ _ _ W B sz card sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) cost)
  refine h' w aw _ (le_max_left _ z) W B (sz.trans size)
    (card.trans (Nat.pow_le_pow_right (by decide) fine)) sep ?_
  intro X hX
  obtain ⟨Y,mem,err⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) height hX)
  refine ⟨Y,mem,err.trans ?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (↑(2^(w^606500):ℕ):ℝ)) (Nat.cast_le.mpr height) _)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Rescaling an independent packing statement. The length and the fine
cover may be controlled by different input parameters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module

namespace Sketch
set_option exponentiation.threshold 25000000

variable {a b i j u v x y : ℕ}

/-- A shorter dimension scale for the local counting argument. -/
def RangeTwoScale (u : ℕ) : Prop :=
  ∀ v ≥ u, ∀ m : ℕ, m ≤ v^500000 → v^500000 ≤ 2*m → ∀ x ≥ v,
      CoveredProducts (2^(v^96004)) m (2^(m*x^414844)) (fineBits m v 414844 x)

theorem range_two_cutoff_power (ha : 24 ≤ a) (hb : 14*a ≤ b) :
    2*5489004+1 ≤ 6000001+2^a ∧ (6000001+2^a)^7 ≤ 6000001+2^b := by
  have h : 2*5489004+1 ≤ 2^a :=
    (by decide : 2*5489004+1 ≤ (2:ℕ)^24).trans (Nat.pow_le_pow_right (by decide) ha)
  have t : 6000001+2^a ≤ (2^a)^2 := by
    rw [sq]
    exact (show 6000001+2^a ≤ 2*2^a by omega).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,(Nat.pow_le_pow_left t 7).trans ?_⟩
  rw [← pow_mul,← pow_mul,show a*(2*7) = 14*a by omega]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans (Nat.le_add_left _ _)

theorem range_two_round (big : 2*5489004+1 ≤ a) (lower : a^7 ≤ v) :
    ∃ w : ℕ, a ≤ w ∧ v^914852 ≤ w^5489004 ∧ w^5489004 ≤ v^914853 := by
  have ap : 0 < a := by omega
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans lower
  have high : a^5489004 ≤ v^914852 := by
    refine le_trans ?_ (Nat.pow_le_pow_left lower 914852)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ap (by decide)
  obtain ⟨w,hw,lo,hi⟩ := Fractional.round (by decide) big high
  refine ⟨w,hw,lo,hi.trans ?_⟩
  rw [show 914853=914852+1 by decide,pow_succ' v 914852]
  exact Nat.mul_le_mul_right _ (by omega)

theorem range_two_compare (p : 0 < v) (bound : a^5489004 ≤ v^914853)
    (fit : 914853*i ≤ 5489004*j) : a^i ≤ v^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5489004:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_left bound i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right p fit))

theorem range_two_dim (p : 0 < v) (low : v^914852 ≤ a^5489004)
    (fit : i*5489004 ≤ 914852*j) : v^i ≤ a^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5489004:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_right p fit).trans
    ((pow_mul v 914852 j).le.trans (Nat.pow_le_pow_left low j))

theorem range_two_scale (big : 2*5489004+1 ≤ a) (lower : a^7 ≤ u)
    (h' : ∀ w ≥ a, ∀ z ≥ w, CoveredProducts (2^(w^576000)) (w^2999941)
      (2^(z^5488940)) (z^5489004)) :
    RangeTwoScale u := by
  intro v le
  have up : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < a) 7) lower
  have vp : 0 < v := up.trans_le le
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans (lower.trans le)
  obtain ⟨w,aw,wlo,whi⟩ := range_two_round big (lower.trans le)
  have height : 2^(w^576000) ≤ 2^(v^96004) :=
    Nat.pow_le_pow_right (by decide) (range_two_compare vp whi (by decide))
  have size : v^500000 ≤ w^2999941 := range_two_dim vp wlo (by decide)
  intro m dim wide
  refine fineBits_cover (G:=414843) (by omega) (by omega) (by decide) wide ?_ dim
  intro x vx
  have xp : 0 < x := vp.trans_le vx
  obtain ⟨z,_,zlo,zhi⟩ := range_two_round big (lower.trans (le.trans vx))
  have hi : (max w z)^5489004 ≤ x^914853 := by
    rcases le_total w z with b|b
    · rwa [max_eq_right b]
    rw [max_eq_left b]
    exact whi.trans (Nat.pow_le_pow_left vx _)
  have cost : (max w z)^5488940 ≤ x^(500000+414843) :=
    range_two_compare xp hi (by decide)
  have fine : x^(500000+414843+4) ≤ (max w z)^5489004 :=
    (Nat.pow_le_pow_right xp (by decide : 500000+414843+4 ≤ 914852)).trans
      (zlo.trans (Nat.pow_le_pow_left (le_max_right _ _) _))
  intro F _ _ _ _ W B sz card sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) cost)
  refine h' w aw _ (le_max_left _ z) W B (sz.trans size)
    (card.trans (Nat.pow_le_pow_right (by decide) fine)) sep ?_
  intro X hX
  obtain ⟨Y,mem,err⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) height hX)
  refine ⟨Y,mem,err.trans ?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (↑(2^(w^576000):ℕ):ℝ)) (Nat.cast_le.mpr height) _)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Rescaling an independent packing statement. The length and the fine
cover may be controlled by different input parameters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module

namespace Sketch
set_option exponentiation.threshold 25000000

variable {a b i j u v x y : ℕ}

/-- A shorter dimension scale for the local counting argument. -/
def RangeThreeScale (u : ℕ) : Prop :=
  ∀ v ≥ u, ∀ m : ℕ, m ≤ v^500000 → v^500000 ≤ 2*m → ∀ x ≥ v,
      CoveredProducts (2^(v^91088)) m (2^(m*x^419178)) (fineBits m v 419178 x)

theorem range_three_cutoff_power (ha : 24 ≤ a) (hb : 14*a ≤ b) :
    2*5515004+1 ≤ 6000001+2^a ∧ (6000001+2^a)^7 ≤ 6000001+2^b := by
  have h : 2*5515004+1 ≤ 2^a :=
    (by decide : 2*5515004+1 ≤ (2:ℕ)^24).trans (Nat.pow_le_pow_right (by decide) ha)
  have t : 6000001+2^a ≤ (2^a)^2 := by
    rw [sq]
    exact (show 6000001+2^a ≤ 2*2^a by omega).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,(Nat.pow_le_pow_left t 7).trans ?_⟩
  rw [← pow_mul,← pow_mul,show a*(2*7) = 14*a by omega]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans (Nat.le_add_left _ _)

theorem range_three_round (big : 2*5515004+1 ≤ a) (lower : a^7 ≤ v) :
    ∃ w : ℕ, a ≤ w ∧ v^919186 ≤ w^5515004 ∧ w^5515004 ≤ v^919187 := by
  have ap : 0 < a := by omega
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans lower
  have high : a^5515004 ≤ v^919186 := by
    refine le_trans ?_ (Nat.pow_le_pow_left lower 919186)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ap (by decide)
  obtain ⟨w,hw,lo,hi⟩ := Fractional.round (by decide) big high
  refine ⟨w,hw,lo,hi.trans ?_⟩
  rw [show 919187=919186+1 by decide,pow_succ' v 919186]
  exact Nat.mul_le_mul_right _ (by omega)

theorem range_three_compare (p : 0 < v) (bound : a^5515004 ≤ v^919187)
    (fit : 919187*i ≤ 5515004*j) : a^i ≤ v^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5515004:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_left bound i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right p fit))

theorem range_three_dim (p : 0 < v) (low : v^919186 ≤ a^5515004)
    (fit : i*5515004 ≤ 919186*j) : v^i ≤ a^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5515004:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_right p fit).trans
    ((pow_mul v 919186 j).le.trans (Nat.pow_le_pow_left low j))

theorem range_three_scale (big : 2*5515004+1 ≤ a) (lower : a^7 ≤ u)
    (h' : ∀ w ≥ a, ∀ z ≥ w, CoveredProducts (2^(w^546500)) (w^2999941)
      (2^(z^5514940)) (z^5515004)) :
    RangeThreeScale u := by
  intro v le
  have up : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < a) 7) lower
  have vp : 0 < v := up.trans_le le
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans (lower.trans le)
  obtain ⟨w,aw,wlo,whi⟩ := range_three_round big (lower.trans le)
  have height : 2^(w^546500) ≤ 2^(v^91088) :=
    Nat.pow_le_pow_right (by decide) (range_three_compare vp whi (by decide))
  have size : v^500000 ≤ w^2999941 := range_three_dim vp wlo (by decide)
  intro m dim wide
  refine fineBits_cover (G:=419177) (by omega) (by omega) (by decide) wide ?_ dim
  intro x vx
  have xp : 0 < x := vp.trans_le vx
  obtain ⟨z,_,zlo,zhi⟩ := range_three_round big (lower.trans (le.trans vx))
  have hi : (max w z)^5515004 ≤ x^919187 := by
    rcases le_total w z with b|b
    · rwa [max_eq_right b]
    rw [max_eq_left b]
    exact whi.trans (Nat.pow_le_pow_left vx _)
  have cost : (max w z)^5514940 ≤ x^(500000+419177) :=
    range_three_compare xp hi (by decide)
  have fine : x^(500000+419177+4) ≤ (max w z)^5515004 :=
    (Nat.pow_le_pow_right xp (by decide : 500000+419177+4 ≤ 919186)).trans
      (zlo.trans (Nat.pow_le_pow_left (le_max_right _ _) _))
  intro F _ _ _ _ W B sz card sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) cost)
  refine h' w aw _ (le_max_left _ z) W B (sz.trans size)
    (card.trans (Nat.pow_le_pow_right (by decide) fine)) sep ?_
  intro X hX
  obtain ⟨Y,mem,err⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) height hX)
  refine ⟨Y,mem,err.trans ?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (↑(2^(w^546500):ℕ):ℝ)) (Nat.cast_le.mpr height) _)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A packing estimate on a second scale, proved independently using the
projection argument. Its horizon is chosen before passing to finer covers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
namespace Sketch
set_option exponentiation.threshold 25000000

theorem pilot_scale {u : ℕ} (base : divisorBase ≤ u) : NestedScale u := by
  have ha : 24 ≤ Compact.Sketch.primeCutoff := by
    rw [Compact.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Compact.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Compact.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5456004+1 ≤ Compact.Sketch.divisorBase ∧ Compact.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Compact.Sketch.divisorBase_eq,divisorBase_eq]
    exact cutoff_power ha hb
  apply nested_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Compact.Sketch.uniform_packing h hx le_rfl W B

theorem range_two_law {u : ℕ} (base : divisorBase ≤ u) : RangeTwoScale u := by
  have ha : 24 ≤ Brief.Sketch.primeCutoff := by
    rw [Brief.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Brief.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Brief.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5489004+1 ≤ Brief.Sketch.divisorBase ∧ Brief.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Brief.Sketch.divisorBase_eq,divisorBase_eq]
    exact range_two_cutoff_power ha hb
  apply range_two_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Brief.Sketch.uniform_packing h hx le_rfl W B

theorem range_three_law {u : ℕ} (base : divisorBase ≤ u) : RangeThreeScale u := by
  have ha : 24 ≤ Brisk.Sketch.primeCutoff := by
    rw [Brisk.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Brisk.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Brisk.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5515004+1 ≤ Brisk.Sketch.divisorBase ∧ Brisk.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Brisk.Sketch.divisorBase_eq,divisorBase_eq]
    exact range_three_cutoff_power ha hb
  apply range_three_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Brisk.Sketch.uniform_packing h hx le_rfl W B

variable {u x y r v : ℕ}

theorem cover_compare (up : 0 < u) (top : v^500000 ≤ u^(r+1))
    (line : (r+1)*x ≤ 500000*y) : v^x ≤ u^y := by
  by_contra! h
  have z := Nat.pow_lt_pow_left h (by decide : (500000:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm x,mul_comm y,pow_mul v] at z
  exact z.not_ge ((Nat.pow_le_pow_left top x).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right up line)))

theorem cover_fine (up : 0 < u) (xf : u^r ≤ v^500000)
    (line : x*500000 ≤ r*y) : u^x ≤ v^y := by
  apply (Nat.pow_le_pow_iff_left (by decide : (500000:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm y,pow_mul v]
  exact (Nat.pow_le_pow_right up line).trans
    ((pow_mul u r y).le.trans (Nat.pow_le_pow_left xf y))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The shorter packing bound covers every individual subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {u e d i r b B v x y : ℕ}

theorem pilot_payment (pilot : NestedScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2562100)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*409344 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*101088 ≤ 500000*518200 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 101088) (y := 518200) up e span
  have p := cover_compare (r := r) (x := 409344) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^101088)) (D := 500000) (R := 409344) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_two_payment (pilot : RangeTwoScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2655200)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*414844 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*96004 ≤ 500000*518200 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 96004) (y := 518200) up e span
  have p := cover_compare (r := r) (x := 414844) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^96004)) (D := 500000) (R := 414844) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Apply the independent short packing estimate to the two sizes of blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}

variable {r b₀ B : ℕ}

def FastPilot (u : ℕ) : Prop := NestedScale u ∧ RangeThreeScale u

theorem fast_fee (pilot : NestedScale u) (big : 6000001 ≤ u)
    (low : 1500000 ≤ r) (high : r ≤ 2481700) (count : b ≤ u^3000001)
    (size : u^r*b ≤ u^i) (cost : u^j ≤ B)
    (line : (r+1)*409344 ≤ 500000*(j-(i+2))) (pay : i+2 ≤ j) :
    TermPayment u B (2*u^r) b := by
  have up : 0 < u := by omega
  have uq : 2*500000+1 ≤ u^3 := (by decide : 2*500000+1 ≤ 6000001).trans
    (big.trans (Nat.le_self_pow (by decide) _))
  have fit : (u^3)^500000 ≤ 2*u^r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up low).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨v,vq,f,c⟩ := Fractional.round (n:=2*u^r) (T:=u^3) (D:=500000)
    (by decide) uq fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    rw [← Nat.mul_assoc] at c
    exact c.trans (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u))
  have length : v^101088 ≤ u^518050 :=
    cover_compare (r:=r) (x:=101088) (y:=518050) up e
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide))
  have cap : v^409344 ≤ u^(j-(i+2)) := cover_compare (r:=r) (x:=409344) (y:=j-(i+2)) up e line
  have vp : u ≤ v := (Nat.le_self_pow (by decide) _).trans vq
  refine ⟨count,v,500000,409344,2^(v^101088),2*u^r,by decide,by decide,by decide,f,
    fun x hx => pilot v vp (2*u^r) f c x hx,vq,by positivity,
    Nat.pow_le_pow_right (by decide) length,le_refl _,?_⟩
  rw [show 2*u^r*(2*v^409344)*b = 4*(u^r*b)*v^409344 by ring]
  have p : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_self_pow (by decide) u)
  refine (Nat.mul_le_mul (Nat.mul_le_mul p size) cap).trans ?_
  rw [← pow_add,← pow_add,show 2+i+(j-(i+2)) = j by omega]
  exact cost

theorem range_three_fee (pilot : RangeThreeScale u) (big : 6000001 ≤ u)
    (low : 1500000 ≤ r) (high : r ≤ 2740950) (count : b ≤ u^3000001)
    (size : u^r*b ≤ u^i) (cost : u^j ≤ B)
    (line : (r+1)*419178 ≤ 500000*(j-(i+2))) (pay : i+2 ≤ j) :
    TermPayment u B (2*u^r) b := by
  have up : 0 < u := by omega
  have uq : 2*500000+1 ≤ u^3 := (by decide : 2*500000+1 ≤ 6000001).trans
    (big.trans (Nat.le_self_pow (by decide) _))
  have fit : (u^3)^500000 ≤ 2*u^r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up low).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨v,vq,f,c⟩ := Fractional.round (n:=2*u^r) (T:=u^3) (D:=500000)
    (by decide) uq fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    rw [← Nat.mul_assoc] at c
    exact c.trans (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u))
  have length : v^91088 ≤ u^518050 :=
    cover_compare (r:=r) (x:=91088) (y:=518050) up e
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide))
  have cap : v^419178 ≤ u^(j-(i+2)) := cover_compare (r:=r) (x:=419178) (y:=j-(i+2)) up e line
  have vp : u ≤ v := (Nat.le_self_pow (by decide) _).trans vq
  refine ⟨count,v,500000,419178,2^(v^91088),2*u^r,by decide,by decide,by decide,f,
    fun x hx => pilot v vp (2*u^r) f c x hx,vq,by positivity,
    Nat.pow_le_pow_right (by decide) length,le_refl _,?_⟩
  rw [show 2*u^r*(2*v^419178)*b = 4*(u^r*b)*v^419178 by ring]
  have p : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_self_pow (by decide) u)
  refine (Nat.mul_le_mul (Nat.mul_le_mul p size) cap).trans ?_
  rw [← pow_add,← pow_add,show 2+i+(j-(i+2)) = j by omega]
  exact cost

theorem first_fee (pilot : FastPilot u) (big : 6000001 ≤ u) (low : 2563000 ≤ e)
    (high : e ≤ 3000001) (dmin : u^e ≤ d) (dmax : d ≤ u^(e+1)) (cap : d ≤ u^3000001)
    (cost : b*u^(e-518400) ≤ d) :
    TermPayment u (d*u^2044900) (2*u^(e-518400)) b := by
  have p := pow_pos (by omega : 0 < u) (e-518400)
  have q := (Nat.le_mul_of_pos_right b p).trans (cost.trans cap)
  have a : u^(e-518400)*b ≤ u^(e+1) := by rw [mul_comm];exact cost.trans dmax
  have h : u^(e+2044900) ≤ d*u^2044900 := by rw [pow_add];exact Nat.mul_le_mul_right _ dmin
  exact fast_fee pilot.1 big (by omega) (by omega) q a h (by omega) (by omega)

theorem second_fee (pilot : FastPilot u) (big : 6000001 ≤ u) (low : 2563000 ≤ e)
    (high : e ≤ 3000001) (dmin : u^e ≤ d)
    (cost : 4*b < u^(e-259150)+4*u^(e-518400)) :
    TermPayment u (d*u^2044900) b 1 := by
  have up : 0 < u := by omega
  have a : u^(e-259150)*1 ≤ u^(e-259150) := (mul_one _).le
  have h : u^(e+2044900) ≤ d*u^2044900 := by rw [pow_add];exact Nat.mul_le_mul_right _ dmin
  have f := range_three_fee pilot.2 big (by omega) (by omega)
    (one_le_pow₀ (by omega : 1 ≤ u) : 1 ≤ u^3000001) a h (by omega) (by omega)
  have j := Nat.pow_le_pow_right up (by omega : e-518400 ≤ e-259150)
  exact f.mono le_rfl (by omega) le_rfl

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
