/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BriskOrbitExclusion
public import PowerGap.FineShadow
public import PowerGap.PilotPrelude
public import PowerGap.QuickOrbitExclusion
public import PowerGap.SuccinctLocalFitCount
public import PowerGap.SuccinctSmallInitial
public import PowerGap.SuccinctSummandActions
public import PowerGap.SuccinctTermPrice
public import PowerGap.TightRound

/-! Choose a logarithmic parameter for the finer separation and fit the subsequent transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
    u^464438+t^7 ≤ 2^(t^2) ∧
    (2^(u^464408)+2^(u^464408))*(2^(t^8)+2^(t^8)) ≤ 2^(u^464420) := by
  have tp : 0 < t := by omega
  have up : 6 ≤ u := (show 6 ≤ t by omega).trans
    ((Nat.le_self_pow (by decide) t).trans lo)
  have c : t^8 ≤ u^464408 := (Nat.pow_le_pow_right tp (by decide : 8 ≤ 13700000)).trans
    (lo.trans (Nat.le_self_pow (by decide) _))
  have d : 1 ≤ u^464408 := one_le_pow₀ (by omega)
  constructor
  · have f := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 8)).trans c
    have g := (Nat.pow_le_pow_right (by omega : 0 < u)
      (by decide : 464408 ≤ 464438))
    have h := Nat.mul_le_mul_right (u^464438) (show 2 ≤ u by omega)
    refine (show u^464438+t^7 ≤ u*u^464438 by omega).trans ?_
    rw [← pow_succ']
    have a := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) u).trans hi
    refine (Nat.pow_le_pow_left a _).trans ?_
    rw [← pow_mul,sq t]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  rw [← two_mul,← two_mul,← pow_succ',← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have v := Nat.mul_le_mul_right (u^464408) up
  refine (show u^464408+1+(t^8+1) ≤ u*u^464408 by omega).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A simultaneous record and transfer on a family of spectral summands. -/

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

set_option maxHeartbeats 600000 in
theorem terminal_transfer (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^464420)) (invPower (u^18000000) 5) (wordEps (u^464408)))
    (pay : FineCells (C^(2^(u^464408))) (wordEps (101*u^464390)) (invPower (u^18000000) 5) (2^(u^3*B)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5)) (many : 2^(u^3*B) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (rp : 0 < R) (rmax : R ≤ 3000001) (start : D < R+464570)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ x ≥ v, CoveredProducts p boundDim (2^(boundDim*x^R)) (fineBits boundDim v R x))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (blocks : c.card ≤ u^3000001)
    (reach : u^3 ≤ v) (pp : 0 < p) (cost : p ≤ 2^(u^464390))
    (rich : u*u^3000001 ≤ B) (price : boundDim*(2*v^R)*c.card ≤ B) :
    ∃ W ⊆ C^(2^(u^464420)), UDSeparated W (invPower (u^18000000) 5) ∧
      (∀ X ∈ W, Motion P c X (wordEps (u^464438))) ∧ 2^B ≤ W.card := by
  have tp : 0 < t := by omega
  have tu := (Nat.le_self_pow (by decide : (13700000:ℕ) ≠ 0) t).trans lo
  have up : 4 ≤ u := by omega
  have uu : 0 < u := by omega
  have bp : 0 < B := (by positivity : 0 < u*u^3000001).trans_le rich
  have limit : 2^(u^464408) ≤ (2:ℕ)^(u^464420) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right uu (by decide))
  have g : CentralGap C (2^(u^464408)) (invPower (u^18000000) 5) (wordEps (u^464408)) :=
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
  have time' := (Nat.mul_le_mul_left (2^(u^464408)+2^(u^464408))
    (Nat.le_add_right (2^(t^8)) (2^(t^8)))).trans time
  refine ⟨W,(l.trans (filter_subset _ _)).trans (pow_subset_pow_right one time'),v',
    fun _ x => (mem_filter.mp (l x)).2,?_⟩
  refine terminal_price up bp ((Nat.pow_le_pow_right tp (by decide : 4 ≤ 13700000)).trans lo)
    ?_ price r (pY.2.2.trans_eq (mul_comm _ _)) b'
  exact (Nat.mul_le_mul ((Nat.pow_le_pow_right tp (by decide : 16 ≤ 13700000)).trans lo)
    dim).trans rich

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The numerical inputs to each transfer. -/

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

def TermPayment (u B a q : ℕ) : Prop :=
  q ≤ u^3000001 ∧ ∃ v D R p m : ℕ, 0 < R ∧ R ≤ 3000001 ∧ D < R+464570 ∧
    m ≤ v^D ∧ (∀ x ≥ v, CoveredProducts p m (2^(m*x^R)) (fineBits m v R x)) ∧
    u^3 ≤ v ∧ 0 < p ∧ p ≤ 2^(u^464390) ∧ a ≤ m ∧ m*(2*v^R)*q ≤ B

theorem TermPayment.transfer
    (price : TermPayment u B n c.card)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^464420)) (invPower (u^18000000) 5) (wordEps (u^464408)))
    (pay : FineCells (C^(2^(u^464408))) (wordEps (101*u^464390)) (invPower (u^18000000) 5) (2^(u^3*B)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5)) (many : 2^(u^3*B) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ n)
    (rich : u*u^3000001 ≤ B) :
    ∃ W ⊆ nearby P c C (2^(u^464420)) (wordEps (u^464438)),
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Rescaling an independent packing statement. The length and the fine
cover may be controlled by different input parameters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
      CoveredProducts (2^(v^91439)) m (2^(m*x^416395)) (fineBits m v 416395 x)

theorem cutoff_power (ha : 24 ≤ a) (hb : 14*a ≤ b) :
    2*5498304+1 ≤ 6000001+2^a ∧ (6000001+2^a)^7 ≤ 6000001+2^b := by
  have h : 2*5498304+1 ≤ 2^a :=
    (by decide : 2*5498304+1 ≤ (2:ℕ)^24).trans (Nat.pow_le_pow_right (by decide) ha)
  have t : 6000001+2^a ≤ (2^a)^2 := by
    rw [sq]
    exact (show 6000001+2^a ≤ 2*2^a by omega).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,(Nat.pow_le_pow_left t 7).trans ?_⟩
  rw [← pow_mul,← pow_mul,show a*(2*7) = 14*a by omega]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans (Nat.le_add_left _ _)

theorem nested_round (big : 2*5498304+1 ≤ a) (lower : a^7 ≤ v) :
    ∃ w : ℕ, a ≤ w ∧ v^916403 ≤ w^5498304 ∧ w^5498304 ≤ v^916404 := by
  have ap : 0 < a := by omega
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans lower
  have high : a^5498304 ≤ v^916403 := by
    refine le_trans ?_ (Nat.pow_le_pow_left lower 916403)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ap (by decide)
  obtain ⟨w,hw,lo,hi⟩ := Fractional.round (by decide) big high
  refine ⟨w,hw,lo,hi.trans ?_⟩
  rw [show 916404=916403+1 by decide,pow_succ' v 916403]
  exact Nat.mul_le_mul_right _ (by omega)

theorem nested_compare (p : 0 < v) (bound : a^5498304 ≤ v^916404)
    (fit : 916404*i ≤ 5498304*j) : a^i ≤ v^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5498304:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_left bound i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right p fit))

theorem nested_dim (p : 0 < v) (low : v^916403 ≤ a^5498304)
    (fit : i*5498304 ≤ 916403*j) : v^i ≤ a^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5498304:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_right p fit).trans
    ((pow_mul v 916403 j).le.trans (Nat.pow_le_pow_left low j))

theorem nested_scale (big : 2*5498304+1 ≤ a) (lower : a^7 ≤ u)
    (h' : ∀ w ≥ a, ∀ z ≥ w, CoveredProducts (2^(w^548620)) (w^2999941)
      (2^(z^5498240)) (z^5498304)) :
    NestedScale u := by
  intro v le
  have up : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < a) 7) lower
  have vp : 0 < v := up.trans_le le
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans (lower.trans le)
  obtain ⟨w,aw,wlo,whi⟩ := nested_round big (lower.trans le)
  have height : 2^(w^548620) ≤ 2^(v^91439) :=
    Nat.pow_le_pow_right (by decide) (nested_compare vp whi (by decide))
  have size : v^500000 ≤ w^2999941 := nested_dim vp wlo (by decide)
  intro m dim wide
  refine fineBits_cover (G:=416394) (by omega) (by omega) (by decide) wide ?_ dim
  intro x vx
  have xp : 0 < x := vp.trans_le vx
  obtain ⟨z,_,zlo,zhi⟩ := nested_round big (lower.trans (le.trans vx))
  have hi : (max w z)^5498304 ≤ x^916404 := by
    rcases le_total w z with b|b
    · rwa [max_eq_right b]
    rw [max_eq_left b]
    exact whi.trans (Nat.pow_le_pow_left vx _)
  have cost : (max w z)^5498240 ≤ x^(500000+416394) :=
    nested_compare xp hi (by decide)
  have fine : x^(500000+416394+4) ≤ (max w z)^5498304 :=
    (Nat.pow_le_pow_right xp (by decide : 500000+416394+4 ≤ 916403)).trans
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
    (pow_le_pow_left₀ (by positivity : 0 ≤ (↑(2^(w^548620):ℕ):ℝ)) (Nat.cast_le.mpr height) _)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Rescaling an independent packing statement. The length and the fine
cover may be controlled by different input parameters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
      CoveredProducts (2^(v^86289)) m (2^(m*x^420941)) (fineBits m v 420941 x)

theorem range_two_cutoff_power (ha : 24 ≤ a) (hb : 14*a ≤ b) :
    2*5525584+1 ≤ 6000001+2^a ∧ (6000001+2^a)^7 ≤ 6000001+2^b := by
  have h : 2*5525584+1 ≤ 2^a :=
    (by decide : 2*5525584+1 ≤ (2:ℕ)^24).trans (Nat.pow_le_pow_right (by decide) ha)
  have t : 6000001+2^a ≤ (2^a)^2 := by
    rw [sq]
    exact (show 6000001+2^a ≤ 2*2^a by omega).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,(Nat.pow_le_pow_left t 7).trans ?_⟩
  rw [← pow_mul,← pow_mul,show a*(2*7) = 14*a by omega]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans (Nat.le_add_left _ _)

theorem range_two_round (big : 2*5525584+1 ≤ a) (lower : a^7 ≤ v) :
    ∃ w : ℕ, a ≤ w ∧ v^920949 ≤ w^5525584 ∧ w^5525584 ≤ v^920950 := by
  have ap : 0 < a := by omega
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans lower
  have high : a^5525584 ≤ v^920949 := by
    refine le_trans ?_ (Nat.pow_le_pow_left lower 920949)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ap (by decide)
  obtain ⟨w,hw,lo,hi⟩ := Fractional.round (by decide) big high
  refine ⟨w,hw,lo,hi.trans ?_⟩
  rw [show 920950=920949+1 by decide,pow_succ' v 920949]
  exact Nat.mul_le_mul_right _ (by omega)

theorem range_two_compare (p : 0 < v) (bound : a^5525584 ≤ v^920950)
    (fit : 920950*i ≤ 5525584*j) : a^i ≤ v^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5525584:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_left bound i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right p fit))

theorem range_two_dim (p : 0 < v) (low : v^920949 ≤ a^5525584)
    (fit : i*5525584 ≤ 920949*j) : v^i ≤ a^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5525584:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_right p fit).trans
    ((pow_mul v 920949 j).le.trans (Nat.pow_le_pow_left low j))

theorem range_two_scale (big : 2*5525584+1 ≤ a) (lower : a^7 ≤ u)
    (h' : ∀ w ≥ a, ∀ z ≥ w, CoveredProducts (2^(w^517720)) (w^2999941)
      (2^(z^5525520)) (z^5525584)) :
    RangeTwoScale u := by
  intro v le
  have up : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < a) 7) lower
  have vp : 0 < v := up.trans_le le
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans (lower.trans le)
  obtain ⟨w,aw,wlo,whi⟩ := range_two_round big (lower.trans le)
  have height : 2^(w^517720) ≤ 2^(v^86289) :=
    Nat.pow_le_pow_right (by decide) (range_two_compare vp whi (by decide))
  have size : v^500000 ≤ w^2999941 := range_two_dim vp wlo (by decide)
  intro m dim wide
  refine fineBits_cover (G:=420940) (by omega) (by omega) (by decide) wide ?_ dim
  intro x vx
  have xp : 0 < x := vp.trans_le vx
  obtain ⟨z,_,zlo,zhi⟩ := range_two_round big (lower.trans (le.trans vx))
  have hi : (max w z)^5525584 ≤ x^920950 := by
    rcases le_total w z with b|b
    · rwa [max_eq_right b]
    rw [max_eq_left b]
    exact whi.trans (Nat.pow_le_pow_left vx _)
  have cost : (max w z)^5525520 ≤ x^(500000+420940) :=
    range_two_compare xp hi (by decide)
  have fine : x^(500000+420940+4) ≤ (max w z)^5525584 :=
    (Nat.pow_le_pow_right xp (by decide : 500000+420940+4 ≤ 920949)).trans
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
    (pow_le_pow_left₀ (by positivity : 0 ≤ (↑(2^(w^517720):ℕ):ℝ)) (Nat.cast_le.mpr height) _)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A packing estimate on a second scale, proved independently using the
projection argument. Its horizon is chosen before passing to finer covers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
namespace Sketch
set_option exponentiation.threshold 25000000

theorem pilot_scale {u : ℕ} (base : divisorBase ≤ u) : NestedScale u := by
  have ha : 24 ≤ Brisk.Sketch.primeCutoff := by
    rw [Brisk.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Brisk.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Brisk.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5498304+1 ≤ Brisk.Sketch.divisorBase ∧ Brisk.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Brisk.Sketch.divisorBase_eq,divisorBase_eq]
    exact cutoff_power ha hb
  apply nested_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Brisk.Sketch.uniform_packing h hx le_rfl W B

theorem range_two_law {u : ℕ} (base : divisorBase ≤ u) : RangeTwoScale u := by
  have ha : 24 ≤ Quick.Sketch.primeCutoff := by
    rw [Quick.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Quick.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Quick.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5525584+1 ≤ Quick.Sketch.divisorBase ∧ Quick.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Quick.Sketch.divisorBase_eq,divisorBase_eq]
    exact range_two_cutoff_power ha hb
  apply range_two_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Quick.Sketch.uniform_packing h hx le_rfl W B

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
end BGT.Gap.Power.Rotations.Succinct
end

/-! The shorter packing bound covers every individual subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {u e d i r b B v x y : ℕ}

theorem pilot_payment (pilot : NestedScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2540160)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*416395 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*91439 ≤ 500000*464540 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 91439) (y := 464540) up e span
  have p := cover_compare (r := r) (x := 416395) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^91439)) (D := 500000) (R := 416395) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_two_payment (pilot : RangeTwoScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2690830)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*420941 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*86289 ≤ 500000*464540 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 86289) (y := 464540) up e span
  have p := cover_compare (r := r) (x := 420941) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^86289)) (D := 500000) (R := 420941) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Apply the independent short packing estimate to the two sizes of blocks. -/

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

variable {r b₀ B : ℕ}

def FastPilot (u : ℕ) : Prop := NestedScale u ∧ RangeTwoScale u

theorem fast_fee (pilot : NestedScale u) (big : 6000001 ≤ u)
    (low : 1500000 ≤ r) (high : r ≤ 2535360) (count : b ≤ u^3000001)
    (size : u^r*b ≤ u^i) (cost : u^j ≤ B)
    (line : (r+1)*416395 ≤ 500000*(j-(i+2))) (pay : i+2 ≤ j) :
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
  have length : v^91439 ≤ u^464390 :=
    cover_compare (r:=r) (x:=91439) (y:=464390) up e
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide))
  have cap : v^416395 ≤ u^(j-(i+2)) := cover_compare (r:=r) (x:=416395) (y:=j-(i+2)) up e line
  have vp : u ≤ v := (Nat.le_self_pow (by decide) _).trans vq
  refine ⟨count,v,500000,416395,2^(v^91439),2*u^r,by decide,by decide,by decide,f,
    fun x hx => pilot v vp (2*u^r) f c x hx,vq,by positivity,
    Nat.pow_le_pow_right (by decide) length,le_refl _,?_⟩
  rw [show 2*u^r*(2*v^416395)*b = 4*(u^r*b)*v^416395 by ring]
  have p : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_self_pow (by decide) u)
  refine (Nat.mul_le_mul (Nat.mul_le_mul p size) cap).trans ?_
  rw [← pow_add,← pow_add,show 2+i+(j-(i+2)) = j by omega]
  exact cost

/-- Additional saving in the dimension of the discarded set in large dimension. -/
def bulkSaving (e : ℕ) := if 2920000 ≤ e then 315000 else 232320

theorem range_two_fee (pilot : RangeTwoScale u) (big : 6000001 ≤ u)
    (low : 1500000 ≤ r) (high : r ≤ 2688000) (count : b ≤ u^3000001)
    (size : u^r*b ≤ u^i) (cost : u^j ≤ B)
    (line : (r+1)*420941 ≤ 500000*(j-(i+2))) (pay : i+2 ≤ j) :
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
  have length : v^86289 ≤ u^464390 :=
    cover_compare (r:=r) (x:=86289) (y:=464390) up e
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide))
  have cap : v^420941 ≤ u^(j-(i+2)) := cover_compare (r:=r) (x:=420941) (y:=j-(i+2)) up e line
  have vp : u ≤ v := (Nat.le_self_pow (by decide) _).trans vq
  refine ⟨count,v,500000,420941,2^(v^86289),2*u^r,by decide,by decide,by decide,f,
    fun x hx => pilot v vp (2*u^r) f c x hx,vq,by positivity,
    Nat.pow_le_pow_right (by decide) length,le_refl _,?_⟩
  rw [show 2*u^r*(2*v^420941)*b = 4*(u^r*b)*v^420941 by ring]
  have p : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_self_pow (by decide) u)
  refine (Nat.mul_le_mul (Nat.mul_le_mul p size) cap).trans ?_
  rw [← pow_add,← pow_add,show 2+i+(j-(i+2)) = j by omega]
  exact cost

theorem first_fee (pilot : FastPilot u) (big : 6000001 ≤ u) (low : 2576390 ≤ e)
    (high : e ≤ 3000001) (dmin : u^e ≤ d) (dmax : d ≤ u^(e+1)) (cap : d ≤ u^3000001)
    (cost : b*u^(e-464740) ≤ d) :
    TermPayment u (d*u^2111950) (2*u^(e-464740)) b := by
  have p := pow_pos (by omega : 0 < u) (e-464740)
  have q := (Nat.le_mul_of_pos_right b p).trans (cost.trans cap)
  have a : u^(e-464740)*b ≤ u^(e+1) := by rw [mul_comm];exact cost.trans dmax
  have h : u^(e+2111950) ≤ d*u^2111950 := by rw [pow_add];exact Nat.mul_le_mul_right _ dmin
  exact fast_fee pilot.1 big (by omega) (by omega) q a h (by omega) (by omega)

theorem second_fee (pilot : FastPilot u) (big : 6000001 ≤ u) (low : 2576390 ≤ e)
    (high : e ≤ 3000001) (dmin : u^e ≤ d)
    (cost : 4*b < u^(e-bulkSaving e)+4*u^(e-464740)) :
    TermPayment u (d*u^2111950) b 1 := by
  have up : 0 < u := by omega
  have bounds : 232320 ≤ bulkSaving e ∧ bulkSaving e ≤ 315000 ∧ e-bulkSaving e ≤ 2688000 := by
    unfold bulkSaving
    split <;> omega
  have a : u^(e-bulkSaving e)*1 ≤ u^(e-bulkSaving e) := (mul_one _).le
  have h : u^(e+2111950) ≤ d*u^2111950 := by rw [pow_add];exact Nat.mul_le_mul_right _ dmin
  have f := range_two_fee pilot.2 big (by omega) (by omega)
    (one_le_pow₀ (by omega : 1 ≤ u) : 1 ≤ u^3000001) a h (by omega) (by omega)
  have j := Nat.pow_le_pow_right up (by omega : e-464740 ≤ e-bulkSaving e)
  exact f.mono le_rfl (by omega) le_rfl

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The energy and payment inequalities in the high dimensional range. -/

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


structure TerminalSize (u d e a : ℕ) : Prop where
  big : 6000001 ≤ u
  high : 2576390 ≤ e
  stop : e ≤ 3000001
  floor : u^e ≤ d
  ceil : d ≤ u^(e+1)
  dim : d ≤ u^3000001
  pulse : 2*a+464840+2 ≤ 2*e
  cost : 2*a+2 ≤ e+2111950

theorem TerminalSize.prices (p : TerminalSize u d e a) (h : n ≤ 160*u^a) :
    u*u^3000001 ≤ d*u^2111950 ∧ d*u^464560 ≤ d*u^2111950 ∧
    n^2 ≤ d*u^2111950 ∧ n < d := by
  have b := p.big
  have up : 0 < u := by omega
  have f := p.high
  have c := p.cost
  have g := p.pulse
  have l := Nat.mul_le_mul_right (u^2111950) p.floor
  rw [← pow_add] at l
  have m := h.trans (Summand.step b (show a < a+1 by omega) (by decide))
  refine ⟨?_,Nat.mul_le_mul_left _ (Nat.pow_le_pow_right up (by decide)),?_,?_⟩
  · rw [← pow_succ']
    exact (Nat.pow_le_pow_right up (by omega)).trans l
  · refine (Nat.pow_le_pow_left m _).trans ?_
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up (by omega)).trans l
  exact m.trans_lt ((Nat.pow_lt_pow_right (by omega : 1 < u) (by omega : a+1 < e)).trans_le p.floor)

theorem TerminalSize.room (p : TerminalSize u d e a) (h : n ≤ d) :
    (n:ℝ)*invPower u 6000000 ≤ invPower u 2600000 := by
  have g := p.big
  have m : (n:ℝ) ≤ power u 3000001 := Nat.cast_le.mpr (h.trans p.dim)
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos g _) (power_pos g _),one_mul]
  refine (mul_le_mul_of_nonneg_right m (power_pos g _).le).trans ?_
  rw [power_mul]
  exact power_mono g (by decide)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Take the separated summands until the remainder has small cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Spectrum
variable {I : Type} [Fintype I] [DecidableEq I] {z : I → ℝ} {g w : ℝ}
  {m d : ℕ}

theorem Scattered.fill (light : Scattered z w d m)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w) (mp : 0 < m)
    {s : Finset I} (far : Rotations.Separated s z g) :
    ∃ c : Finset (Finset I), Selection z g m c ∧ (∀ t ∈ c, t ⊆ s) ∧
      c.card*m ≤ s.card ∧ 4*(s \ c.biUnion id).card < d+4*m := by
  by_cases many : d+4*m ≤ 4*s.card
  · obtain ⟨t,u,x,y,h⟩ := light.pack pos size far many
    have small : (s \ t).card < s.card := by
      rw [card_sdiff_of_subset u]
      have a := card_le_card u
      omega
    obtain ⟨c,b,f,i,j⟩ := Scattered.fill light pos size mp (separated_sdiff far h)
    have z (r) (v : r ∈ c) : Disjoint t r :=
      disjoint_left.mpr fun _ k l => (Finset.mem_sdiff.mp (f r v l)).2 k
    have ne : t ∉ c := by
      intro v
      have r : t = ∅ := disjoint_self.mp (z t v)
      simp [r] at x
      omega
    have rem : s \ (insert t c).biUnion id = (s \ t) \ c.biUnion id := by
      rw [Finset.biUnion_insert]
      ext a
      simp [and_assoc,not_or]
    refine ⟨insert t c,⟨?_,?_,?_⟩,?_,?_,by rw [rem];exact j⟩
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl|hi₀ <;> rcases mem_insert.mp hj with rfl|hj₀
      · exact (e rfl).elim
      · exact z _ hj₀
      · exact (z _ hi₀).symm
      exact b.disjoint hi₀ hj₀ e
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨x,y⟩
      exact b.dims _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact h
      exact b.gaps _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact u
      exact (f _ hi).trans sdiff_subset
    rw [card_insert_of_notMem ne,Nat.add_mul,one_mul]
    rw [card_sdiff_of_subset u] at i
    have a := card_le_card u
    omega
  refine ⟨∅,⟨?_,by simp,by simp⟩,by simp,by simp,by simpa using (lt_of_not_ge many)⟩
  intro i hi
  simp at hi
termination_by s.card

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
