/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalArcRep
public import PowerGap.IntervalBulkCycle
public import PowerGap.IntervalLocalFitCount
public import PowerGap.IntervalLocalProbes
public import PowerGap.IntervalPowerSieve
public import PowerGap.IntervalSmallInitial
public import PowerGap.IntervalSummandActions
public import PowerGap.IntervalTermPrice
public import PowerGap.Labels
public import PowerGap.PilotPrelude

/-! Choose a logarithmic parameter for the finer separation and fit the subsequent transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
    u^309048+t^7 ≤ 2^(t^2) ∧
    (2^(u^309018)+2^(u^309018))*(2^(t^8)+2^(t^8)) ≤ 2^(u^309030) := by
  have tp : 0 < t := by omega
  have up : 6 ≤ u := (show 6 ≤ t by omega).trans
    ((Nat.le_self_pow (by decide) t).trans lo)
  have c : t^8 ≤ u^309018 := (Nat.pow_le_pow_right tp (by decide : 8 ≤ 13700000)).trans
    (lo.trans (Nat.le_self_pow (by decide) _))
  have d : 1 ≤ u^309018 := one_le_pow₀ (by omega)
  constructor
  · have f := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 8)).trans c
    have g := (Nat.pow_le_pow_right (by omega : 0 < u)
      (by decide : 309018 ≤ 309048))
    have h := Nat.mul_le_mul_right (u^309048) (show 2 ≤ u by omega)
    refine (show u^309048+t^7 ≤ u*u^309048 by omega).trans ?_
    rw [← pow_succ']
    have a := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) u).trans hi
    refine (Nat.pow_le_pow_left a _).trans ?_
    rw [← pow_mul,sq t]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  rw [← two_mul,← two_mul,← pow_succ',← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have v := Nat.mul_le_mul_right (u^309018) up
  refine (show u^309018+1+(t^8+1) ≤ u*u^309018 by omega).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A simultaneous record and transfer on a family of spectral summands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
    (gap : CentralGap C (2^(u^309030)) (invPower (u^18000000) 5) (wordEps (u^309018)))
    (pay : FineCells (C^(2^(u^309018))) (wordEps (101*u^309000)) (invPower (u^18000000) 5) (2^(u^3*B)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5)) (many : 2^(u^3*B) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (rp : 0 < R) (rmax : R ≤ 3000001) (start : D < R+310003)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ x ≥ v, CoveredProducts p boundDim (2^(boundDim*x^R)) (x^(D+R+4)))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (blocks : c.card ≤ u^3000001)
    (reach : u^3 ≤ v) (pp : 0 < p) (cost : p ≤ 2^(u^309000)) 
    (rich : u*u^3000001 ≤ B) (price : boundDim*(2*v^R)*c.card ≤ B) :
    ∃ W ⊆ C^(2^(u^309030)), UDSeparated W (invPower (u^18000000) 5) ∧
      (∀ X ∈ W, Motion P c X (wordEps (u^309048))) ∧ 2^B ≤ W.card := by
  have tp : 0 < t := by omega
  have tu := (Nat.le_self_pow (by decide : (13700000:ℕ) ≠ 0) t).trans lo
  have up : 4 ≤ u := by omega
  have uu : 0 < u := by omega
  have bp : 0 < B := (by positivity : 0 < u*u^3000001).trans_le rich
  have limit : 2^(u^309018) ≤ (2:ℕ)^(u^309030) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right uu (by decide))
  have g : CentralGap C (2^(u^309018)) (invPower (u^18000000) 5) (wordEps (u^309018)) :=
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
  have time' := (Nat.mul_le_mul_left (2^(u^309018)+2^(u^309018))
    (Nat.le_add_right (2^(t^8)) (2^(t^8)))).trans time
  refine ⟨W,(l.trans (filter_subset _ _)).trans (pow_subset_pow_right one time'),v',
    fun _ x => (mem_filter.mp (l x)).2,?_⟩
  refine terminal_price up bp ((Nat.pow_le_pow_right tp (by decide : 4 ≤ 13700000)).trans lo)
    ?_ price r (pY.2.2.trans_eq (mul_comm _ _)) b'
  exact (Nat.mul_le_mul ((Nat.pow_le_pow_right tp (by decide : 16 ≤ 13700000)).trans lo)
    dim).trans rich

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The numerical inputs to each transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
  q ≤ u^3000001 ∧ ∃ v D R p m : ℕ, 0 < R ∧ R ≤ 3000001 ∧ D < R+310003 ∧
    m ≤ v^D ∧ (∀ x ≥ v, CoveredProducts p m (2^(m*x^R)) (x^(D+R+4))) ∧
    u^3 ≤ v ∧ 0 < p ∧ p ≤ 2^(u^309000) ∧ a ≤ m ∧ m*(2*v^R)*q ≤ B

theorem TermPayment.transfer
    (price : TermPayment u B n c.card)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^309030)) (invPower (u^18000000) 5) (wordEps (u^309018)))
    (pay : FineCells (C^(2^(u^309018))) (wordEps (101*u^309000)) (invPower (u^18000000) 5) (2^(u^3*B)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5)) (many : 2^(u^3*B) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ n)
    (rich : u*u^3000001 ≤ B) :
    ∃ W ⊆ nearby P c C (2^(u^309030)) (wordEps (u^309048)),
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The shorter packing bound covers every individual subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {u e d i r b B v x y : ℕ}

theorem pilot_payment (pilot : PilotScale u) (big : 6000001 ≤ u)
    (low : 300001 ≤ r) (high : r ≤ 2750000)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*287399 ≤ 300001*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*300001+1 ≤ u := (by decide : 2*300001+1 ≤ 6000001).trans big
  have span : (r+1)*31800 ≤ 300001*317700 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^300001 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 300001) (by decide) size fit
  have e : v^300001 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := pilot_compare (r := r) (x := 31800) (y := 317700) up e span
  have p := pilot_compare (r := r) (x := 287399) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^31800)) (D := 300001) (R := 287399) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq x y _ (by positivity) a) p (by omega)

theorem rapid_payment (pilot : RapidScale u) (big : 6000001 ≤ u)
    (low : 300001 ≤ r) (high : r ≤ 2792767)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*287399 ≤ 300001*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*300001+1 ≤ u := (by decide : 2*300001+1 ≤ 6000001).trans big
  have span : (r+1)*31800 ≤ 300001*317700 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^300001 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 300001) (by decide) size fit
  have e : v^300001 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := pilot_compare (r := r) (x := 31800) (y := 317700) up e span
  have p := pilot_compare (r := r) (x := 287399) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^31800)) (D := 300001) (R := 287399) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq x y _ (by positivity) a) p (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Apply the independent short packing estimate to the two sizes of blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}

variable {r b₀ B : ℕ}

def FastPilot (u : ℕ) : Prop := PilotScale u ∧ RapidScale u

theorem fast_fee (pilot : PilotScale u) (big : 6000001 ≤ u)
    (low : 900003 ≤ r) (high : r ≤ 2688500) (count : b ≤ u^3000001)
    (size : u^r*b ≤ u^i) (cost : u^j ≤ B)
    (line : (r+1)*287399 ≤ 300001*(j-(i+2))) (pay : i+2 ≤ j) :
    TermPayment u B (2*u^r) b := by
  have up : 0 < u := by omega
  have uq : 2*300001+1 ≤ u^3 := (by decide : 2*300001+1 ≤ 6000001).trans
    (big.trans (Nat.le_self_pow (by decide) _))
  have fit : (u^3)^300001 ≤ 2*u^r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up low).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨v,vq,f,c⟩ := Fractional.round (n:=2*u^r) (T:=u^3) (D:=300001)
    (by decide) uq fit
  have e : v^300001 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    rw [← Nat.mul_assoc] at c
    exact c.trans (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u))
  have length : v^31800 ≤ u^309000 :=
    pilot_compare (r:=r) (x:=31800) (y:=309000) up e
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide))
  have cap : v^287399 ≤ u^(j-(i+2)) := pilot_compare (r:=r) (x:=287399) (y:=j-(i+2)) up e line
  have vp : u ≤ v := (Nat.le_self_pow (by decide) _).trans vq
  refine ⟨count,v,300001,287399,2^(v^31800),2*u^r,by decide,by decide,by decide,f,
    fun x hx => pilot v vp x hx (2*u^r) (by positivity) f,vq,by positivity,
    Nat.pow_le_pow_right (by decide) length,le_refl _,?_⟩
  rw [show 2*u^r*(2*v^287399)*b = 4*(u^r*b)*v^287399 by ring]
  have p : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_self_pow (by decide) u)
  refine (Nat.mul_le_mul (Nat.mul_le_mul p size) cap).trans ?_
  rw [← pow_add,← pow_add,show 2+i+(j-(i+2)) = j by omega]
  exact cost

theorem coarse_fee (pilot : RapidScale u) (big : 6000001 ≤ u)
    (low : 900003 ≤ r) (high : r ≤ 2845100) (count : b ≤ u^3000001)
    (size : u^r*b ≤ u^i) (cost : u^j ≤ B)
    (line : (r+1)*287399 ≤ 300001*(j-(i+2))) (pay : i+2 ≤ j) :
    TermPayment u B (2*u^r) b := by
  have up : 0 < u := by omega
  have uq : 2*300001+1 ≤ u^3 := (by decide : 2*300001+1 ≤ 6000001).trans
    (big.trans (Nat.le_self_pow (by decide) _))
  have fit : (u^3)^300001 ≤ 2*u^r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up low).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨v,vq,f,c⟩ := Fractional.round (n:=2*u^r) (T:=u^3) (D:=300001)
    (by decide) uq fit
  have e : v^300001 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    rw [← Nat.mul_assoc] at c
    exact c.trans (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u))
  have length : v^31800 ≤ u^309000 :=
    pilot_compare (r:=r) (x:=31800) (y:=309000) up e
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide))
  have cap : v^287399 ≤ u^(j-(i+2)) := pilot_compare (r:=r) (x:=287399) (y:=j-(i+2)) up e line
  have vp : u ≤ v := (Nat.le_self_pow (by decide) _).trans vq
  refine ⟨count,v,300001,287399,2^(v^31800),2*u^r,by decide,by decide,by decide,f,
    fun x hx => pilot v vp x hx (2*u^r) (by positivity) f,vq,by positivity,
    Nat.pow_le_pow_right (by decide) length,le_refl _,?_⟩
  rw [show 2*u^r*(2*v^287399)*b = 4*(u^r*b)*v^287399 by ring]
  have p : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_self_pow (by decide) u)
  refine (Nat.mul_le_mul (Nat.mul_le_mul p size) cap).trans ?_
  rw [← pow_add,← pow_add,show 2+i+(j-(i+2)) = j by omega]
  exact cost

theorem first_fee (pilot : FastPilot u) (big : 6000001 ≤ u) (low : 2895500 ≤ e)
    (high : e ≤ 3000001) (dmin : u^e ≤ d) (dmax : d ≤ u^(e+1)) (cap : d ≤ u^3000001)
    (cost : b*u^(e-314500) ≤ d) :
    TermPayment u (d*u^2577900) (2*u^(e-314500)) b := by
  have p := pow_pos (by omega : 0 < u) (e-314500)
  have q := (Nat.le_mul_of_pos_right b p).trans (cost.trans cap)
  have a : u^(e-314500)*b ≤ u^(e+1) := by rw [mul_comm];exact cost.trans dmax
  have h : u^(e+2577900) ≤ d*u^2577900 := by rw [pow_add];exact Nat.mul_le_mul_right _ dmin
  exact fast_fee pilot.1 big (by omega) (by omega) q a h (by omega) (by omega)

theorem second_fee (pilot : FastPilot u) (big : 6000001 ≤ u) (low : 2895500 ≤ e)
    (high : e ≤ 3000001) (dmin : u^e ≤ d)
    (cost : 4*b < u^(e-157000)+4*u^(e-314500)) :
    TermPayment u (d*u^2577900) b 1 := by
  have up : 0 < u := by omega
  have a : u^(e-157000)*1 ≤ u^(e-157000) := (mul_one _).le
  have h : u^(e+2577900) ≤ d*u^2577900 := by rw [pow_add];exact Nat.mul_le_mul_right _ dmin
  have f := coarse_fee pilot.2 big (by omega) (by omega)
    (one_le_pow₀ (by omega : 1 ≤ u) : 1 ≤ u^3000001) a h (by omega) (by omega)
  have j := Nat.pow_le_pow_right up (by omega : e-314500 ≤ e-157000)
  exact f.mono le_rfl (by omega) le_rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The energy and payment inequalities in the high dimensional range. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
  high : 2895500 ≤ e
  stop : e ≤ 3000001
  floor : u^e ≤ d
  ceil : d ≤ u^(e+1)
  dim : d ≤ u^3000001
  pulse : 2*a+318000+2 ≤ 2*e
  cost : 2*a+2 ≤ e+2577900

theorem TerminalSize.prices (p : TerminalSize u d e a) (h : n ≤ 160*u^a) :
    u*u^3000001 ≤ d*u^2577900 ∧ d*u^309840 ≤ d*u^2577900 ∧
    n^2 ≤ d*u^2577900 ∧ n < d := by
  have b := p.big
  have up : 0 < u := by omega
  have f := p.high
  have c := p.cost
  have g := p.pulse
  have l := Nat.mul_le_mul_right (u^2577900) p.floor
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Take the separated summands until the remainder has small cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The dimension left outside the regular summands, measured by the second moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {U : Rot E}
  {P : Submodule ℝ E} {δ ε w : ℝ} {m k d : ℕ}

namespace Spectrum
variable {Y₀ : Rot P}

theorem shadows_thin (sh : Shadows P.subtypeₗᵢ U Y₀ ε)
    (nn : 0 ≤ ε) (light : Disc.Light k U)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) (dim : (k:ℝ)*δ^2 ≤ dR E^2)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (cover : 384*(finrank ℝ E)^2 < d*m*k) :
    Scattered (angleValues Y₀) w d m := by
  intro A large
  by_contra! bad
  have f := (overlap_many Y₀ A cost (fun i hi => (bad i hi).le)).trans
    (mul_le_mul_of_nonneg_left (shadows_pairs sh nn light small dim) (by norm_num : (0:ℝ) ≤ 4))
  have g : (d:ℝ) ≤ 4*A.card := by exact_mod_cast large
  have h : 384*(dR E)^2 < (d:ℝ)*m*k := by unfold dR; exact_mod_cast cover
  have r : 0 < k := by by_contra! z; simp [show k = 0 by omega] at cover
  have j := mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr r)
  linarith only [j,f,mul_le_mul_of_nonneg_right g
    (by positivity : 0 ≤ m*((k:ℝ)/2)^2)]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Turn the spectral mass bound into the two paid collections. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} 

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable [DecidableEq (Rot E)]
  {F₀ G₀ : Finset (Rot P)}

variable {c : Finset (Finset (Spectrum.Axis P))}

variable {u t w e h : ℕ}
set_option exponentiation.threshold 120000000


omit [DecidableEq (Rot E)] in
theorem TerminalSize.choose [Nontrivial E] (p : TerminalSize u (finrank ℝ E) e h)
    (sh : Shadows P.subtypeₗᵢ W L (4*termE u 310180))
    (light : Disc.AtLevel u 318000 W)
    (near : commError P.starProjection W ≤ termE u 310180)
    (tiny : termE u 310180 < 1) (pilot : FastPilot u) :
    ∃ c : Finset (Finset (Spectrum.Axis P)),
      Spectrum.Selection (angleValues L) (invPower u 6000000) (u^(e-314500)) c ∧
      TermPayment u (finrank ℝ E*u^2577900) (2*u^(e-314500)) c.card ∧
      TermPayment u (finrank ℝ E*u^2577900) (univ \ c.biUnion id).card 1 := by
  have b := p.big
  have y := p.room P.finrank_le
  have thin := Spectrum.independent_scattering b (κ := 310180) (L₀ := 318000)
    (r := 314500) (M := 157000) (by decide) (by decide) p.ceil
    (by decide) (by decide) near tiny sh light
  have f : Rotations.Separated univ (angleValues L) (invPower u 6000000) :=
    fun _ _ j z => (z (mem_univ _)).elim
  have size : (Fintype.card (Spectrum.Axis P):ℝ)*invPower u 6000000 ≤ invPower u 2600000 := by
    rw [Fintype.card_fin];exact y
  obtain ⟨c,g,_,w,s⟩ := thin.fill (invPower_pos b _) size (by positivity) f
  rw [card_univ,Fintype.card_fin] at w
  exact ⟨c,g,first_fee pilot b p.high p.stop p.floor p.ceil p.dim (w.trans P.finrank_le),
    second_fee pilot b p.high p.stop p.floor s⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Recover the ambient distance from actions on a subspace and its complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

structure Both (P : Submodule ℝ E) (U : Rot E) (L : Rot P) (R : Rot Pᗮ) (ε : ℝ) : Prop where
  main : Shadows P.subtypeₗᵢ U L ε
  tail : Shadows Pᗮ.subtypeₗᵢ U R ε

section
omit [FiniteDimensional ℝ E]

theorem Both.mul (a : Both P U L R ε) (b : Both P V N T₀ δ) :
    Both P (U*V) (L*N) (R*T₀) (δ+ε) :=
  ⟨a.main.mul b.main,a.tail.mul b.tail⟩

theorem Both.inv (a : Both P U L R ε) : Both P U⁻¹ L⁻¹ R⁻¹ ε :=
  ⟨a.main.symm,a.tail.symm⟩

theorem Both.mono (a : Both P U L R ε) (h : ε ≤ δ) : Both P U L R δ :=
  ⟨shadows_relax a.main h,shadows_relax a.tail h⟩

theorem Both.one (P : Submodule ℝ E) (p : 0 ≤ ε) : Both P 1 1 1 ε := by
  constructor <;> intro v <;> simp [mul_nonneg p (norm_nonneg _)]

theorem main_distance
    (a : Shadows P.subtypeₗᵢ U L ε) (b : Shadows P.subtypeₗᵢ V N ε)
    (h : ud L N ≤ δ) (v : P) :
    ‖U (v:E)-V (v:E)‖ ≤ (2*ε+δ)*‖v‖ := by
  have q := ((op L-op N).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  have t := three_distances (U (P.subtypeₗᵢ v)) (V (P.subtypeₗᵢ v))
    (P.subtypeₗᵢ (L v)) (P.subtypeₗᵢ (N v))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map] at t
  exact t.trans ((add_le_add (add_le_add (a v) q) (b v)).trans_eq (by ring))

end

theorem Both.distance (a : Both P U L R ε) (b : Both P V N T₀ ε) (p : 0 ≤ ε)
    (h : ud L N ≤ δ) (w : ud R T₀ ≤ σ) : ud U V ≤ 4*ε+δ+σ := by
  have d := (ud.nonneg _ _).trans h
  have g := (ud.nonneg _ _).trans w
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have t := main_distance a.main b.main h (P.orthogonalProjectionOnto x)
  have y := main_distance a.tail b.tail w (Pᗮ.orthogonalProjectionOnto x)
  have i := t.trans (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) (by positivity))
  have j := y.trans (mul_le_mul_of_nonneg_left (Pᗮ.norm_starProjection_apply_le x) (by positivity))
  change ‖U x-V x‖ ≤ _
  calc
    _ = ‖(U (P.starProjection x)-V (P.starProjection x))+
        (U (Pᗮ.starProjection x)-V (Pᗮ.starProjection x))‖ := by
          rw [← add_sub_add_comm,← map_add,← map_add,starProjection_add_starProjection_orthogonal]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add i j).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An orthogonal correction with exact actions on both subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

def halfGroup (P : Submodule ℝ E) : Subgroup (Rot E) :=
  subspaceGroup (fun _ : Unit => P)

omit [FiniteDimensional ℝ E] in
theorem half_action (P : Submodule ℝ E) :
    Actions (halfGroup P) (fun _ : Unit => actionAt P) :=
  actions_inside _

omit [FiniteDimensional ℝ E] in
theorem half_shadow (z : X ∈ halfGroup P) :
    Shadows P.subtypeₗᵢ X (actionAt P X) 0 :=
  (show actsInside P X from z ()).witness

omit [FiniteDimensional ℝ E] in
theorem lift_half (z : X ∈ halfGroup P) (a : ud U X ≤ σ) :
    Shadows P.subtypeₗᵢ U (actionAt P X) σ := by
  intro v
  have h : actsInside P X := z ()
  change ‖U (v:E) - (actionAt P X v : E)‖ ≤ _
  rw [← h.eq]
  exact ((op U-op X).le_opNorm (v:E)).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))

theorem terminal_correct (p : 0 ≤ ε) (tiny : 2*ε ≤ 1/2)
    (a : commError P.starProjection U ≤ ε) :
    ∃ X ∈ halfGroup P, X ∈ halfGroup Pᗮ ∧ ud U X ≤ 4*ε := by
  obtain ⟨X,v,w⟩ := summand_correction (R:=fun _ : Unit => P) (s:=univ)
    (fun _ _ _ _ => rfl) (fun _ _ => a) p (by simpa using tiny)
  have h := w () (mem_univ _)
  refine ⟨X,fun _ => acts_of_projection h,fun _ => acts_of_projection ?_,?_⟩
  · rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      mul_sub,sub_mul,mul_one,one_mul,h]
  simpa [ud] using v

omit [FiniteDimensional ℝ E] in
theorem half_joint (h : X ∈ halfGroup P) (w : X ∈ halfGroup Pᗮ)
    (a : ud U X ≤ σ) : Both P U (actionAt P X) (actionAt Pᗮ X) σ :=
  ⟨lift_half h a,lift_half w a⟩

omit [FiniteDimensional ℝ E] in
theorem half_joint_close (h : X ∈ halfGroup P) (w : X ∈ halfGroup Pᗮ)
    (a : ud U X ≤ σ) (b : ud (actionAt Pᗮ X) 1 ≤ δ) (dp : 0 ≤ δ) :
    Both P U (actionAt P X) 1 (σ+δ) :=
  ⟨shadows_relax (lift_half h a) (le_add_of_nonneg_right dp),shadows_update (lift_half w a) b⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Recording one column controls the restricted relative action of close pairs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem shadow_columns
    (a : Shadows P.subtypeₗᵢ U L σ) (b : Shadows P.subtypeₗᵢ V N σ)
    (c : ∀ x : P, ‖U (x:E)-V (x:E)‖ ≤ δ*‖x‖) (sp : 0 ≤ σ) (dp : 0 ≤ δ) :
    ud L N ≤ 2*σ+δ := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  have h := three_distances (P.subtypeₗᵢ (L v)) (P.subtypeₗᵢ (N v))
    (U (P.subtypeₗᵢ v)) (V (P.subtypeₗᵢ v))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map,norm_sub_rev (P.subtypeₗᵢ _),
    norm_sub_rev (P.subtypeₗᵢ _)] at h
  exact h.trans ((add_le_add (add_le_add (a v) (c v)) (b v)).trans_eq (by ring))

variable {I : Type} [Finite I] {s : Finset I} {f : I → Rot E} {g₀ : I → Rot P}

theorem TerminalScalar.labels (p : TerminalScalar D J P ε ρ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (b : ∀ i ∈ s, Shadows P.subtypeₗᵢ (f i) (g₀ i) σ) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (l : ℕ) :
    ∃ u : I → ℕ, (s.image u).card ≤ 2^((l+3)*finrank ℝ E) ∧
      ∀ i ∈ s, ∀ j ∈ s, u i = u j → ud (f i) (f j) ≤ ρ →
        ud (g₀ i) (g₀ j) ≤ 2*σ+(2*ε+((2:ℝ)^l)⁻¹) := by
  obtain ⟨v,h⟩ := p.base
  let g := fun i => f i (v:E)
  have n (i) (_ : i ∈ s) : ‖g i‖ ≤ 1 := by
    rw [show g i = f i (v:E) from rfl,(f i).norm_map,Submodule.norm_coe,h]
  obtain ⟨u,num,col⟩ := realization s g ((2:ℝ)^l)⁻¹
  refine ⟨u,num.trans (unit_family_cost s g n l),fun i x j y w t => ?_⟩
  exact shadow_columns (b _ x) (b _ y) (p.column (a _ x _ y) t h
    (close_in_cell (by positivity) col i x j y w)) sp (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
