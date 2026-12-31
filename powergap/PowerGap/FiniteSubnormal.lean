/- Scaled growth, diameter and localization of cyclic sections.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Witness
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.IsPerfect
public import PowerGap.RatioBetween
public import Mathlib.GroupTheory.QuotientGroup.Simple
public import Mathlib.Order.Atoms.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/- Relative growth from successive short transversals. -/
/-! Inside each left K-coset meeting S, translate a part of S H by a
conjugate of a single long element. This charges four extra letters for
a whole string of steps on which the size of S H has not doubled. -/

@[expose] public noncomputable section
namespace Growth.SeriesBlock
open Finset
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {S X : Finset G}
    {H K J : Subgroup G} {a i L m w D : ℕ} {x y z : G}

def Piece (S : Finset G) (K : Subgroup G) (y : G) : Set G :=
  {b | b ∈ S ∧ b⁻¹*y ∈ K}

def pick (C : Set G) : G := by
  classical
  exact if h : C.Nonempty then h.choose else 1

theorem pick_mem {C : Set G} (h : C.Nonempty) : pick C ∈ C := by
  classical
  unfold pick
  rw [dite_eq_left h]
  exact h.choose_spec

theorem bigger (inc : H ≤ K) (hy : (Piece S H y).Nonempty) :
    (Piece S K y).Nonempty := by
  obtain ⟨b,hb,hy⟩ := hy
  exact ⟨b,hb,inc hy⟩

theorem same_piece (h : y⁻¹*z ∈ K) : Piece S K y = Piece S K z := by
  have one {v t : G} (hv : v⁻¹*t ∈ K) : Piece S K v ⊆ Piece S K t := by
    rintro b ⟨hb,hy⟩
    exact ⟨hb,by simpa using K.mul_mem hy hv⟩
  exact Set.Subset.antisymm (one h) (one (by simpa using K.inv_mem h))

def shift (S : Finset G) (K : Subgroup G) (x y : G) : G :=
  pick (Piece S K y) * x * (pick (Piece S K y))⁻¹ * y

theorem shift_piece (hx : x ∈ K) (hy : (Piece S K y).Nonempty) :
    Piece S K (shift S K x y) = Piece S K y := by
  apply same_piece
  have e : (pick (Piece S K y))⁻¹ * y ∈ K := (pick_mem hy).2
  have f := K.mul_mem (K.inv_mem (K.mul_mem hx e)) e
  have eq : (shift S K x y)⁻¹*y =
      (x*((pick (Piece S K y))⁻¹*y))⁻¹ * ((pick (Piece S K y))⁻¹*y) := by
    unfold shift
    group
  exact eq.symm ▸ f

theorem shift_inj (hx : x ∈ K) (hy : (Piece S K y).Nonempty)
    (hz : (Piece S K z).Nonempty) (eq : shift S K x y = shift S K x z) : y = z := by
  have e : Piece S K y = Piece S K z := by
    rw [← shift_piece hx hy,eq,shift_piece hx hz]
  unfold shift at eq
  rw [e] at eq
  exact mul_left_cancel eq

variable [DecidableEq G]

theorem two (sym : ∀ t ∈ S, t⁻¹ ∈ S) (hy : y ∈ S) (hz : z ∈ S) : y⁻¹*z ∈ S^2 := by
  rw [sq]
  exact mem_mul.mpr ⟨_,sym _ hy,_,hz,rfl⟩

theorem cat {n j : ℕ} (hy : y ∈ S^n) (hz : z ∈ S^j) : y*z ∈ S^(n+j) := by
  rw [pow_add]
  exact mem_mul.mpr ⟨_,hy,_,hz,rfl⟩

theorem collide (sym : ∀ t ∈ S, t⁻¹ ∈ S) (small : ∀ h ∈ H, h ∈ S^i)
    (inc : H ≤ K) (hy : (Piece S H y).Nonempty)
    (hit : (Piece S H (shift S K x y)).Nonempty) : x ∈ S^(i+4) := by
  let b := pick (Piece S K y)
  have hb : b ∈ S := (pick_mem (bigger inc hy)).1
  obtain ⟨v,hv,mv⟩ := hy
  obtain ⟨t,ht,mt⟩ := hit
  have mh := small _ (H.mul_mem mt (H.inv_mem mv))
  have out := cat (cat (two sym hb ht) mh) (two sym hv hb)
  rw [show 2+i+2 = i+4 by omega] at out
  have e : b⁻¹*t * (t⁻¹*shift S K x y * (v⁻¹*y)⁻¹) * (v⁻¹*b) = x := by
    unfold shift b
    group
  exact e ▸ out

theorem double (sym : ∀ t ∈ S, t⁻¹ ∈ S) (small : ∀ h ∈ H, h ∈ S^i) (inc : H ≤ K)
    (hx : x ∈ K) (long : x ∉ S^(i+4))
    (inside : ∀ y ∈ X, (Piece S H y).Nonempty) :
    ∃ Y : Finset G, (∀ y ∈ Y, (Piece S K y).Nonempty) ∧ Y.card = 2*X.card := by
  let f := shift S K x
  have dis : Disjoint X (X.image f) := by
    rw [disjoint_left]
    intro y hy h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact long (collide sym small inc (inside _ hz) (inside _ hy))
  refine ⟨X ∪ X.image f,?_,?_⟩
  · intro y hy
    rcases mem_union.mp hy with h|h
    · exact bigger inc (inside _ h)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have good := bigger inc (inside _ hz)
    exact (shift_piece hx good).symm ▸ good
  have inj : Set.InjOn f (X:Set G) := by
    intro y hy z hz e
    exact shift_inj hx (bigger inc (inside _ hy)) (bigger inc (inside _ hz)) e
  rw [card_union_of_disjoint dis,card_image_of_injOn inj,two_mul]

theorem side (small : ∀ h ∈ H, h ∈ S^i)
    (hy : (Piece S H y).Nonempty) : y ∈ S^(1+i) := by
  obtain ⟨t,ht,hty⟩ := hy
  have t1 : t ∈ S^1 := by simpa
  simpa using cat t1 (small _ hty)

theorem mass (small : ∀ h ∈ H, h ∈ S^i)
    (inside : ∀ y ∈ X, (Piece S H y).Nonempty) : X.card ≤ (S^(1+i)).card :=
  card_le_card fun _ hy => side small (inside _ hy)

/-- The last subgroup at which we doubled is J. -/
def State (S : Finset G) (a : ℕ) (K : Subgroup G) : Prop :=
  ∃ (i : ℕ) (J : Subgroup G), J ≤ K ∧
    (∀ x ∈ J, x ∈ S^((a+4)*i)) ∧ (∀ x ∈ K, x ∈ S^((a+4)*i+4)) ∧
    ∃ X : Finset G, (∀ y ∈ X, (Piece S J y).Nonempty) ∧ X.card = 2^i*S.card ∧
      ∀ j ≤ i, 2^j*S.card ≤ (S^(1+(a+4)*j)).card

theorem start (one : (1:G) ∈ S) : State S a ⊥ := by
  refine ⟨0,⊥,le_rfl,?_,?_,S,?_,by simp,?_⟩
  · intro x hx
    simpa using (Subgroup.mem_bot.mp hx)
  · intro x hx
    rw [Subgroup.mem_bot.mp hx]
    exact one_mem_pow one
  · intro y hy
    exact ⟨y,hy,by simp⟩
  intro j hj
  rw [show j = 0 by omega]
  simp

theorem step (one : (1:G) ∈ S) (sym : ∀ t ∈ S, t⁻¹ ∈ S) (ih : State S a H)
    (inc : H ≤ K) (reps : ∀ x ∈ K, ∃ t ∈ S^a, t⁻¹*x ∈ H) :
    State S a K := by
  obtain ⟨i,J,jh,small,old,X,hX,sz,prev⟩ := ih
  by_cases near : ∀ x ∈ K, x ∈ S^((a+4)*i+4)
  · exact ⟨i,J,jh.trans inc,small,near,X,hX,sz,prev⟩
  push Not at near
  obtain ⟨x,hx,long⟩ := near
  obtain ⟨Y,hY,szY⟩ := double sym small (jh.trans inc) hx long hX
  have next : ∀ x ∈ K, x ∈ S^((a+4)*(i+1)) := by
    intro y hy
    obtain ⟨t,ht,u⟩ := reps y hy
    have val := cat ht (old _ u)
    rw [mul_inv_cancel_left,show a+((a+4)*i+4) = (a+4)*(i+1) by ring] at val
    exact val
  have eq : Y.card = 2^(i+1)*S.card := by rw [szY,sz,pow_succ',mul_assoc]
  refine ⟨i+1,K,le_rfl,next,fun y hy => pow_subset_pow_right one
    (Nat.le_add_right _ 4) (next y hy),Y,hY,eq,?_⟩
  intro j hj
  rcases Nat.eq_or_lt_of_le hj with rfl|lt
  · rw [← eq]
    exact mass next hY
  exact prev j (by omega)

theorem finish (one : (1:G) ∈ S) (state : State S a K)
    (room : (a+4)*w+1 ≤ D) (cap : (S^D).card < 2^w*S.card) :
    ∀ x ∈ K, x ∈ S^((a+4)*w) := by
  obtain ⟨i,J,_,_,near,X,_,_,prev⟩ := state
  have fit : i < w := by
    by_contra! le
    have inc : S^(1+(a+4)*w) ⊆ S^D := pow_subset_pow_right one (by omega)
    exact cap.not_ge ((prev w le).trans (card_le_card inc))
  have t := Nat.mul_le_mul_left (a+4) (show i+1 ≤ w from fit)
  rw [Nat.mul_succ] at t
  exact fun _ h => pow_subset_pow_right one (by omega : (a+4)*i+4 ≤ (a+4)*w) (near _ h)

end Growth.SeriesBlock
end

/- Cyclic quotients of subnormal subgroups. -/
/-! The bound applies to orders in abelianizations, independently of their ranks.
All arguments apply to arbitrary groups with a finite marking. -/

@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset BGT.Gap.Power Growth.SeriesBlock
open scoped Pointwise commutatorElement

universe u
variable {G : Type u} [Group G] {S X : Finset G}
  {H K J : Subgroup G} {a i L m w D : ℕ} {x y z g : G}

/-- Every element of each subnormal subgroup has order at most m in its abelianization. -/
def Bound (G : Type u) [Group G] (m : ℕ) : Prop :=
  ∀ K : Subgroup G, K.IsSubnormal → ∀ x ∈ K, ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p ∈ ⁅K,K⁆

theorem one_iff : Bound G 1 ↔ ∀ K : Subgroup G, K.IsSubnormal → Group.IsPerfect K := by
  constructor
  · intro b K h
    apply Subgroup.isPerfect_iff.mpr
    apply le_antisymm (Subgroup.commutator_le_of_le le_rfl le_rfl)
    intro x hx
    obtain ⟨p,hp,le,mem⟩ := b K h x hx
    rwa [show p = 1 by omega,pow_one] at mem
  intro h K sub x hx
  exact ⟨1,by decide,le_rfl,by rwa [pow_one,Subgroup.isPerfect_iff.mp (h K sub)]⟩

theorem cyclic_derived (norm : K ≤ Subgroup.normalizer H) (hg : g ∈ K)
    (gen : ∀ x ∈ K, ∃ i : ℤ, (g^i)⁻¹*x ∈ H) : ⁅K,K⁆ ≤ H := by
  have stable := Subgroup.le_normalizer_iff.mp norm
  have prod {x y : G} {i j : ℤ} (hi : (g^i)⁻¹*x ∈ H) (hj : (g^j)⁻¹*y ∈ H) :
      (g^(i+j))⁻¹*(x*y) ∈ H := by
    have s := stable _ (K.inv_mem (K.zpow_mem hg j)) _ hi
    have e : (g^(i+j))⁻¹*(x*y) =
        ((g^j)⁻¹*((g^i)⁻¹*x)*((g^j)⁻¹)⁻¹) * ((g^j)⁻¹*y) := by
      rw [zpow_add]
      group
    rw [e]
    exact H.mul_mem s hj
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨i,hi⟩ := gen _ hx
  obtain ⟨j,hj⟩ := gen _ hy
  have q := prod hj hi
  rw [add_comm j i] at q
  have v := stable _ (K.zpow_mem hg (i+j)) _ (H.mul_mem (prod hi hj) (H.inv_mem q))
  have e : ⁅x,y⁆ = g^(i+j)*(((g^(i+j))⁻¹*(x*y))*((g^(i+j))⁻¹*(y*x))⁻¹)*(g^(i+j))⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [e]
  exact v

variable [DecidableEq G]

theorem representatives (b : Bound G m) (pos : 0 < m) (one : (1:G) ∈ S)
    (sub : K.IsSubnormal) (norm : K ≤ Subgroup.normalizer H)
    (step : StepAt (S^L) H K) : ∀ x ∈ K, ∃ t ∈ S^(L*m), t⁻¹*x ∈ H := by
  intro x hx
  rcases step with all | ⟨g,mg,hg,gen⟩
  · obtain ⟨t,ht,_,v⟩ := all _ hx
    exact ⟨t,pow_subset_pow_right one (Nat.le_mul_of_pos_right L pos) ht,v⟩
  obtain ⟨p,hp,le,mem⟩ := b K sub g hg
  have per := cyclic_derived norm hg gen mem
  obtain ⟨z,hz⟩ := gen x hx
  let j := (z % (p:ℤ)).toNat
  have nn : 0 ≤ z % (p:ℤ) := Int.emod_nonneg _ (by omega)
  have lt : j < p := (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos _ (by omega))
  have e : g^z = g^j*(g^p)^(z/(p:ℤ)) := by
    rw [← zpow_natCast g j,← zpow_natCast g p,← zpow_mul,← zpow_add]
    unfold j
    rw [Int.toNat_of_nonneg nn,Int.emod_add_mul_ediv]
  have t : g^j ∈ S^(L*m) := by
    rw [pow_mul]
    exact pow_subset_pow_right (one_mem_pow one) (lt.le.trans le) (pow_mem_pow mg)
  refine ⟨_,t,?_⟩
  have h := H.mul_mem (H.zpow_mem per (z/(p:ℤ))) hz
  rw [e,mul_inv_rev,← mul_assoc,mul_inv_cancel_left] at h
  exact h

theorem blocks (b : Bound G m) (pos : 0 < m) (one : (1:G) ∈ S)
    (sym : ∀ t ∈ S, t⁻¹ ∈ S) (series : SeriesAt (S^L) K) (sub : K.IsSubnormal) :
    State S (L*m) K := by
  induction series with
  | start => exact start one
  | @step H K _ inc norm w ih =>
    have e := (Subgroup.normal_subgroupOf_iff_le_normalizer inc).mpr norm
    exact step one sym (ih (.step H K inc sub e)) inc (representatives b pos one sub norm w)

theorem cover (b : Bound G m) (pos : 0 < m) (one : (1:G) ∈ S)
    (sym : ∀ t ∈ S, t⁻¹ ∈ S) (series : SeriesAt (S^L) ⊤)
    (room : (L*m+4)*w+1 ≤ D) (cap : (S^D).card < 2^w*S.card) :
    ∀ x : G, x ∈ S^((L*m+4)*w) :=
  fun x => finish one (blocks b pos one sym series .top) room cap x (Subgroup.mem_top x)

end Growth.SubnormalBound
end

/- Transversal lengths and relative volume at a real radius. -/
/-! The radius for the structural theorem is divided by the bound on
orders in subnormal abelianizations. The test of volume uses the full
outer radius. The implicit constants are independent of this bound. -/

@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {m n L w D : ℕ} {α β c d R T t q r : ℝ}

/-- Use a positive lower cutoff even when the ratio is less than one. -/
def height (t : ℝ) : ℝ := max 1 (log t)

theorem threshold (hp : 0 < β) (cp : 0 < c) :
    ∃ T d : ℝ, 0 < d ∧ d ≤ c ∧ d < 1/4 ∧
      (∀ t ≥ T, Ready β c t) ∧
      ∀ {α t : ℝ}, 0 < α → α ≤ β → 0 < t → t < T → d*(height t)^α < 1/4 := by
  obtain ⟨T,good⟩ := eventually_atTop.mp (eventually_ready (c := c) hp)
  have p := (good T le_rfl).logR
  have lp : 0 < log T := zero_lt_one.trans_le p
  let d := min c (1/(8*(log T)^β))
  have pos : 0 < d := by unfold d; positivity
  have small : d*(log T)^β ≤ 1/8 := by
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (log T)^β)).trans
    have h : 0 < (log T)^β := by positivity
    exact le_of_eq (by field_simp)
  have a := le_mul_of_one_le_right pos.le (one_le_rpow p hp.le)
  refine ⟨T,d,pos,min_le_left _ _,by linarith,good,?_⟩
  intro α t ap ab tp tt
  have b : height t ≤ log T := max_le p (log_le_log tp tt.le)
  have e : 0 ≤ height t := zero_le_one.trans (le_max_left _ _)
  have l := (rpow_le_rpow e b ap.le).trans (rpow_le_rpow_of_exponent_le p ab)
  exact (mul_le_mul_of_nonneg_left l pos.le).trans_lt (by linarith only [small])

theorem room_base (lp : 2 ≤ L) (wl : w ≤ L) :
    (L+4)*w+1 ≤ 50*L^9 := by
  have a : 1 ≤ L := by omega
  have b := Nat.pow_le_pow_right a (show (2:ℕ) ≤ 9 by decide)
  have h := Nat.mul_le_mul_left (L+4) wl
  have j := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L
  linarith only [b,h,j,lp]

theorem room_scaled (pos : 0 < m) (qt : (m:ℝ)*t = q)
    (tp : 0 ≤ t) (lp : 2 ≤ L) (wl : w ≤ L) (fits : 50*L^9 ≤ ⌊t⌋₊) :
    (L*m+4)*w+1 ≤ ⌊q⌋₊ := by
  have l : (L*m+4)*w+1 ≤ m*((L+4)*w+1) := by
    have a := Nat.le_mul_of_pos_left w pos
    linarith only [a,pos]
  apply (l.trans (Nat.mul_le_mul_left m ((room_base lp wl).trans fits))).trans
  apply Nat.le_floor
  rw [Nat.cast_mul,← qt]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le tp) (Nat.cast_nonneg _)

theorem count_ratio (A : Finset G) (q : ℝ) :
    (ball A q).card < 2^(⌊2*logRatio A q⌋₊+1)*(marking A).card := by
  have p : 0 < ((marking A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit A⟩)
  have a := count_cap (logRatio A q)
  rw [logRatio,exp_log (div_pos (ball_pos A q) p)] at a
  exact_mod_cast (div_lt_iff₀ p).mp a

theorem ratio_mono (A : Finset G) (le : t ≤ q) : logRatio A t ≤ logRatio A q := by
  have p : 0 < ((marking A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit A⟩)
  exact log_le_log (div_pos (ball_pos A t) p)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (ball_mono A le))) p.le)

theorem ratio_nonneg (A : Finset G) (big : 1 ≤ q) : 0 ≤ logRatio A q := by
  classical
  have p : 0 < ((marking A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit A⟩)
  apply log_nonneg
  apply (one_le_div p).mpr
  apply Nat.cast_le.mpr
  apply card_le_card
  simpa [ball] using (ball_mono A big : ball A 1 ⊆ ball A q)

theorem square (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 ≤ q) (cap : logRatio A q < 1/4) : ∀ x : G, x ∈ ball A (2:ℕ) := by
  classical
  obtain ⟨F,inst,e,S,s,g,b⟩ := small_model A top
  have h := small_cover s big ((model_ratio A e b q).le.trans_lt cap)
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [← b]
  exact mem_image_of_mem e (h y (by rw [g];trivial))

end Growth.SubnormalBound
end

/- Growth up to diameter with arbitrary subnormal abelianizations. -/
/-! A uniform transfer from the certified relative series theorem. The parameter
m is inside the logarithm, multiplying the inner radius. -/

@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {m n L w D : ℕ} {α β c d R T t q r : ℝ}

theorem long_cover (pos : 0 < m) (b : Bound G m)
    (cert : RelativeCertificate.{u} α c) (ab : α ≤ β)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 < q) (qt : (m:ℝ)*t = q) (h : Ready β c t)
    (cap : logRatio A q ≤ c*(log t)^α) :
    ∃ j : ℕ, (j:ℝ) < q ∧ ∀ x, x ∈ ball A j := by
  classical
  have tp : 2 ≤ t := by linarith only [h.large]
  have tq : t ≤ q := by
    rw [← qt]
    exact le_mul_of_one_le_left (by linarith) (by exact_mod_cast pos)
  have seri := (cert.small A top tp ((ratio_mono A tq).trans cap)).series
  let L := witness t
  let w := ⌊2*logRatio A q⌋₊+1
  have le : w ≤ L := by
    have v := cap.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le h.logR ab) cert.positive.le)
    have nn := ratio_nonneg A (by linarith : 1 ≤ q)
    unfold L
    rw [witness_eq h.large]
    apply Nat.le_floor
    unfold w
    push_cast
    linarith only [v,h.room,Nat.floor_le (by linarith : 0 ≤ 2*logRatio A q)]
  have fit : 50*L^9 ≤ ⌊t⌋₊ := by
    unfold L
    rw [witness_eq h.large]
    exact h.fit
  have room := room_scaled pos qt (by linarith : 0 ≤ t)
    (show 2 ≤ L from le_max_left _ _) le fit
  have seq : SeriesAt ((marking A)^L) ⊤ := by simpa [ball,L] using seri
  have ready := cover b pos (mark_unit A) (mark_inv A) seq room (count_ratio A q)
  have lt : (L*m+4)*w < ⌊q⌋₊ := room
  have real_lt := (Nat.cast_lt (α := ℝ)).mpr lt
  refine ⟨(L*m+4)*w,real_lt.trans_le (Nat.floor_le (by linarith)),?_⟩
  simpa only [ball,Nat.floor_natCast] using ready

def Early (α d : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] {m : ℕ}, 0 < m → Bound G m →
    ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
      ∀ {q : ℝ}, 2 < q → logRatio A q ≤ d*(height (q/m))^α →
        ∃ j : ℕ, (j:ℝ) < q ∧ ∀ x, x ∈ ball A j

theorem early_all (hp : 0 < β) (cp : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧
      ∀ {α : ℝ}, 0 < α → α ≤ β → RelativeCertificate.{u} α c → Early.{u} α d := by
  obtain ⟨T,d,dp,dc,dl,good,short⟩ := threshold hp cp
  refine ⟨d,dp,dl,?_⟩
  intro α ap ab cert G _ m pos b A top q big cap
  have pm : 0 < (m:ℝ) := by exact_mod_cast pos
  have tp := div_pos (by linarith : 0 < q) pm
  rcases lt_or_ge (q/m) T with sm|lg
  · have low := cap.trans_lt (short ap ab tp sm)
    exact ⟨2,by simpa using big,square A top big.le low⟩
  have h := good _ lg
  rw [height,max_eq_right h.logR] at cap
  exact long_cover pos b cert ab A top big (mul_div_cancel₀ q pm.ne') h
    (cap.trans (mul_le_mul_of_nonneg_right dc (rpow_nonneg (zero_le_one.trans h.logR) _)))

theorem relative (h : Early.{u} α d) (pos : 0 < m) (b : Bound G m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (hR : 2*r < R)
    (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    d*(height (R/r/m))^α < between A r R := by
  have p : 0 < r := zero_lt_one.trans_le hr
  have big := (lt_div_iff₀ p).mpr hR
  apply lt_of_not_ge
  intro cap
  have im := (remark_ratio A hr (by linarith : 0 ≤ R)).trans cap
  obtain ⟨j,lt,all⟩ := h pos b _ (gen_ball A top hr) big im
  have z : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have bd := diam_of_cover A (mul_nonneg p.le z) (fun x => remark_ball A hr z (all x))
  have cost := (lt_div_iff₀ p).mp lt
  rw [mul_comm] at cost
  exact cost.not_ge (endpt.trans bd)

end Growth.SubnormalBound
end

/- Absolute growth and the relative diameter inequality. -/
@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {m n L w D : ℕ} {α β c d R T t q r : ℝ}

theorem absolute (h : Early.{u} α d) (dl : d < 1/4)
    (pos : 0 < m) (b : Bound G m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 1 ≤ R) (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    d*(height (R/m))^α < log ((ball A R).card:ℝ) := by
  classical
  have : Nontrivial G := by
    by_contra! u
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp (ball_pos A 0))
    have z := diam_of_cover A (le_refl (0:ℝ)) (fun x => by rwa [Subsingleton.elim x y])
    linarith
  rcases le_or_gt R 2 with small|large
  · have mp : (1:ℝ) ≤ m := by exact_mod_cast pos
    have pm := zero_lt_one.trans_le mp
    have hp : 0 < R/m := div_pos (zero_lt_one.trans_le big) pm
    have low : R/m ≤ 2 := (div_le_iff₀ pm).mpr (by linarith)
    have lm : log (R/m) ≤ 1 := (log_le_sub_one_of_pos hp).trans (by linarith)
    rw [height,max_eq_left lm,one_rpow,mul_one]
    have two : (1:ℝ)/4 ≤ log 2 := by
      linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    exact dl.trans_le (two.trans (log_le_log (by norm_num) (ball_two top big)))
  have hr := relative h pos b A top (le_refl (1:ℝ)) (by linarith : 2*1 < R) endpt
  rw [div_one,between] at hr
  have lb := ball_two top (le_refl (1:ℝ))
  apply hr.trans_le
  exact log_le_log (div_pos (ball_pos _ _) (ball_pos _ _))
    (div_le_self (ball_pos A R).le (by linarith))

theorem invert {M : ℝ} (dp : 0 < d) (ap : 0 < α) (tp : 0 < t)
    (h : d*(height t)^α < M) : t < exp ((M/d)^(1/α)) := by
  have a : 0 ≤ height t := zero_le_one.trans (le_max_left _ _)
  have v := (lt_div_iff₀ dp).mpr ((mul_comm _ _).le.trans_lt h)
  have u := rpow_lt_rpow (rpow_nonneg a α) v (by positivity : 0 < 1/α)
  rw [← rpow_mul a,mul_one_div_cancel ap.ne',rpow_one] at u
  exact (log_lt_iff_lt_exp tp).mp ((le_max_right _ _).trans_lt u)

theorem ratio_ceiling [Finite G] (A : Finset G) (r R : ℝ) :
    between A r R ≤ log ((Nat.card G:ℝ)/(ball A r).card) := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact log_le_log (div_pos (ball_pos A R) (ball_pos A r))
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (ball_pos A r).le)

theorem diameter [Finite G] (h : Early.{u} α d) (dp : 0 < d) (ap : 0 < α)
    (pos : 0 < m) (b : Bound G m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (big : 2*r < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
      m*r*exp ((log ((Nat.card G:ℝ)/(ball A r).card) / d)^(1/α)) := by
  let D : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have rp := zero_lt_one.trans_le hr
  have pm : 0 < (m:ℝ) := by exact_mod_cast pos
  have tp : 0 < D/r/m := div_pos (div_pos (by unfold D; linarith) rp) pm
  have l := (relative h pos b A top hr big le_rfl).trans_le (ratio_ceiling A r D)
  have t := invert dp ap tp l
  have f := (div_lt_iff₀ rp).mp ((div_lt_iff₀ pm).mp t)
  rw [mul_assoc,mul_comm] at f
  exact f

theorem diameter_generators [Finite G] (h : Early.{u} α d) (dp : 0 < d) (ap : 0 < α)
    (pos : 0 < m) (b : Bound G m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
      m*exp ((log ((Nat.card G:ℝ)/A.card) / d)^(1/α)) := by
  classical
  let D : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have ne : 0 < A.card := by
    by_contra! z
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero z)
    have bot : (⊥ : Subgroup G) = ⊤ := by simpa [emp] using top
    have f := diam_of_cover A (le_refl (0:ℝ)) (fun x => by
      have mem : x ∈ (⊥ : Subgroup G) := by rw [bot];trivial
      simp [ball,Subgroup.mem_bot.mp mem])
    linarith
  have rp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr ne
  have le : (A.card:ℝ) ≤ (ball A 1).card := by
    simpa [ball] using (Nat.cast_le (α := ℝ)).mpr (card_le_card (mark_sub A))
  have size : log ((Nat.card G:ℝ)/(ball A 1).card) ≤ log ((Nat.card G:ℝ)/A.card) :=
    log_le_log (div_pos (Nat.cast_pos.mpr Nat.card_pos) (ball_pos _ _))
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) rp le)
  have l := (relative h pos b A top (le_refl (1:ℝ)) (by simpa using big) le_rfl).trans_le
    ((ratio_ceiling A 1 D).trans size)
  rw [div_one] at l
  have pm : 0 < (m:ℝ) := by exact_mod_cast pos
  have dp' : 0 < D := by unfold D; linarith
  have t := invert dp ap (div_pos dp' pm) l
  rw [mul_comm]
  exact (div_lt_iff₀ pm).mp t

end Growth.SubnormalBound
end

/- The anabelian special case of the subnormal growth estimates. -/
/-! A composition factor of a finite group is a nontrivial simple
quotient of a subnormal subgroup. This definition uses that description
directly, with no reference to a particular composition series. -/

@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {m n L w D : ℕ} {α β c d R T t q r : ℝ}

def Anabelian (G : Type u) [Group G] : Prop :=
  ∀ K : Subgroup G, K.IsSubnormal →
    ∀ N : Subgroup K, ∀ [N.Normal], IsSimpleGroup (K ⧸ N) → ¬ IsMulCommutative (K ⧸ N)

theorem anabelian_iff [Finite G] : Anabelian G ↔ Bound G 1 := by
  rw [one_iff]
  constructor
  · intro h K sub
    apply Group.isPerfect_def.mpr
    rcases eq_top_or_exists_le_coatom (commutator K) with eq|⟨N,co,le⟩
    · exact eq
    have : N.Normal := Subgroup.Normal.of_commutator_le K le
    exact False.elim (h K sub N (Group.isSimpleGroup_of_isCoatom co)
      (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le))
  intro h K sub N _ simple
  have : Group.IsPerfect K := h K sub
  exact Group.IsPerfect.not_isMulCommutative (K ⧸ N)

/-- A single coefficient for all the groups, markings and radii. -/
structure Estimates (α d : ℝ) : Prop where
  exponent : 0 < α
  positive : 0 < d
  small : d < 1/4
  early : Early.{u} α d

theorem transfer (hp : 0 < β) (cp : 0 < c)
    (given : ∀ α : ℝ, 0 < α → α ≤ β → RelativeCertificate.{u} α c) :
    ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{u} α d := by
  obtain ⟨d,dp,small,h⟩ := early_all.{u} hp cp
  exact ⟨d,dp,fun α ap ab => ⟨ap,dp,small,h ap ab (given α ap ab)⟩⟩

theorem anabelian_relative [Finite G] (h : Estimates.{u} α d)
    (b : Anabelian G) (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (hR : 2*r < R)
    (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    d*(log (R/r))^α < between A r R := by
  have l := relative h.early (by decide : 0 < 1) (anabelian_iff.mp b) A top hr hR endpt
  rw [Nat.cast_one,div_one] at l
  have p : 0 < r := by linarith
  have t : 1 ≤ R/r := (le_div_iff₀ p).mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (log_nonneg t) (le_max_right _ _) h.exponent.le) h.positive.le).trans_lt l

theorem anabelian_absolute [Finite G] (h : Estimates.{u} α d)
    (b : Anabelian G) (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 1 ≤ R) (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    d*(log R)^α < log ((ball A R).card:ℝ) := by
  have l := absolute h.early h.small (by decide : 0 < 1) (anabelian_iff.mp b) A top big endpt
  rw [Nat.cast_one,div_one] at l
  exact (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (log_nonneg big) (le_max_right _ _) h.exponent.le) h.positive.le).trans_lt l

theorem anabelian_diameter [Finite G] (h : Estimates.{u} α d)
    (b : Anabelian G) (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
      (d⁻¹ * log ((Nat.card G:ℝ)/A.card))^(1/α) := by
  have l := diameter_generators h.early h.positive h.exponent
    (by decide : 0 < 1) (anabelian_iff.mp b) A top big
  rw [Nat.cast_one,one_mul,div_eq_inv_mul _ d] at l
  exact (log_lt_iff_lt_exp (by linarith)).mpr l

end Growth.SubnormalBound
end

/- Locating a large cyclic section when a ball grows slowly. -/
@[expose] public noncomputable section
namespace Growth.LocalSections
open Finset BGT.Gap.Power Growth.SeriesBlock
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {S U V : Finset G}
  {H K : Subgroup G} {m L w D : ℕ} {g : G}

/-- Only the kernels contained in the specified set count. -/
def Local (U : Finset G) (m : ℕ) : Prop :=
  ∀ K : Subgroup G, K.IsSubnormal → ∀ N : Subgroup K, ∀ [N.Normal],
    IsCyclic (K ⧸ N) → (∀ x ∈ N, (x:G) ∈ U) → Nat.card (K ⧸ N) ≤ m

theorem smaller (b : Local U m) (inc : V ⊆ U) : Local V m :=
  fun K s N _ cyc inside => b K s N cyc (fun _ h => inc (inside _ h))

theorem cyclic_step (hg : g ∈ K) (gen : ∀ x ∈ K, ∃ i : ℤ, (g^i)⁻¹*x ∈ H)
    [(H.subgroupOf K).Normal] : IsCyclic (K ⧸ H.subgroupOf K) := by
  let z : K := ⟨g,hg⟩
  let f := QuotientGroup.mk' (H.subgroupOf K)
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨f z,top_unique ?_⟩
  intro y _
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf K) y
  obtain ⟨i,hi⟩ := gen x x.property
  refine Subgroup.mem_zpowers_iff.mpr ⟨i,?_⟩
  have h : f ((z^i)⁻¹*x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (show (z^i)⁻¹*x ∈ H.subgroupOf K from hi)
  rw [map_mul,map_inv,map_zpow,inv_mul_eq_one] at h
  exact h

variable [Finite G] [DecidableEq G]

theorem representatives (b : Local U m) (pos : 0 < m) (one : (1:G) ∈ S)
    (sub : K.IsSubnormal) (inc : H ≤ K) (norm : K ≤ Subgroup.normalizer H)
    (inside : ∀ x ∈ H, x ∈ U)
    (step : StepAt (S^L) H K) : ∀ x ∈ K, ∃ t ∈ S^(L*m), t⁻¹*x ∈ H := by
  intro x hx
  rcases step with all | ⟨g,mg,hg,gen⟩
  · obtain ⟨t,ht,_,v⟩ := all _ hx
    exact ⟨t,pow_subset_pow_right one (Nat.le_mul_of_pos_right L pos) ht,v⟩
  have norm' := (Subgroup.normal_subgroupOf_iff_le_normalizer inc).mpr norm
  let p := Nat.card (K ⧸ H.subgroupOf K)
  have hp : 0 < p := Nat.card_pos
  have le : p ≤ m := b K sub (H.subgroupOf K) (cyclic_step hg gen) (fun _ h => inside _ h)
  let v : K := ⟨g,hg⟩
  have per : g^p ∈ H := by
    change v^p ∈ H.subgroupOf K
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  obtain ⟨z,hz⟩ := gen x hx
  let j := (z % (p:ℤ)).toNat
  have nn : 0 ≤ z % (p:ℤ) := Int.emod_nonneg _ (by omega)
  have lt : j < p := (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos _ (by omega))
  have e : g^z = g^j*(g^p)^(z/(p:ℤ)) := by
    rw [← zpow_natCast g j,← zpow_natCast g p,← zpow_mul,← zpow_add]
    unfold j
    rw [Int.toNat_of_nonneg nn,Int.emod_add_mul_ediv]
  have t : g^j ∈ S^(L*m) := by
    rw [pow_mul]
    exact pow_subset_pow_right (one_mem_pow one) (lt.le.trans le) (pow_mem_pow mg)
  refine ⟨_,t,?_⟩
  have h := H.mul_mem (H.zpow_mem per (z/(p:ℤ))) hz
  rw [e,mul_inv_rev,← mul_assoc,mul_inv_cancel_left] at h
  exact h

theorem blocks (b : Local (S^D) m) (pos : 0 < m) (one : (1:G) ∈ S)
    (sym : ∀ t ∈ S, t⁻¹ ∈ S)
    (room : (L*m+4)*w+1 ≤ D) (cap : (S^D).card < 2^w*S.card)
    (series : SeriesAt (S^L) K) (sub : K.IsSubnormal) :
    State S (L*m) K := by
  induction series with
  | start => exact start one
  | @step H K _ inc norm w' ih =>
    have e := (Subgroup.normal_subgroupOf_iff_le_normalizer inc).mpr norm
    have prev := ih (.step H K inc sub e)
    have inside : ∀ x ∈ H, x ∈ S^D :=
      fun x h => pow_subset_pow_right one (by omega : (L*m+4)*w ≤ D)
        (finish one prev room cap x h)
    exact step one sym prev inc (representatives b pos one sub inc norm inside w')

theorem cover (b : Local (S^D) m) (pos : 0 < m) (one : (1:G) ∈ S)
    (sym : ∀ t ∈ S, t⁻¹ ∈ S) (series : SeriesAt (S^L) ⊤)
    (room : (L*m+4)*w+1 ≤ D) (cap : (S^D).card < 2^w*S.card) :
    ∀ x : G, x ∈ S^((L*m+4)*w) :=
  fun x => finish one (blocks b pos one sym room cap series .top) room cap x (Subgroup.mem_top x)

end Growth.LocalSections
end

/- A sharper relative theorem with the cyclic obstruction localized at the ball. -/
@[expose] public noncomputable section
namespace Growth.LocalSections
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open Growth.SubnormalBound (height threshold room_scaled count_ratio ratio_mono ratio_nonneg square)
open scoped Pointwise
universe u
variable {G : Type u} [Group G] {m n L w D : ℕ} {α β c d R T t q r : ℝ}

theorem long_cover [Finite G] (A : Finset G) (pos : 0 < m) (b : Local (ball A q) m)
    (cert : RelativeCertificate.{u} α c) (ab : α ≤ β)
    (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 < q) (qt : (m:ℝ)*t = q) (h : Ready β c t)
    (cap : logRatio A q ≤ c*(log t)^α) :
    ∃ j : ℕ, (j:ℝ) < q ∧ ∀ x, x ∈ ball A j := by
  classical
  have tp : 2 ≤ t := by linarith only [h.large]
  have tq : t ≤ q := by
    rw [← qt]
    exact le_mul_of_one_le_left (by linarith) (by exact_mod_cast pos)
  have seri := (cert.small A top tp ((ratio_mono A tq).trans cap)).series
  let L := witness t
  let w := ⌊2*logRatio A q⌋₊+1
  have le : w ≤ L := by
    have v := cap.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le h.logR ab) cert.positive.le)
    have nn := ratio_nonneg A (by linarith : 1 ≤ q)
    unfold L
    rw [witness_eq h.large]
    apply Nat.le_floor
    unfold w
    push_cast
    linarith only [v,h.room,Nat.floor_le (by linarith : 0 ≤ 2*logRatio A q)]
  have fit : 50*L^9 ≤ ⌊t⌋₊ := by
    unfold L
    rw [witness_eq h.large]
    exact h.fit
  have room := room_scaled pos qt (by linarith : 0 ≤ t)
    (show 2 ≤ L from le_max_left _ _) le fit
  have seq : SeriesAt ((marking A)^L) ⊤ := by simpa [ball,L] using seri
  have ready := cover b pos (mark_unit A) (mark_inv A) seq room (count_ratio A q)
  have lt : (L*m+4)*w < ⌊q⌋₊ := room
  have real_lt := (Nat.cast_lt (α := ℝ)).mpr lt
  refine ⟨(L*m+4)*w,real_lt.trans_le (Nat.floor_le (by linarith)),?_⟩
  simpa only [ball,Nat.floor_natCast] using ready

def Early (α d : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] {m : ℕ}, 0 < m →
    ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
      ∀ {q : ℝ}, 2 < q → Local (ball A q) m → logRatio A q ≤ d*(height (q/m))^α →
        ∃ j : ℕ, (j:ℝ) < q ∧ ∀ x, x ∈ ball A j

theorem early_all (hp : 0 < β) (cp : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧
      ∀ {α : ℝ}, 0 < α → α ≤ β → RelativeCertificate.{u} α c → Early.{u} α d := by
  obtain ⟨T,d,dp,dc,dl,good,short⟩ := threshold hp cp
  refine ⟨d,dp,dl,?_⟩
  intro α ap ab cert G _ _ m pos A top q big b cap
  have pm : 0 < (m:ℝ) := by exact_mod_cast pos
  have tp := div_pos (by linarith : 0 < q) pm
  rcases lt_or_ge (q/m) T with sm|lg
  · have low := cap.trans_lt (short ap ab tp sm)
    exact ⟨2,by simpa using big,square A top big.le low⟩
  have h := good _ lg
  rw [height,max_eq_right h.logR] at cap
  exact long_cover A pos b cert ab top big (mul_div_cancel₀ q pm.ne') h
    (cap.trans (mul_le_mul_of_nonneg_right dc (rpow_nonneg (zero_le_one.trans h.logR) _)))

theorem relative [Finite G] (h : Early.{u} α d) (pos : 0 < m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (b : Local (ball A R) m) (hr : 1 ≤ r) (hR : 2*r < R)
    (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    d*(height (R/r/m))^α < between A r R := by
  have p : 0 < r := zero_lt_one.trans_le hr
  have big := (lt_div_iff₀ p).mpr hR
  apply lt_of_not_ge
  intro cap
  have im := (remark_ratio A hr (by linarith : 0 ≤ R)).trans cap
  have inc := remark_ball A hr (div_nonneg (by linarith : 0 ≤ R) p.le)
  rw [mul_div_cancel₀ _ p.ne'] at inc
  obtain ⟨j,lt,all⟩ := h pos _ (gen_ball A top hr) big (smaller b inc) im
  have z : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have bd := diam_of_cover A (mul_nonneg p.le z) (fun x => remark_ball A hr z (all x))
  have cost := (lt_div_iff₀ p).mp lt
  rw [mul_comm] at cost
  exact cost.not_ge (endpt.trans bd)

theorem absolute [Finite G] (h : Early.{u} α d) (dl : d < 1/4)
    (pos : 0 < m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (b : Local (ball A R) m) (big : 1 ≤ R) (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    d*(height (R/m))^α < log ((ball A R).card:ℝ) := by
  classical
  have : Nontrivial G := by
    by_contra! u
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp (ball_pos A 0))
    have z := diam_of_cover A (le_refl (0:ℝ)) (fun x => by rwa [Subsingleton.elim x y])
    linarith
  rcases le_or_gt R 2 with small|large
  · have mp : (1:ℝ) ≤ m := by exact_mod_cast pos
    have pm := zero_lt_one.trans_le mp
    have hp : 0 < R/m := div_pos (zero_lt_one.trans_le big) pm
    have low : R/m ≤ 2 := (div_le_iff₀ pm).mpr (by linarith)
    have lm : log (R/m) ≤ 1 := (log_le_sub_one_of_pos hp).trans (by linarith)
    rw [height,max_eq_left lm,one_rpow,mul_one]
    have two : (1:ℝ)/4 ≤ log 2 := by
      linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    exact dl.trans_le (two.trans (log_le_log (by norm_num) (ball_two top big)))
  have hr := relative h pos A top b (le_refl (1:ℝ)) (by linarith : 2*1 < R) endpt
  rw [div_one,between] at hr
  have lb := ball_two top (le_refl (1:ℝ))
  apply hr.trans_le
  exact log_le_log (div_pos (ball_pos _ _) (ball_pos _ _))
    (div_le_self (ball_pos A R).le (by linarith))

structure Estimates (α d : ℝ) : Prop where
  exponent : 0 < α
  positive : 0 < d
  small : d < 1/4
  early : Early.{u} α d

theorem transfer (hp : 0 < β) (cp : 0 < c)
    (given : ∀ α : ℝ, 0 < α → α ≤ β → RelativeCertificate.{u} α c) :
    ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{u} α d := by
  obtain ⟨d,dp,small,h⟩ := early_all.{u} hp cp
  exact ⟨d,dp,fun α ap ab => ⟨ap,dp,small,h ap ab (given α ap ab)⟩⟩

theorem obstruction [Finite G] (est : Estimates.{u} α d) (pos : 0 < m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (hR : 2*r < R)
    (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ))
    (cap : between A r R ≤ d*(height (R/r/m))^α) :
    ∃ K : Subgroup G, K.IsSubnormal ∧ ∃ (N : Subgroup K) (_ : N.Normal),
      IsCyclic (K ⧸ N) ∧ (∀ x ∈ N, (x:G) ∈ ball A R) ∧ m < Nat.card (K ⧸ N) := by
  by_contra! no
  exact cap.not_gt (relative est.early pos A top no hr hR endpt)

end Growth.LocalSections
end
