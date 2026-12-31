/- Finding a nontrivial normal subgroup of controlled width.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NormalSeeds
public import PowerGap.NormalDepth
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import PowerGap.FiniteSubnormal
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import GrowthGap.RelativeImage
public import Mathlib.GroupTheory.QuotientGroup.Basic

/- A nontrivial abelian normal subgroup with generators in a short ball.
The input bounds only the ratio of the two ball sizes. -/
@[expose] public noncomputable section

namespace Growth.NormalInside
open BGT.Gap BGT.Walks NormalMinimal NormalRelative NormalShort NormalSum NormalPush
open Subgroup Finset
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S X : Finset G}
    {N : Subgroup G} {a w D b : ℕ}

def shortAbelian (S : Finset G) (d : ℕ) : Prop :=
  ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ⁅A,A⁆ = ⊥ ∧
    ∃ T : Finset G, T ⊆ S^d ∧ gen T = A

theorem small (wp : 0 < w) : ∃ n : ℕ, Budget w n (1600*w^8) ∧ NormalShort.radius w n ≤ 24*w^4 := by
  obtain ⟨n,b,c⟩ := NormalResult.dyadic wp
  have a : NormalShort.radius w (2*n) ≤ 192*w^7 := by
    have e : 8^(2*n) = (2^n)^6 := by
      rw [← pow_mul,show n*6=3*(2*n) by omega,pow_mul 2 3 (2*n)]
      rfl
    rw [NormalShort.radius,e]
    exact (Nat.mul_le_mul (by omega : 2*w+1 ≤ 3*w) (Nat.pow_le_pow_left c 6)).trans_eq (by ring)
  have l : w ≤ w^7 := Nat.le_self_pow (by decide : 7 ≠ 0) _
  have p : w^7 ≤ w^8 := Nat.pow_le_pow_right wp (by decide)
  have d : (2*w+4*NormalShort.radius w (2*n))*w ≤ 770*w^8 :=
    (Nat.mul_le_mul_right w (by omega : 2*w+4*NormalShort.radius w (2*n) ≤ 770*w^7)).trans_eq (by ring)
  have f : 2^n*NormalShort.radius w (2*n) ≤ 384*w^8 := (Nat.mul_le_mul c a).trans_eq (by ring)
  refine ⟨n,⟨b,by omega,by omega⟩,?_⟩
  have eq : 8^n = (2^n)^3 := by
    rw [← pow_mul,mul_comm n 3,pow_mul 2 3 n]
    rfl
  rw [NormalShort.radius,eq]
  exact (Nat.mul_le_mul (by omega : 2*w+1 ≤ 3*w) (Nat.pow_le_pow_left c 3)).trans_eq (by ring)

theorem whole (s : Alphabet S) (wp : 0 < w) (h : (S^(1600*w^8)).card < 2^w)
    [(gen S).Normal] (hn : Nil (gen S)) (ne : gen S ≠ ⊥) :
    shortAbelian S (24*w^4) := by
  obtain ⟨n,p,r⟩ := small wp
  have i : Brief S w 0 (gen S) := by
    have a : 1 ≤ NormalShort.radius w 0 := (Nat.le_add_left _ _).trans (low _ _)
    exact ⟨S,s,by simpa using pow_subset_pow_right s.unit a,rfl⟩
  obtain ⟨A,nA,neA,ab,T,_,ht,eq⟩ := NormalDepth.terminal s p h hn i ne
  exact ⟨A,nA,neA,ab,T,ht.trans (pow_subset_pow_right s.unit r),eq⟩

theorem transfer (i : X ⊆ S^a) (h : shortAbelian X b) : shortAbelian S (a*b) := by
  obtain ⟨A,n,z,ab,T,l,e⟩ := h
  exact ⟨A,n,z,ab,T,by rw [pow_mul]; exact l.trans (pow_subset_pow_left i),e⟩

/-- If the commutator subgroup has no two-letter element, the local
relative volume estimate becomes absolute on that subgroup. -/
theorem derivedCase (s : Alphabet S) (top : gen S = ⊤)
    (wp : 0 < w) (p : (2*w+b)*w+b+1 ≤ D)
    (r : (2*w+b)*(1600*w^8)+1 ≤ D) (bd : (S^D).card < 2^w*S.card)
    (x : Alphabet X) (l : X ⊆ S^a) (k : 4*a ≤ b)
    [(gen X).Normal] (hn : Nil (gen X))
    (ker : portion S ⁅gen X,gen X⁆ 2 = {1}) (nz : ⁅gen X,gen X⁆ ≠ ⊥) :
    shortAbelian S ((2*w+b)*(24*w^4)) := by
  let J := ⁅gen X,gen X⁆
  let Y := spin S (cross X X) w
  have seed : cross X X ⊆ S^b :=
    (cross_sub s l l).trans (pow_subset_pow_right s.unit (by omega))
  have sub : gen (cross X X) ≤ J := by
    apply gen_le.mpr
    intro g hg
    obtain ⟨u,hu,v,hv,h⟩ := mem_cross.mp hg
    have sm (y) (hy : y ∈ X) (z) (hz : z ∈ X) : twist y z 1 ∈ J := by
      rw [show twist y z 1 = ⁅y⁻¹,z⁻¹⁆ by unfold twist; rw [commutatorElement_def]; group]
      exact commutator_mem_commutator (letter (x.inv _ hy)) (letter (x.inv _ hz))
    rcases h with rfl|rfl
    · exact sm _ hu _ hv
    exact sm _ hv _ hu
  have n : gen S ≤ normalizer (gen Y : Set G) := by
    apply stage s seed sub le_normalizer_of_normal
    intro C cs g
    have z := absolute s bd ker (gen_le.mpr g) cs p
    exact z.trans_le (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨_,(cross_alpha x x).unit⟩))
  have eq : gen Y = J := gen_spun_cross s x x (gen_power l) (gen_power l)
    le_normalizer_of_normal le_normalizer_of_normal n
  have nm : (gen Y).Normal := normalizer_eq_top_iff.mp (top_unique (top.ge.trans n))
  have sy : Y ⊆ S^(2*w+b) := spin_sub s seed w
  have lim : Y^(1600*w^8) ⊆ S^((2*w+b)*(1600*w^8)) := by
    rw [pow_mul S (2*w+b) (1600*w^8)]
    exact pow_subset_pow_left sy
  have small := absolute s bd ker
    (gen_le.mpr (fun _ hx => eq.le (word hx))) lim r
  exact transfer sy (whole (spin_alpha s (cross_alpha x x) w) wp small
    (nil_sub hn (eq.le.trans (commutator_le_self _))) (fun e => nz (eq.symm.trans e)))

theorem relative (s : Alphabet S) (top : gen S = ⊤)
    (wp : 0 < w) (ap : 2 ≤ a) (k : 4*(2*w+a) ≤ b) (p : (2*w+b)*w+b+1 ≤ D)
    (r : (2*w+b)*(1600*w^8)+1 ≤ D) (bd : (S^D).card < 2^w*S.card)
    [N.Normal] (u : meets S a N) (hn : Nil N) :
    shortAbelian S ((2*w+b)*(24*w^4)) := by
  have le : (2*w+a)*w+a+1 ≤ D := by
    have l := Nat.mul_le_mul_right w (by omega : 2*w+a ≤ 2*w+b)
    omega
  obtain ⟨K,n,v,z,ker,X,x,l,rfl⟩ := NormalMinimal.nil s top ap le bd u hn
  by_cases ab : ⁅gen X,gen X⁆ = ⊥
  · have grow : 2*w+a ≤ (2*w+b)*(24*w^4) :=
      (show 2*w+a ≤ 2*w+b by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact ⟨_,n,z,ab,X,l.trans (pow_subset_pow_right s.unit grow),rfl⟩
  exact derivedCase s top wp p r bd x l k v ker ab

end Growth.NormalInside
end

/- Perfectness of subnormal subgroups of a group generated by nonabelian
simple normal subgroups. No finiteness assumption. -/
@[expose] public noncomputable section

namespace Growth.NormalPerfect
open Subgroup NormalSimple
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {P A B K V : Subgroup G}

def factor (P B : Subgroup G) : Prop :=
  B ≤ P ∧ P ≤ normalizer (B : Set G) ∧ Simple B ∧ ⁅B,B⁆ = B

inductive Built (P : Subgroup G) : Subgroup G → Prop
  | zero : Built P ⊥
  | add {K B : Subgroup G} (base : Built P K) (next : factor P B) : Built P (K ⊔ B)

theorem together (h : Built P A) (k : Built P B) : Built P (A ⊔ B) := by
  induction k with
  | zero => rwa [sup_bot_eq]
  | add _ q ih =>
    rw [← sup_assoc]
    exact ih.add q

theorem within (h : Built P A) : A ≤ P ∧ P ≤ normalizer (A : Set G) := by
  induction h with
  | zero => exact ⟨bot_le,le_normalizer_of_normal⟩
  | add _ q ih =>
    exact ⟨sup_le ih.1 q.1,(le_inf ih.2 q.2.1).trans (inf_normalizer_le_normalizer_sup _ _)⟩

theorem centre (s : Simple B) (pf : ⁅B,B⁆ = B) :
    B ⊓ centralizer (B : Set G) = ⊥ := by
  have y : B ≤ normalizer (centralizer (B : Set G) : Set G) := by
    apply le_normalizer_iff_commutator_le_right.mpr
    have e : ⁅B,centralizer (B : Set G)⁆ = ⊥ :=
      commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff.mpr le_rfl)
    exact e.le.trans bot_le
  rcases s _ inf_le_left
    ((le_inf B.le_normalizer y).trans inf_normalizer_le_normalizer_inf) with e|e
  · exact e
  have k : B ≤ centralizer (B : Set G) := e.ge.trans inf_le_right
  exact e.trans (pf.symm.trans (commutator_eq_bot_iff_le_centralizer.mpr k))

/-- Adjoining one more normal factor either contributes only elements
already in V', or all of its elements commute with V. -/
theorem parts (f : Built P K) (p : PathUp V P) : K ⊓ V ≤ ⁅V,V⁆ := by
  induction f with
  | zero => simp
  | @add H A h q ih =>
    obtain ⟨a,n,s,pf⟩ := q
    obtain ⟨l,m⟩ := within h
    have path : PathUp A P := PathUp.start.step a n
    rcases NormalSimple.split s pf path l m with e|e
    · rwa [sup_eq_left.mpr e]
    intro x hx
    obtain ⟨hk,v⟩ := hx
    change x ∈ (↑(H ⊔ A) : Set G) at hk
    rw [coe_mul_of_left_le_normalizer_right H A (l.trans n)] at hk
    obtain ⟨y,hy,z,hz,rfl⟩ := hk
    have r : z ∈ ⁅V,V⁆ := by
      rcases NormalSimple.compare s pf path p with j|j
      · exact (pf.ge.trans (commutator_mono j j)) hz
      have c : H ≤ centralizer (A : Set G) :=
        le_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp e)
      have d : V ≤ centralizer (A : Set G) :=
        le_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp j)
      have u : z ∈ A ⊓ centralizer (A : Set G) :=
        ⟨hz,(Subgroup.mul_mem_cancel_left _ (c hy)).mp (d v)⟩
      rw [centre s pf] at u
      exact (show (⊥ : Subgroup G) ≤ ⁅V,V⁆ from bot_le) u
    exact (⁅V,V⁆ : Subgroup G).mul_mem (ih ⟨hy,
      (V.mul_mem_cancel_right (commutator_le_self V r)).mp v⟩) r

/-- A union of finite products suffices for an arbitrary family. -/
theorem assemble (T : Set G) (h : ∀ x ∈ T, ∃ B : Subgroup G, factor P B ∧ x ∈ B)
    {x : G} (hx : x ∈ Subgroup.closure T) : ∃ K : Subgroup G, Built P K ∧ x ∈ K := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨B,b,m⟩ := h y hy
    exact ⟨⊥ ⊔ B,Built.zero.add b,mem_sup_right m⟩
  | one => exact ⟨⊥,.zero,Subgroup.one_mem _⟩
  | mul x y _ _ ih jh =>
    obtain ⟨K,k,u⟩ := ih
    obtain ⟨A,a,v⟩ := jh
    exact ⟨K ⊔ A,together k a,mul_mem_sup u v⟩
  | inv x _ ih =>
    obtain ⟨K,k,u⟩ := ih
    exact ⟨K,k,K.inv_mem u⟩

theorem perfect (T : Set G) (e : P = Subgroup.closure T)
    (h : ∀ x ∈ T, ∃ B : Subgroup G, factor P B ∧ x ∈ B)
    (p : PathUp V P) : ⁅V,V⁆ = V := by
  apply le_antisymm (commutator_le_self V)
  intro x hx
  obtain ⟨K,k,u⟩ := assemble T h (e.le (below p hx))
  exact parts k p ⟨u,hx⟩

end Growth.NormalPerfect
end

/- A perfect simple subnormal subgroup gives a normal subgroup all
of whose subnormal subgroups are perfect. -/
@[expose] public noncomputable section

namespace Growth.NormalDirect
open Subgroup NormalSimple NormalPerfect
open scoped commutatorElement
variable {G : Type} [Group G] {A B V P : Subgroup G}

theorem twice (f : G ≃* G) (A : Subgroup G) :
    (A.map f.toMonoidHom).map f.symm.toMonoidHom = A := by
  rw [Subgroup.map_map]
  have h : f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id G := by
    ext x
    exact f.symm_apply_apply x
  rw [h,Subgroup.map_id]

theorem simple (s : Simple A) (f : G ≃* G) : Simple (A.map f.toMonoidHom) := by
  intro J l n
  have k := Subgroup.map_mono (f:=f.symm.toMonoidHom) l
  have u := (Subgroup.map_mono n).trans (J.le_normalizer_map f.symm.toMonoidHom)
  rw [twice] at k u
  rcases s _ k u with e|e
  · left
    rw [← twice f.symm J,e,Subgroup.map_bot]
  · right
    rw [← twice f.symm J,e]
    rfl

theorem along (s : Simple A) (pf : ⁅A,A⁆ = A) (p : PathUp A ⊤) (g : G) :
    factor (normalClosure (A : Set G)) (A.map (MulAut.conj g).toMonoidHom) := by
  let P := normalClosure (A : Set G)
  let f := MulAut.conj g
  have eq : P.map f.toMonoidHom = P :=
    mem_normalizer_iff_map_conj_eq.mp (le_normalizer_of_normal (Subgroup.mem_top g))
  have i : A ≤ P := fun _ h => subset_normalClosure h
  exact ⟨(Subgroup.map_mono i).trans eq.le,eq.ge.trans
    ((Subgroup.map_mono (normalizes s pf p)).trans (A.le_normalizer_map _)),
    simple s f,by rw [← map_commutator,pf]⟩

def allPerfect (P : Subgroup G) := ∀ V : Subgroup G, PathUp V P → ⁅V,V⁆ = V

theorem direct (s : Simple A) (pf : ⁅A,A⁆ = A) (p : PathUp A ⊤) :
    allPerfect (normalClosure (A : Set G)) := by
  intro V path
  refine perfect (Group.conjugatesOfSet (A : Set G)) rfl ?_ path
  intro y hy
  obtain ⟨x,hx,c⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain ⟨g,rfl⟩ := isConj_iff.mp c
  exact ⟨_,along s pf p g,mem_map_of_mem _ hx⟩

end Growth.NormalDirect
end

/- Short representatives for abelian groups and for groups all of whose
subnormal subgroups are perfect. -/
@[expose] public noncomputable section

namespace Growth.NormalPaths
open BGT.Gap BGT.Gap.Power BGT.Walks NormalDirect NormalSimple
open Subgroup Finset
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [DecidableEq G] {S X : Finset G}
    {A K H P : Subgroup G} {a b m w D : ℕ} {g : G}

omit [DecidableEq G] in
theorem connect (p : PathUp A K) (q : PathUp K P) : PathUp A P := by
  induction q with
  | start => exact p
  | step _ le n ih => exact ih.step le n

theorem anabelian (s : Alphabet S) (all : allPerfect P) (ser : SeriesAt (S^a) K)
    (path : PathUp K P) : SeriesBlock.State S a K := by
  induction ser with
  | start => exact SeriesBlock.start s.unit
  | @step H K _ inc norm w ih =>
    have prev := ih (connect (PathUp.start.step inc norm) path)
    apply SeriesBlock.step s.unit s.inv prev inc
    intro x hx
    rcases w with h|⟨g,_,hg,cyc⟩
    · obtain ⟨t,ht,_,p⟩ := h x hx
      exact ⟨t,ht,p⟩
    have u : K ≤ H := (all K path).ge.trans (SubnormalBound.cyclic_derived norm hg cyc)
    exact ⟨1,one_mem_pow s.unit,by simpa using u hx⟩

def orders (P : Subgroup G) (m : ℕ) :=
  ∀ x ∈ P, ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p = 1

theorem simple_width (s : Alphabet S) (all : allPerfect P) (ser : SeriesAt (S^a) P)
    (room : (a+4)*w+1 ≤ D) (bd : (S^D).card < 2^w*S.card) :
    ∀ x ∈ P, x ∈ S^((a+4)*w) :=
  SeriesBlock.finish s.unit (anabelian s all ser .start) room bd

theorem single (s : Alphabet S) (hg : g ∈ S^a)
    (per : ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ g^p = 1)
    (norm : Subgroup.zpowers g ≤ normalizer (H : Set G)) :
    ∀ x ∈ Subgroup.zpowers g ⊔ H, ∃ t ∈ S^(a*m), t⁻¹*x ∈ H := by
  intro x hx
  change x ∈ (↑(Subgroup.zpowers g ⊔ H) : Set G) at hx
  rw [coe_mul_of_left_le_normalizer_right _ _ norm] at hx
  obtain ⟨y,hy,z,hz,rfl⟩ := hx
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  obtain ⟨p,hp,le,h⟩ := per
  let j := (i % (p:ℤ)).toNat
  have nn : 0 ≤ i % (p:ℤ) := Int.emod_nonneg _ (by omega)
  have lt : j < p := (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos _ (by omega))
  have e : g^i = g^j*(g^p)^(i/(p:ℤ)) := by
    rw [← zpow_natCast g j,← zpow_natCast g p,← zpow_mul,← zpow_add]
    unfold j
    rw [Int.toNat_of_nonneg nn,Int.emod_add_mul_ediv]
  have t : g^j ∈ S^(a*m) := by
    rw [pow_mul S a m]
    exact pow_subset_pow_right (one_mem_pow s.unit) (lt.le.trans le) (pow_mem_pow hg)
  exact ⟨_,t,by rw [e,h,one_zpow,mul_one,inv_mul_cancel_left]; exact hz⟩

theorem abelian (s : Alphabet S) (sub : X ⊆ S^a)
    (i : gen X ≤ P) (ab : ⁅P,P⁆ = ⊥) (o : orders P m) :
    SeriesBlock.State S (a*m) (gen X) := by
  induction X using Finset.induction_on with
  | empty =>
    have eq : gen (∅ : Finset G) = ⊥ := bot_unique (gen_le.mpr (by simp))
    rw [eq]
    exact SeriesBlock.start s.unit
  | @insert x X _ ih =>
    have e : X ⊆ insert x X := subset_insert ..
    have old := ih (e.trans sub) ((gen_mono e).trans i)
    have mem := mem_insert_self x X
    have px : x ∈ P := i (letter mem)
    have k : Subgroup.zpowers x ≤ P := Subgroup.zpowers_le.mpr px
    have n : Subgroup.zpowers x ≤ normalizer (gen X : Set G) :=
      le_normalizer_iff_commutator_le_right.mpr
        ((commutator_mono k ((gen_mono e).trans i)).trans (ab.le.trans bot_le))
    have le : gen (insert x X) ≤ Subgroup.zpowers x ⊔ gen X := by
      apply gen_le.mpr
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact mem_sup_left (Subgroup.mem_zpowers _)
      exact mem_sup_right (letter hy)
    exact SeriesBlock.step s.unit s.inv old (gen_mono e) fun y hy =>
      single s (sub mem) (o _ px) n y (le hy)

theorem abelian_width (s : Alphabet S) (sub : X ⊆ S^a)
    (e : gen X = P) (ab : ⁅P,P⁆ = ⊥) (o : orders P m)
    (room : (a*m+4)*w+1 ≤ D) (bd : (S^D).card < 2^w*S.card) :
    ∀ x ∈ P, x ∈ S^((a*m+4)*w) :=
  SeriesBlock.finish s.unit (e ▸ abelian s sub e.le ab o) room bd

end Growth.NormalPaths
end

/- A nontrivial normal subgroup of controlled width in a finite group.
Only abelian normal subgroups require an order hypothesis. -/
@[expose] public noncomputable section

namespace Growth.NormalStep
open BGT.Gap BGT.Gap.Power BGT.Walks
open NormalRelative NormalAscent NormalInside NormalPaths NormalSimple NormalDirect
open Subgroup Finset
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    {A P : Subgroup G} {a b u w D m L : ℕ}

/-- A common short-series criterion in the ambient group and its subgroups. -/
def criterion (G : Type) [Group G] [DecidableEq G] (a u w : ℕ) : Prop :=
  ∀ X : Finset G, Alphabet X → (X^u).card < 2^w*X.card → SeriesAt (X^a) (gen X)

def bounded (G : Type) [Group G] (m : ℕ) : Prop :=
  ∀ N : Subgroup G, N.Normal → ⁅N,N⁆ = ⊥ → orders N m

structure Room (a b u w D m L : ℕ) : Prop where
  start : 2 ≤ a
  positive : 0 < w
  seed : 4*(2*w+a) ≤ b
  spin : (2*w+b)*w+b+1 ≤ D
  depth : (2*w+b)*(1600*w^8)+1 ≤ D
  sample : (2*w+a)*u+1 ≤ D
  quotient : (a+4)*w+1 ≤ u
  nil : ((2*w+b)*(24*w^4)*m+4)*w ≤ L
  simple : (2*w+a)*((a+4)*w) ≤ L
  cap : L+1 ≤ D

theorem findSimple (s : Alphabet S) (top : gen S = ⊤)
    (room : Room a b u w D m L) (bd : (S^D).card < 2^w*S.card)
    (test : criterion G a u w)
    (small : ∀ x ∈ A, x ∈ S^a) (sm : Simple A) (pf : ⁅A,A⁆ = A) (path : PathUp A ⊤) :
    ∀ x ∈ normalClosure (A : Set G), x ∈ S^L := by
  let P := normalClosure (A : Set G)
  let Y := spin S (portion S P a) w
  have k := room.seed
  have p : (2*w+a)*w+a+1 ≤ D := by
    have i := Nat.mul_le_mul_right w (by omega : 2*w+a ≤ 2*w+b)
    have q := room.spin
    omega
  have n : (gen Y).Normal := NormalRelative.short s top room.start p bd
  have h : gen Y = P := by
    refine le_antisymm (spin_le_of_norm le_normalizer_of_normal contained _) ?_
    apply normalClosure_le_normal
    intro x hx
    exact letter (spin_base s (NormalRelative.mem.mpr ⟨small _ hx,subset_normalClosure hx⟩))
  have insideY : Y ⊆ S^(2*w+a) := spin_sub s inside _
  have power (t : ℕ) : Y^t ⊆ S^((2*w+a)*t) := by
    rw [pow_mul S (2*w+a) t]
    exact pow_subset_pow_left insideY
  have leaders : portion S P 2 ⊆ Y := (growing s room.start).trans (spin_base s)
  have v : (Y^u).card < 2^w*Y.card :=
    (NormalRelative.bound s (N:=P) (fun _ hx => h.le (word hx)) (power _) room.sample bd).trans_le
      (Nat.mul_le_mul_left _ (card_le_card leaders))
  have y : Alphabet Y := spin_alpha s (alpha s) w
  have e := test Y y v
  rw [h] at e
  intro x hx
  exact s.pad (power _ (simple_width y (direct sm pf path) e room.quotient v x hx)) room.simple

theorem step [Finite G] (s : Alphabet S) (top : gen S = ⊤) (live : (⊤ : Subgroup G) ≠ ⊥)
    (room : Room a b u w D m L) (bd : (S^D).card < 2^w*S.card)
    (test : criterion G a u w) (per : bounded G m) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∀ x ∈ N, x ∈ S^L := by
  let _ : Fintype G := Fintype.ofFinite _
  have i := room.sample
  have j := room.start
  have fit : u ≤ D := (Nat.le_mul_of_pos_left u (by omega : 0 < 2*w+a)).trans (by omega)
  have e := test S s ((card_le_card (pow_subset_pow_right s.unit fit)).trans_lt bd)
  rw [top] at e
  let t := Fintype.card G
  have cap : ((S^a)^((2*t+1)*t+1)).card < 2^t :=
    (Finset.card_le_univ _).trans_lt Nat.lt_two_pow_self
  rcases NormalAscent.start (s.power a) cap e live with
    ⟨x,hx,ne,N,_,nrm,hn,xn⟩|⟨A,ne,small,sm,pf,path⟩
  · have n : N.Normal := normalizer_eq_top_iff.mp (top_unique nrm)
    obtain ⟨K,nk,z,ab,T,l,k⟩ := NormalInside.relative s top room.positive room.start
      room.seed room.spin room.depth bd (N:=N) ⟨x,hx,xn,ne⟩ hn
    have f := Nat.succ_le_succ room.nil
    have wth := abelian_width s l k ab (per K nk ab) (f.trans room.cap) bd
    exact ⟨K,nk,z,fun y hy => s.pad (wth y hy) room.nil⟩
  have sub : A ≤ normalClosure (A : Set G) := fun _ hx => subset_normalClosure hx
  exact ⟨_,inferInstance,fun he => ne (bot_unique (sub.trans he.le)),
    findSimple s top room bd test small sm pf path⟩

end Growth.NormalStep
end

/- Quantitative ascent by normal sections. The chain lies in a finite
ball, so maximality does not require the ambient group to be finite. -/
@[expose] public noncomputable section

namespace Growth.NormalClimb
open BGT.Gap BGT.Walks NormalStep
open Subgroup Finset
open scoped Pointwise commutatorElement

variable {G F : Type} [Group G] [Group F] {B : Finset G} {K P : Subgroup G}
    {a b u w D m L : ℕ}

/-- The orders in N/N' are tested only when N is normal and N' lies in B. -/
def Local (B : Finset G) (m : ℕ) : Prop :=
  ∀ N : Subgroup G, N.Normal → (∀ x ∈ ⁅N,N⁆, x ∈ B) →
    ∀ x ∈ N, ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p ∈ ⁅N,N⁆

theorem reduce (q : G →* F) (sur : Function.Surjective q) (localCap : Local B m)
    (ker : ∀ x ∈ q.ker, x ∈ B) : NormalStep.bounded F m := by
  intro N n ab y hy
  have der : ⁅N.comap q,N.comap q⁆ ≤ q.ker := by
    rw [← MonoidHom.comap_bot]
    apply Subgroup.map_le_iff_le_comap.mp
    rw [map_commutator,map_comap_eq_self_of_surjective sur,ab]
  obtain ⟨x,rfl⟩ := sur y
  obtain ⟨p,h,l,i⟩ := localCap (N.comap q) inferInstance (fun _ e => ker _ (der e)) x hy
  exact ⟨p,h,l,by rw [← map_pow]; exact der i⟩

variable [DecidableEq G] [DecidableEq F] {S : Finset G}

theorem image (q : G →* F) (s : Alphabet S)
    (bd : (S^(D+1)).card < 2^w*S.card) :
    ((S.image q)^D).card < 2^w*(S.image q).card := by
  rw [← Finset.image_pow]
  have h := image_product q (S^D) S
  rw [← pow_succ] at h
  have t := h.trans_lt (Nat.mul_lt_mul_of_pos_right bd
    (card_pos.mpr ⟨_,(alpha_image q s).unit⟩))
  rw [mul_right_comm (2^w)] at t
  exact lt_of_not_ge fun e => t.not_ge (Nat.mul_le_mul_right _ e)

theorem lift (q : G →* F) (sur : Function.Surjective q) (s : Alphabet S)
    (base : SeriesBlock.State S L q.ker)
    (reach : ∃ N : Subgroup F, N.Normal ∧ N ≠ ⊥ ∧ ∀ x ∈ N, x ∈ (S.image q)^L) :
    ∃ P : Subgroup G, P.Normal ∧ SeriesBlock.State S L P ∧ q.ker < P := by
  obtain ⟨N,n,z,h⟩ := reach
  have le := Subgroup.ker_le_comap q N
  refine ⟨N.comap q,inferInstance,SeriesBlock.step s.unit s.inv base le ?_,le,?_⟩
  · intro x hx
    have u := h (q x) hx
    rw [← Finset.image_pow] at u
    obtain ⟨y,hy,eq⟩ := mem_image.mp u
    exact ⟨y,hy,by change q (y⁻¹*x) = 1; rw [map_mul,map_inv,eq,inv_mul_cancel]⟩
  · intro no
    apply z
    apply bot_unique
    intro y hy
    obtain ⟨x,rfl⟩ := sur y
    exact mem_bot.mpr (no (show x ∈ N.comap q from hy))

theorem ascend (s : Alphabet S) (cap : (L+4)*w+1 ≤ D)
    (bd : (S^D).card < 2^w*S.card)
    (step : ∀ K : Subgroup G, K.Normal → SeriesBlock.State S L K → K ≠ ⊤ →
      ∃ P : Subgroup G, P.Normal ∧ SeriesBlock.State S L P ∧ K < P) :
    ∀ x : G, x ∈ S^((L+4)*w) := by
  classical
  let U := S^((L+4)*w)
  let miss (K : Subgroup G) := U.filter (fun x => x ∉ K)
  let goal (k : ℕ) := ∃ K : Subgroup G, K.Normal ∧ SeriesBlock.State S L K ∧ (miss K).card = k
  have ex : ∃ k, goal k := ⟨_,⊥,inferInstance,SeriesBlock.start s.unit,rfl⟩
  obtain ⟨K,n,p,e⟩ := Nat.find_spec ex
  suffices K = ⊤ from fun x => SeriesBlock.finish s.unit p cap bd x (this.symm ▸ Subgroup.mem_top x)
  by_contra no
  obtain ⟨P,nP,v,i⟩ := step K n p no
  have lt : miss P ⊂ miss K := by
    refine ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      fun a => (mem_filter.mp hx).2 (i.le a)⟩,?_⟩
    intro sub
    apply i.not_ge
    intro x hx
    by_contra out
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨SeriesBlock.finish s.unit v cap bd x hx,out⟩))).2 hx
  exact (Nat.find_min' ex ⟨P,nP,v,rfl⟩).not_gt ((card_lt_card lt).trans_eq e)

end Growth.NormalClimb
end

/- The normal subgroup alternative over an arbitrary ambient group.
No finiteness assumption on the subgroups in the series. -/
@[expose] public noncomputable section

namespace Growth.NormalFitting
open BGT.Gap BGT.Gap.Power BGT.Walks NormalAscent NormalPush NormalRelative
open Subgroup Finset
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] {J K : Subgroup G} {S : Finset G}
    {a w D : ℕ} {x : G}

/-- The Fitting subgroup of J inside G. -/
def core (J : Subgroup G) : Subgroup G where
  carrier := {x | InNil J x}
  one_mem' := ⟨⊥,bot_le,le_normalizer_of_normal,NormalSum.zero,one_mem _⟩
  inv_mem' := by
    rintro g ⟨A,i,n,z,h⟩
    exact ⟨A,i,n,z,A.inv_mem h⟩
  mul_mem' := by
    rintro g h ⟨A,a,b,v,hg⟩ ⟨B,c,d,u,hh⟩
    exact ⟨A ⊔ B,sup_le a c,(le_inf b d).trans (inf_normalizer_le_normalizer_sup _ _),
      NormalSum.join v u a c b d,(A ⊔ B).mul_mem (mem_sup_left hg) (mem_sup_right hh)⟩

theorem sub : core J ≤ J := by
  rintro _ ⟨A,i,_,_,h⟩
  exact i h

theorem stable (n : K ≤ normalizer (J : Set G)) : K ≤ normalizer (core J : Set G) :=
  Subgroup.le_normalizer_iff.mpr fun _ hy _ hx => nil_conj hx (n hy)

variable [DecidableEq G]

theorem extend (s : Alphabet S) (ap : 2 ≤ a)
    (fit : a*((2*w+1)*w+1)+1 ≤ D) (bd : (S^D).card < 2^w*S.card)
    (le : J ≤ K) (n : K ≤ normalizer (J : Set G))
    (g : ∃ Y : Finset G, Y ⊆ S^a ∧ gen Y = K) (hx : x ∈ S^a) (z : InNil J x) : InNil K x := by
  let T := portion S K a
  let U := portion S (core J) a
  have t : Alphabet T := alpha s
  have eq : gen T = K := by
    obtain ⟨Y,sy,e⟩ := g
    exact le_antisymm contained (e.ge.trans (gen_mono fun _ hy =>
      NormalRelative.mem.mpr ⟨sy hy,e.le (letter hy)⟩))
  have l : U ⊆ T^1 := by
    rw [pow_one]
    exact fun _ h => NormalRelative.mem.mpr
      ⟨(NormalRelative.mem.mp h).1,le (sub (NormalRelative.mem.mp h).2)⟩
  have b : gen T ≤ normalizer (core J : Set G) := eq.le.trans (stable n)
  have p : gen T ≤ normalizer (gen (spin T U w) : Set G) := by
    apply stage t l contained b
    intro C cs c
    have lim : C ⊆ S^(a*((2*w+1)*w+1)) := by
      rw [pow_mul S a]
      exact cs.trans (pow_subset_pow_left inside)
    exact (NormalRelative.bound s c lim fit bd).trans_le
      (Nat.mul_le_mul_left _ (card_le_card (growing s ap)))
  rw [eq] at p
  have i : gen (spin T U w) ≤ core J := spin_le_of_norm b contained _
  obtain ⟨A,j,_,hn,small⟩ := collect (T:=spin T U w) (J:=J) (fun _ h => i (letter h))
  exact ⟨_,small.trans (j.trans le),p,nil_sub hn small,
    letter (spin_base t (show x ∈ U from NormalRelative.mem.mpr ⟨hx,z⟩))⟩

theorem finiteTerm (s : Alphabet S) (ne : K ≠ ⊥) (small : ∀ x ∈ K, x ∈ S^a) :
    Start (S^a) K := by
  let T := portion S K a
  have t : Alphabet T := alpha s
  have inc : ∀ x ∈ K, x ∈ T := fun _ hx => NormalRelative.mem.mpr ⟨small _ hx,hx⟩
  have cap (i : ℕ) : (T^i).card < 2^T.card :=
    (card_le_card (show T^i ⊆ T from fun _ e => inc _ (contained (word e)))).trans_lt
      Nat.lt_two_pow_self
  rcases NormalAscent.bounded t (cap _) ne inc with ⟨x,hx,u,v⟩|⟨A,z,k,r⟩
  · exact Or.inl ⟨x,inside hx,u,v⟩
  exact Or.inr ⟨A,z,fun _ h => inside (k _ h),r⟩

theorem start (s : Alphabet S) (ap : 2 ≤ a)
    (fit : a*((2*w+1)*w+1)+1 ≤ D) (bd : (S^D).card < 2^w*S.card)
    (chain : SeriesAt (S^a) K) (ne : K ≠ ⊥) : Start (S^a) K := by
  induction chain with
  | start => exact (ne rfl).elim
  | @step J K path i n r ih =>
    by_cases j : J = ⊥
    · subst J
      rcases r with h|⟨x,hx,xk,p⟩
      · apply finiteTerm s ne
        intro z hz
        obtain ⟨y,hy,_,he⟩ := h z hz
        exact inv_mul_eq_one.mp (mem_bot.mp he) ▸ hy
      exact cyclic ne hx xk p
    have g := (path.step i n r).inside
    rcases ih j with ⟨x,hx,u,v⟩|⟨A,z,k,sm,pf,up⟩
    · exact Or.inl ⟨x,hx,u,extend s ap fit bd i n g hx v⟩
    exact Or.inr ⟨A,z,k,sm,pf,up.step i n⟩

end Growth.NormalFitting
end

/- A bounded normal subgroup in any group with a relative short series
criterion. Only the orders of short elements are used. -/
@[expose] public noncomputable section

namespace Growth.NormalStage
open BGT.Gap BGT.Gap.Power BGT.Walks
open NormalStep NormalInside NormalSimple
open NormalPaths (single)
open Subgroup Finset
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S X : Finset G}
    {P : Subgroup G} {a b u w D m L : ℕ}

def restricted (S : Finset G) (a m : ℕ) : Prop :=
  ∀ N : Subgroup G, N.Normal → ⁅N,N⁆ = ⊥ →
    ∀ x ∈ S^a, x ∈ N → ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p = 1

theorem abelian (s : Alphabet S) (sub : X ⊆ S^a)
    (i : gen X ≤ P) (ab : ⁅P,P⁆ = ⊥) (o : ∀ x ∈ X, ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p = 1) :
    SeriesBlock.State S (a*m) (gen X) := by
  induction X using Finset.induction_on with
  | empty =>
    have eq : gen (∅ : Finset G) = ⊥ := bot_unique (gen_le.mpr (by simp))
    rw [eq]
    exact SeriesBlock.start s.unit
  | @insert x X _ ih =>
    have e : X ⊆ insert x X := subset_insert ..
    have old := ih (e.trans sub) ((gen_mono e).trans i) (fun _ hy => o _ (e hy))
    have mem := mem_insert_self x X
    have px : x ∈ P := i (letter mem)
    have k : Subgroup.zpowers x ≤ P := Subgroup.zpowers_le.mpr px
    have n : Subgroup.zpowers x ≤ normalizer (gen X : Set G) :=
      le_normalizer_iff_commutator_le_right.mpr
        ((commutator_mono k ((gen_mono e).trans i)).trans (ab.le.trans bot_le))
    have le : gen (insert x X) ≤ Subgroup.zpowers x ⊔ gen X := by
      apply gen_le.mpr
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact mem_sup_left (Subgroup.mem_zpowers _)
      exact mem_sup_right (letter hy)
    exact SeriesBlock.step s.unit s.inv old (gen_mono e) fun y hy =>
      single s (sub mem) (o _ mem) n y (le hy)

theorem abelian_width (s : Alphabet S) (sub : X ⊆ S^a)
    (e : gen X = P) (ab : ⁅P,P⁆ = ⊥) (o : ∀ x ∈ X, ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p = 1)
    (room : (a*m+4)*w+1 ≤ D) (bd : (S^D).card < 2^w*S.card) :
    ∀ x ∈ P, x ∈ S^((a*m+4)*w) :=
  SeriesBlock.finish s.unit (e ▸ abelian s sub e.le ab o) room bd

theorem lengths (r : Room a b u w D m L) :
    a*((2*w+1)*w+1)+1 ≤ D := by
  have i := r.positive
  have l : w ≤ w^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have j : w^2 ≤ w^8 := Nat.pow_le_pow_right i (by decide)
  have k := r.seed
  have h : (2*w+1)*w+1 ≤ 1600*w^8 := by
    rw [add_mul,one_mul,mul_assoc,← sq]
    omega
  exact (Nat.succ_le_succ (Nat.mul_le_mul (by omega : a ≤ 2*w+b) h)).trans r.depth

theorem step (s : Alphabet S) (top : gen S = ⊤) (live : (⊤ : Subgroup G) ≠ ⊥)
    (room : Room a b u w D m L) (bd : (S^D).card < 2^w*S.card)
    (test : criterion G a u w) (per : restricted S ((2*w+b)*(24*w^4)) m) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∀ x ∈ N, x ∈ S^L := by
  have i := room.sample
  have j := room.start
  have fit : u ≤ D := (Nat.le_mul_of_pos_left u (by omega : 0 < 2*w+a)).trans (by omega)
  have e := test S s ((card_le_card (pow_subset_pow_right s.unit fit)).trans_lt bd)
  rw [top] at e
  rcases NormalFitting.start s room.start (lengths room) bd e live with
    ⟨x,hx,ne,N,_,nrm,hn,xn⟩|⟨A,ne,small,sm,pf,path⟩
  · have n : N.Normal := normalizer_eq_top_iff.mp (top_unique nrm)
    obtain ⟨K,nk,z,ab,T,l,k⟩ := NormalInside.relative s top room.positive room.start
      room.seed room.spin room.depth bd (N:=N) ⟨x,hx,xn,ne⟩ hn
    have f := Nat.succ_le_succ room.nil
    have wth := abelian_width s l k ab (fun y hy => per K nk ab y (l hy) (k.le (letter hy))) (f.trans room.cap) bd
    exact ⟨K,nk,z,fun y hy => s.pad (wth y hy) room.nil⟩
  have sub : A ≤ normalClosure (A : Set G) := fun _ hx => subset_normalClosure hx
  exact ⟨_,inferInstance,fun he => ne (bot_unique (sub.trans he.le)),
    findSimple s top room bd test small sm pf path⟩

end Growth.NormalStage
end
