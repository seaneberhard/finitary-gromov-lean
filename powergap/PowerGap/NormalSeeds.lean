/- Short normal generators, nilpotent products and simple subnormal groups.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import GrowthGap.ShortNormal
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Data.Fintype.Prod
public import GrowthGap.ShortTower
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import PowerGap.Witness

/- Growth project. Two possible short witnesses in a marked group. -/
@[expose] public noncomputable section

namespace Growth.NormalOrbit
open BGT.Gap BGT.Walks Finset Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [DecidableEq G] {S T B : Finset G}
    {H K J : Subgroup G} {x : G} {w b : ℕ}

/-- In the nontrivial case either an abelian normal subgroup meets B
nontrivially or an entire nontrivial normal subgroup lies in B. -/
def witness (B : Finset G) (J : Subgroup G) : Prop :=
  J = ⊥ ∨ ∃ K : Subgroup G, K ≤ J ∧ J ≤ normalizer (K : Set G) ∧
    (∃ x ∈ B, x ∈ K ∧ x ≠ 1) ∧ (K ≤ centralizer (K : Set G) ∨ ∀ x ∈ K, x ∈ B)

omit [DecidableEq G] in
theorem mono (h : B ⊆ T) (p : witness B J) : witness T J := by
  rcases p with p|⟨K,i,n,⟨y,hy,hy',ne⟩,u⟩
  · exact Or.inl p
  exact Or.inr ⟨K,i,n,⟨y,h hy,hy',ne⟩,u.imp_right (fun q x hx => h (q x hx))⟩

omit [DecidableEq G] in
theorem covered (h : ∀ x ∈ J, x ∈ B) : witness B J := by
  by_cases e : J = ⊥
  · exact Or.inl e
  obtain ⟨x,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp e
  exact Or.inr ⟨J,le_rfl,J.le_normalizer,⟨x.val,h x.val x.property,x.property,fun he => hne (Subtype.ext he)⟩,Or.inr h⟩

theorem orbit (s : Alphabet S) (h : x ∈ S^b)
    (bd : (S^((2*w+b)*w+b)).card < 2^w) :
    gen S ≤ normalizer (gen (spin S {x} w) : Set G) := by
  have sub : ({x} : Finset G) ⊆ S^b := singleton_subset_iff.mpr h
  obtain ⟨i,hi,n⟩ := normalizes_stage s sub (k:=w) (by simpa using bd)
  have eq : gen (spin S {x} w) = gen (spin S {x} i) :=
    le_antisymm (spin_le_of_norm n (gen_mono (spin_base s)) _) (gen_mono (spin_mono s hi.le))
  rwa [eq]

omit [DecidableEq G] in
theorem on_letters (comm : ∀ x ∈ T, ∀ y ∈ T, ⁅x,y⁆ = (1:G)) :
    gen T ≤ centralizer (gen T : Set G) := by
  unfold gen
  rw [centralizer_closure]
  apply (Subgroup.closure_le _).mpr
  intro y hy
  exact mem_centralizer_iff_commutator_eq_one.mpr fun x hx => comm x hx y hy

theorem pair (s : Alphabet S) (h : x ∈ S^b) (hB : x ∈ B) (hn : x ≠ 1)
    (bd : (S^((2*w+b)*w+b)).card < 2^w) (bad : ¬ witness B (gen S)) :
    ∃ u ∈ S^w, ∃ v ∈ S^w, ⁅u*x*u⁻¹,v*x*v⁻¹⁆ ≠ (1:G) := by
  by_contra! he
  apply bad
  refine Or.inr ⟨gen (spin S {x} w),
    gen_power (spin_sub s (singleton_subset_iff.mpr h) w),orbit s h bd,
    ⟨x,hB,letter (spin_base s (mem_singleton_self x)),hn⟩,Or.inl (on_letters ?_)⟩
  intro a ha c hc
  obtain ⟨u,hu,i,hi,rfl⟩ := mem_spin.mp ha
  obtain ⟨v,hv,j,hj,rfl⟩ := mem_spin.mp hc
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  exact he u hu v hv

end Growth.NormalOrbit
end

/- Relative counting for conjugates. The doubling argument adapts
BGT.Gap.normalizes_stage from GrowthGap.RelativeNormal to a normal subgroup. -/
@[expose] public noncomputable section

namespace Growth.NormalRelative
open BGT.Gap BGT.Walks Subgroup Finset Classical
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {S T C : Finset G}
    {N : Subgroup G} {a b d k D : ℕ} {x : G}

def portion (S : Finset G) (N : Subgroup G) (d : ℕ) := (S^d).filter fun x => x ∈ N

theorem mem : x ∈ portion S N d ↔ x ∈ S^d ∧ x ∈ N := mem_filter

theorem inside : portion S N d ⊆ S^d := filter_subset _ _

theorem alpha (s : Alphabet S) : Alphabet (portion S N d) := by
  refine ⟨mem.mpr ⟨one_mem_pow s.unit,N.one_mem⟩,?_⟩
  intro y hy
  obtain ⟨e,f⟩ := mem.mp hy
  exact mem.mpr ⟨inv_power s.inv e,N.inv_mem f⟩

theorem contained : gen (portion S N d) ≤ N :=
  gen_le.mpr fun _ h => (mem.mp h).2

theorem growing (s : Alphabet S) (h : a ≤ b) : portion S N a ⊆ portion S N b :=
  fun _ e => mem.mpr ⟨s.pad (mem.mp e).1 h,(mem.mp e).2⟩

/-- The restriction estimate does not require normality or finiteness of G. -/
theorem restrict (s : Alphabet S) (c : ∀ x ∈ C, x ∈ N) :
    S.card * C.card ≤ (S*C).card * (portion S N 2).card := by
  have pick (i : ↥(S*C)) : ∃ u ∈ S, ∃ v ∈ C, u*v=i.val := mem_mul.mp i.property
  choose u hu v hv eq using pick
  let z : ↥S × ↥C → ↥(S*C) := fun p => ⟨_,mul_mem_mul p.1.property p.2.property⟩
  have e (p : ↥S × ↥C) : (u (z p))⁻¹*p.1.val ∈ portion S N 2 := by
    apply mem.mpr
    refine ⟨?_,?_⟩
    · rw [sq]
      exact mul_mem_mul (s.inv _ (hu _)) p.1.property
    have a : u (z p) * v (z p) = p.1.val * p.2.val := eq _
    have b : (u (z p))⁻¹*p.1.val = v (z p)*p.2.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,a,mul_inv_cancel_right]
    rw [b]
    exact N.mul_mem (c _ (hv _)) (N.inv_mem (c _ p.2.property))
  let f : ↥S × ↥C → ↥(S*C) × ↥(portion S N 2) := fun p => ⟨z p,⟨_,e p⟩⟩
  have inj : Function.Injective f := by
    intro p q h
    have g : z p = z q := congrArg Prod.fst h
    have a : p.1.val * p.2.val = q.1.val * q.2.val := congrArg Subtype.val g
    have b : (u (z p))⁻¹*p.1.val = (u (z q))⁻¹*q.1.val := congrArg (fun l => l.2.val) h
    rw [g] at b
    have e := mul_left_cancel b
    rw [e] at a
    exact Prod.ext (Subtype.ext e) (Subtype.ext (mul_left_cancel a))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective _ inj

theorem product (s : Alphabet S) (c : ∀ x ∈ C, x ∈ N) (l : C ⊆ S^d) (p : d+1 ≤ D) :
    S.card * C.card ≤ (S^D).card * (portion S N 2).card := by
  apply (restrict s c).trans
  apply Nat.mul_le_mul_right
  apply card_le_card
  refine Subset.trans ?_ (pow_subset_pow_right s.unit p)
  rw [pow_succ']
  intro a ha
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp ha
  exact mul_mem_mul hx (l hy)

theorem bound (s : Alphabet S) (c : ∀ x ∈ C, x ∈ N) (l : C ⊆ S^d) (p : d+1 ≤ D)
    (bd : (S^D).card < 2^k*S.card) : C.card < 2^k*(portion S N 2).card := by
  have h := (product s c l p).trans_lt (Nat.mul_lt_mul_of_pos_right bd
    (card_pos.mpr ⟨_,(alpha s).unit⟩))
  rw [mul_comm (2^k) S.card,mul_assoc] at h
  exact lt_of_not_ge fun he => h.not_ge (Nat.mul_le_mul_left _ he)

theorem stage (s : Alphabet S) (sub : T ⊆ S^b) (seeds : gen T ≤ N)
    (n : gen S ≤ normalizer (N : Set G))
    (bd : ∀ C ⊆ S^((2*k+b)*k+b), (∀ c ∈ C, c ∈ N) → C.card < 2^k*T.card) :
    gen S ≤ normalizer (gen (spin S T k) : Set G) := by
  suffices ∃ i < k, gen S ≤ normalizer (gen (spin S T i) : Set G) by
    obtain ⟨i,hi,u⟩ := this
    have eq : gen (spin S T k) = gen (spin S T i) :=
      le_antisymm (spin_le_of_norm u (gen_mono (spin_base s)) _) (gen_mono (spin_mono s hi.le))
    rwa [eq]
  by_contra! h
  let R := 2*k+b
  have aux (i : ℕ) (hi : i ≤ k) :
      ∃ C ⊆ S^(R*i+b), (∀ c ∈ C, c ∈ gen (spin S T i)) ∧ C.card = 2^i*T.card := by
    induction i with
    | zero =>
      exact ⟨T,by simpa,fun _ e => letter (spin_base s e),by simp⟩
    | succ i ih =>
      obtain ⟨C,cs,g,size⟩ := ih (by omega)
      have ex : ∃ x ∈ spin S T (i+1), x ∉ gen (spin S T i) := by
        by_contra! no
        exact h i hi (spin_normalizes s (gen_le.mpr no))
      obtain ⟨x,hx,out⟩ := ex
      refine ⟨C ∪ C.image (fun y => x*y),?_,?_,?_⟩
      · rw [Nat.mul_succ]
        apply union_subset (cs.trans (pow_subset_pow_right s.unit (by omega)))
        intro t ht
        obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
        exact mem_power_le s.unit (spin_sub s sub _ hx) (cs hy) (by unfold R; omega)
      · have grow := gen_mono (spin_mono (T := T) s (Nat.le_succ i))
        intro t ht
        rcases mem_union.mp ht with e|e
        · exact grow (g _ e)
        obtain ⟨y,hy,rfl⟩ := mem_image.mp e
        exact (gen _).mul_mem (letter hx) (grow (g _ hy))
      rw [extend_code out g,size,pow_succ',mul_assoc]
  obtain ⟨C,cs,g,size⟩ := aux k le_rfl
  exact (bd C cs (fun c hc => spin_le_of_norm n seeds k (g c hc))).ne size

theorem short (s : Alphabet S) (top : gen S = ⊤) [N.Normal] (a : 2 ≤ b)
    (p : (2*k+b)*k+b+1 ≤ D) (bd : (S^D).card < 2^k*S.card) :
    (gen (spin S (portion S N b) k)).Normal := by
  have u : gen S ≤ normalizer (gen (spin S (portion S N b) k) : Set G) :=
    stage s inside contained le_normalizer_of_normal fun _ cs g =>
      (bound s g cs p bd).trans_le (Nat.mul_le_mul_left _ (card_le_card (growing s a)))
  exact ⟨fun _ hy x => conjugate_mem (u (top.symm ▸ Subgroup.mem_top x)) hy⟩

end Growth.NormalRelative
end

/- Growth project. Short generators for the commutators used in the counting argument. -/
@[expose] public noncomputable section

namespace Growth.NormalShort
open BGT.Gap BGT.Walks NormalOrbit Subgroup Finset
open scoped Pointwise commutatorElement

def radius (w t : ℕ) := (2*w+1)*8^t

structure Budget (w n D : ℕ) : Prop where
  high : w ≤ 2^n
  fit : (2*w+4*radius w (2*n))*w+4*radius w (2*n) ≤ D
  count : 2^n*radius w (2*n) ≤ D

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G} {a b D w n i j : ℕ}
    {H U V : Subgroup G}

def Brief (S : Finset G) (w i : ℕ) (H : Subgroup G) : Prop :=
  ∃ X : Finset G, Alphabet X ∧ X ⊆ S^(radius w i) ∧ gen X = H

theorem low (w i : ℕ) : 2*w+1 ≤ radius w i :=
  Nat.le_mul_of_pos_right _ (by positivity : 0 < 8^i)

theorem mono (w : ℕ) (e : i ≤ j) : radius w i ≤ radius w j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) e)

theorem fits (p : Budget w n D) (e : i ≤ 2*n) : radius w i ≤ D :=
  (mono _ e).trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^n)).trans p.count)

theorem base_fit (p : Budget w n D) : (2*w+1)*w+1 ≤ D := by
  have inc := low w (2*n)
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)).trans p.fit

theorem seed (s : Alphabet S) (p : Budget w n D) (h : (S^D).card < 2^w) :
    (S^((2*w+1)*w+1)).card < 2^w :=
  (card_le_card (pow_subset_pow_right s.unit (base_fit p))).trans_lt h

theorem advance (s : Alphabet S) (e : i ≤ j) (u : Brief S w i H) : Brief S w j H := by
  obtain ⟨X,x,hx,eq⟩ := u
  exact ⟨X,x,hx.trans (pow_subset_pow_right s.unit (mono _ e)),eq⟩

theorem select (s : Alphabet S) (x : T ⊆ S^(radius w i)) :
    Brief S w i (gen T) := by
  classical
  let X := (S^(radius w i)).filter fun z => z ∈ gen T
  refine ⟨X,⟨mem_filter.mpr ⟨one_mem_pow s.unit,(gen T).one_mem⟩,?_⟩,filter_subset _ _,
    le_antisymm (gen_le.mpr fun _ hz => (mem_filter.mp hz).2) (gen_mono ?_)⟩
  · intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨inv_power s.inv a,(gen T).inv_mem b⟩
  · exact fun _ hz => mem_filter.mpr ⟨x hz,letter hz⟩

theorem early (s : Alphabet S) {x : G} (hx : x ∈ S) :
    Brief S w 0 (gen (spin S {x} w)) := by
  have t : ({x}:Finset G) ⊆ S^1 := by rw [pow_one];exact singleton_subset_iff.mpr hx
  exact select s ((spin_sub s t w).trans (pow_subset_pow_right s.unit (low w 0)))

theorem bracket (s : Alphabet S) (p : Budget w n D) (h : (S^D).card < 2^w)
    (e : i ≤ 2*n) [U.Normal] [V.Normal]
    (u : Brief S w i U) (v : Brief S w i V) : Brief S w (i+1) ⁅U,V⁆ := by
  obtain ⟨X,x,hx,rfl⟩ := u
  obtain ⟨Y,y,hy,rfl⟩ := v
  let b := 2*radius w i+2*radius w i
  have l := mono w e
  have r : (2*w+b)*w+b ≤ D := by
    unfold b
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)).trans p.fit
  have u' := cross_sub s hx hy
  have nrm := short_normal s (cross_alpha x y) u'
    ((card_le_card (pow_subset_pow_right s.unit r)).trans_lt h)
  have eq := gen_spun_cross s x y (gen_power hx) (gen_power hy)
    le_normalizer_of_normal le_normalizer_of_normal nrm
  refine ⟨_,spin_alpha s (cross_alpha x y) w,
    (spin_sub s u' w).trans (pow_subset_pow_right s.unit ?_),eq⟩
  have z : radius w (i+1) = radius w i*8 := by rw [radius,radius,pow_succ,← mul_assoc]
  have low' := low w i
  omega

omit [DecidableEq G] in
theorem normal [H.Normal] (k : ℕ) : (derivedAt H k).Normal :=
  normalizer_eq_top_iff.mp (top_unique (derivedAt_norm le_normalizer_of_normal k))

theorem derived (s : Alphabet S) (p : Budget w n D) (h : (S^D).card < 2^w)
    [H.Normal] (u : Brief S w 0 H) (e : i ≤ 2*n) : Brief S w i (derivedAt H i) := by
  induction i with
  | zero => exact u
  | succ i ih =>
    have e' : i ≤ 2*n := by omega
    have := normal (H:=H) i
    exact bracket s p h e' (ih e') (ih e')

end Growth.NormalShort
end

/- Growth project. Two normal nilpotent subgroups generate a nilpotent subgroup.
All subgroups are viewed inside the same ambient group. -/
@[expose] public noncomputable section

namespace Growth.NormalSum
open BGT.Gap Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {A B U V J : Subgroup G} {r s i j : ℕ}

def Nil (H : Subgroup G) : Prop := ∃ n, down H H n = ⊥

theorem zero : Nil (⊥ : Subgroup G) := ⟨0,rfl⟩

theorem image (f : G →* G) (h : Nil A) : Nil (A.map f) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,by rw [← down_map,h,Subgroup.map_bot]⟩

theorem decrease (h : Nil A) (e : U ≤ A) (ne : U ≠ ⊥) : ¬ U ≤ ⁅U,A⁆ := by
  intro le
  obtain ⟨n,hn⟩ := h
  have sub (t) : U ≤ down A A t := by
    induction t with
    | zero => exact e
    | succ t ih => exact le.trans (commutator_mono ih le_rfl)
  exact ne (bot_unique ((sub n).trans hn.le))

theorem distributes (n : A ⊔ B ≤ normalizer (U : Set G)) :
    ⁅A ⊔ B,U⁆ ≤ ⁅A,U⁆ ⊔ ⁅B,U⁆ := by
  rw [sup_eq_closure] at n ⊢
  apply comm_from_closure n
  intro x hx y hy
  rcases hx with hx|hx
  · exact (show ⁅A,U⁆ ≤ ⁅A,U⁆ ⊔ ⁅B,U⁆ from le_sup_left) (commutator_mem_commutator hx hy)
  · exact (show ⁅B,U⁆ ≤ ⁅A,U⁆ ⊔ ⁅B,U⁆ from le_sup_right) (commutator_mem_commutator hx hy)

theorem unions (a : A ≤ J) (b : B ≤ J) (n : ℕ) :
    down J (A ⊔ B) n ≤ down J A n ⊔ down J B n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [down,down,down]
    refine (commutator_mono ih le_rfl).trans (distributes ?_)
    have e : down J J n ≤ J := down_le J.le_normalizer _
    exact (sup_le ((down_mono le_rfl a n).trans e) ((down_mono le_rfl b n).trans e)).trans
      J.le_normalizer

theorem invariant (a : J ≤ normalizer (A : Set G)) (t : ℕ) :
    J ≤ normalizer (down A J t : Set G) := by
  induction t with
  | zero => exact J.le_normalizer
  | succ t ih => exact normalizes_bracket ih a

theorem combine (e : A ⊔ B = J)
    (a : J ≤ normalizer (A : Set G)) (b : J ≤ normalizer (B : Set G))
    (p : down A J (r+i) = ⊥) (q : down B J (s+j) = ⊥) :
    down J (down A J r ⊓ down B J s) (i+j) = ⊥ := by
  have aj : A ≤ J := le_sup_left.trans e.le
  have bj : B ≤ J := le_sup_right.trans e.le
  induction i generalizing r s j with
  | zero =>
    rw [add_zero] at p
    apply bot_unique
    exact (down_le (norm_inf (invariant a _) (invariant b _)) _).trans (inf_le_left.trans p.le)
  | succ i ih =>
    induction j generalizing s with
    | zero =>
      rw [add_zero] at q
      apply bot_unique
      exact (down_le (norm_inf (invariant a _) (invariant b _)) _).trans (inf_le_right.trans q.le)
    | succ j ih' =>
      let X := down A J r
      let Y := down B J s
      have x : J ≤ normalizer (X : Set G) := invariant a _
      have y : J ≤ normalizer (Y : Set G) := invariant b _
      have nx : ⁅X ⊓ Y,A⁆ ≤ down A J (r+1) ⊓ Y :=
        le_inf (commutator_mono inf_le_left le_rfl)
          ((commutator_mono inf_le_right aj).trans (le_normalizer_iff_commutator_le_left.mp y))
      have ny : ⁅X ⊓ Y,B⁆ ≤ X ⊓ down B J (s+1) :=
        le_inf ((commutator_mono inf_le_left bj).trans (le_normalizer_iff_commutator_le_left.mp x))
          (commutator_mono inf_le_right le_rfl)
      have d : ⁅X ⊓ Y,J⁆ ≤ ⁅X ⊓ Y,A⁆ ⊔ ⁅X ⊓ Y,B⁆ := by
        have t := distributes (U:=X ⊓ Y) (e.le.trans (norm_inf x y))
        rw [e,commutator_comm J,commutator_comm A,commutator_comm B] at t
        exact t
      have xx : ⁅X ⊓ Y,A⁆ ≤ J := (commutator_mono_right aj).trans (comm_closed
        ((inf_le_left.trans (down_le (aj.trans J.le_normalizer) r)).trans J.le_normalizer))
      have yy : ⁅X ⊓ Y,B⁆ ≤ J := (commutator_mono_right bj).trans (comm_closed
        ((inf_le_left.trans (down_le (aj.trans J.le_normalizer) r)).trans J.le_normalizer))
      have f := ih (r:=r+1) (s:=s) (j:=j+1) (by rwa [show r+1+i=r+(i+1) by omega]) q
      have g := ih' (s:=s+1) (by rwa [show s+1+j=s+(j+1) by omega])
      have l : down J ⁅X ⊓ Y,A⁆ (i+1+j) ≤ ⊥ := by
        rw [show i+1+j=i+(j+1) by omega]
        exact (down_mono le_rfl nx _).trans f.le
      have m : down J ⁅X ⊓ Y,B⁆ (i+1+j) ≤ ⊥ := (down_mono le_rfl ny _).trans g.le
      rw [show i+1+(j+1)=i+1+j+1 by omega,down_first]
      exact bot_unique ((down_mono le_rfl d _).trans ((unions xx yy _).trans (sup_le l m)))

theorem join (na : Nil A) (nb : Nil B) (aj : A ≤ J) (bj : B ≤ J)
    (a : J ≤ normalizer (A : Set G)) (b : J ≤ normalizer (B : Set G)) : Nil (A ⊔ B) := by
  obtain ⟨i,hi⟩ := na
  obtain ⟨j,hj⟩ := nb
  have u := (sup_le aj bj).trans a
  have v := (sup_le aj bj).trans b
  have p : down A (A ⊔ B) (0+(i+1)) = ⊥ := by
    rw [zero_add,down_first]
    exact bot_unique ((down_mono le_rfl (comm_closed u) _).trans hi.le)
  have q : down B (A ⊔ B) (0+(j+1)) = ⊥ := by
    rw [zero_add,down_first]
    exact bot_unique ((down_mono le_rfl (comm_closed v) _).trans hj.le)
  have t := combine rfl u v p q
  rw [down,down,inf_idem] at t
  exact ⟨_,t⟩

end Growth.NormalSum
end

/- Growth project. A subnormal nonabelian simple subgroup is normal in its
normal closure. The proof uses only commutators. -/
@[expose] public noncomputable section

namespace Growth.NormalSimple
open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {A B J K V : Subgroup G}

inductive PathUp (A : Subgroup G) : Subgroup G → Prop
  | start : PathUp A A
  | step {J K : Subgroup G} (path : PathUp A J) (sub : J ≤ K)
      (norm : K ≤ normalizer (J : Set G)) : PathUp A K

def Simple (A : Subgroup G) : Prop :=
  ∀ N : Subgroup G, N ≤ A → A ≤ normalizer (N : Set G) → N = ⊥ ∨ N = A

theorem below (p : PathUp A J) : A ≤ J := by
  induction p with
  | start => exact le_rfl
  | step _ e _ ih => exact ih.trans e

theorem restrict (p : PathUp A J) (v : A ≤ V) : PathUp A (J ⊓ V) := by
  induction p with
  | start => rw [inf_eq_left.mpr v]; exact .start
  | @step K L _ e n ih =>
    exact ih.step (inf_le_inf e le_rfl)
      ((le_inf (inf_le_left.trans n) (inf_le_right.trans V.le_normalizer)).trans
        inf_normalizer_le_normalizer_inf)

theorem transport (p : PathUp A J) (f : G →* G) : PathUp (A.map f) (J.map f) := by
  induction p with
  | start => exact .start
  | @step K L _ e n ih =>
    exact ih.step (Subgroup.map_mono e) ((Subgroup.map_mono n).trans (K.le_normalizer_map f))

theorem split (s : Simple A) (pf : ⁅A,A⁆ = A) (p : PathUp A J)
    (e : V ≤ J) (n : J ≤ normalizer (V : Set G)) : A ≤ V ∨ ⁅A,V⁆ = ⊥ := by
  induction p generalizing V with
  | start =>
    rcases s V e n with hz|ha
    · right
      rw [hz]
      simp
    · exact Or.inl ha.ge
  | @step K L q sub norm ih =>
    have cv : ⁅A,V⁆ ≤ K ⊓ V := le_inf
      ((commutator_mono (below q) le_rfl).trans (le_normalizer_iff_commutator_le_left.mp (e.trans norm)))
      (le_normalizer_iff_commutator_le_right.mp (((below q).trans sub).trans n))
    have nv : K ≤ normalizer ((K ⊓ V : Subgroup G) : Set G) :=
      (le_inf K.le_normalizer (sub.trans n)).trans inf_normalizer_le_normalizer_inf
    rcases ih (V:=K ⊓ V) inf_le_left nv with h|h
    · exact Or.inl (h.trans inf_le_right)
    right
    have f : ⁅⁅A,V⁆,A⁆ = ⊥ := by
      rw [commutator_comm _ A]
      exact bot_unique ((commutator_mono le_rfl cv).trans h.le)
    have b : ⁅⁅A,A⁆,V⁆ = ⊥ :=
      commutator_commutator_eq_bot_of_rotate f (by rw [commutator_comm V A]; exact f)
    rwa [pf] at b

theorem compare (s : Simple A) (pf : ⁅A,A⁆ = A) (p : PathUp A J)
    (q : PathUp B J) : A ≤ B ∨ ⁅A,B⁆ = ⊥ := by
  induction q with
  | start => exact Or.inl (below p)
  | @step K L path sub norm ih =>
    rcases split s pf p sub norm with h|h
    · have e := restrict p h
      rw [inf_eq_right.mpr sub] at e
      exact ih e
    · exact Or.inr (bot_unique ((commutator_mono le_rfl (below path)).trans h.le))

theorem conjugate (s : Simple A) (pf : ⁅A,A⁆ = A) (p : PathUp A ⊤) (g : G) :
    A ≤ normalizer (A.map (MulAut.conj g).toMonoidHom : Set G) := by
  let f := MulAut.conj g
  have q := transport p f.toMonoidHom
  rw [Subgroup.map_top_of_surjective _ f.surjective] at q
  rcases compare s pf p q with h|h
  · exact h.trans (A.map f.toMonoidHom).le_normalizer
  exact le_normalizer_iff_commutator_le_right.mpr (h.le.trans bot_le)

theorem normalizes (s : Simple A) (pf : ⁅A,A⁆ = A) (p : PathUp A ⊤) :
    normalClosure (A : Set G) ≤ normalizer (A : Set G) := by
  refine (Subgroup.closure_le _).mpr ?_
  intro y hy
  obtain ⟨x,hx,c⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain ⟨g,rfl⟩ := isConj_iff.mp c
  let f := (MulAut.conj g⁻¹).toMonoidHom
  let k := (MulAut.conj g).toMonoidHom
  have eq : (A.map f).map k = A := by
    rw [Subgroup.map_map]
    have id : k.comp f = MonoidHom.id G := by
      ext z
      change g*(g⁻¹*z*(g⁻¹)⁻¹)*g⁻¹ = z
      simp [mul_assoc]
    rw [id,Subgroup.map_id]
  have a : A ≤ normalizer (A.map f : Set G) := conjugate s pf p g⁻¹
  have v := (Subgroup.map_mono a).trans ((A.map f).le_normalizer_map k)
  rw [eq] at v
  exact v (mem_map_of_mem k hx)

end Growth.NormalSimple
end

/- Growth project. Auxiliary proofs on short normal subgroups. -/
@[expose] public noncomputable section

namespace Growth.NormalPush
open BGT.Gap BGT.Walks NormalOrbit NormalSum
open Subgroup Finset
open scoped Pointwise commutatorElement

def InNil {G : Type} [Group G] (J : Subgroup G) (x : G) : Prop :=
  ∃ A : Subgroup G, A ≤ J ∧ J ≤ normalizer (A : Set G) ∧ Nil A ∧ x ∈ A

variable {G : Type} [Group G] {J K N : Subgroup G} {S T : Finset G}
    {x y : G} {w : ℕ}

theorem nil_sub (h : Nil J) (le : K ≤ J) : Nil K := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,bot_unique ((down_mono le le n).trans hn.le)⟩

theorem nil_conj (u : InNil J x) (n : y ∈ normalizer (J : Set G)) : InNil J (y*x*y⁻¹) := by
  obtain ⟨A,a,b,h,hx⟩ := u
  let f := (MulAut.conj y).toMonoidHom
  have eq : J.map f = J := mem_normalizer_iff_map_conj_eq.mp n
  exact ⟨A.map f,(Subgroup.map_mono a).trans eq.le,
    eq.ge.trans ((Subgroup.map_mono b).trans (A.le_normalizer_map f)),
    NormalSum.image f h,mem_map_of_mem f hx⟩

theorem collect (u : ∀ x ∈ T, InNil J x) :
    ∃ A : Subgroup G, A ≤ J ∧ J ≤ normalizer (A : Set G) ∧ Nil A ∧ gen T ≤ A := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨⊥,bot_le,le_normalizer_of_normal,NormalSum.zero,gen_le.mpr (by simp)⟩
  | @insert t T _ ih =>
    obtain ⟨A,a,b,h,hx⟩ := u t (mem_insert_self ..)
    obtain ⟨B,c,d,k,le⟩ := ih (fun x hx => u x (mem_insert_of_mem hx))
    refine ⟨A ⊔ B,sup_le a c,(le_inf b d).trans (inf_normalizer_le_normalizer_sup _ _),
      NormalSum.join h k a c b d,gen_le.mpr ?_⟩
    intro x hx'
    rcases mem_insert.mp hx' with rfl|hx'
    · exact (show A ≤ A ⊔ B from le_sup_left) hx
    · exact (show B ≤ A ⊔ B from le_sup_right) (le (letter hx'))

variable [DecidableEq G]

/-- The generating set for the next group is chosen afresh in S. The
length of x itself does not grow with the number of steps in the series. -/
theorem extend (s : Alphabet S) (bd : (S^((2*w+1)*w+1)).card < 2^w)
    (sub : J ≤ K) (n : K ≤ normalizer (J : Set G)) (genK : ∃ Y : Finset G, Y ⊆ S ∧ gen Y = K)
    (hx : x ∈ S) (u : InNil J x) : InNil K x := by
  classical
  let T := S.filter fun z => z ∈ K
  have e : T ⊆ S := filter_subset _ _
  have t : Alphabet T := by
    refine ⟨mem_filter.mpr ⟨s.unit,K.one_mem⟩,?_⟩
    intro z hz
    obtain ⟨l,r⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨s.inv z l,K.inv_mem r⟩
  have eq : gen T = K := by
    obtain ⟨Y,sy,ey⟩ := genK
    exact le_antisymm (gen_le.mpr fun z hz => (mem_filter.mp hz).2)
      (ey.ge.trans (gen_mono fun _ hz => mem_filter.mpr ⟨sy hz,ey.le (letter hz)⟩))
  have mem : x ∈ J := by obtain ⟨A,a,_,_,h⟩ := u; exact a h
  have ht : x ∈ T := mem_filter.mpr ⟨hx,sub mem⟩
  have l : x ∈ T^1 := by rwa [pow_one]
  have nt := orbit t l ((card_le_card (pow_subset_pow_left e)).trans_lt bd)
  rw [eq] at nt
  have all : ∀ z ∈ spin T {x} w, InNil J z := by
    intro z hz
    obtain ⟨g,hg,a,ha,rfl⟩ := mem_spin.mp hz
    rw [mem_singleton.mp ha]
    exact nil_conj u (n (eq.le (word hg)))
  obtain ⟨A,a,_,nil,small⟩ := collect all
  exact ⟨_,small.trans (a.trans sub),nt,nil_sub nil small,
    letter (spin_base t (mem_singleton_self x))⟩

end Growth.NormalPush

namespace Growth.NormalAscent
open BGT.Gap BGT.Gap.Power BGT.Walks NormalSimple NormalSum NormalPush
open Subgroup Finset
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {J K : Subgroup G} {S : Finset G} {w : ℕ}

def Start (S : Finset G) (J : Subgroup G) : Prop :=
  (∃ x ∈ S, x ≠ 1 ∧ InNil J x) ∨
  ∃ A : Subgroup G, A ≠ ⊥ ∧ (∀ x ∈ A, x ∈ S) ∧ Simple A ∧ ⁅A,A⁆ = A ∧ PathUp A J

theorem abel (x : G) (hx : x ∈ S) (hne : x ≠ 1) (xk : x ∈ K) (ab : ⁅K,K⁆ = ⊥) :
    Start S K :=
  Or.inl ⟨x,hx,hne,K,le_rfl,K.le_normalizer,⟨1,ab⟩,xk⟩

theorem point (ne : K ≠ ⊥) : ∃ x ∈ K, x ≠ (1:G) := by
  obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ne
  exact ⟨x.val,x.property,fun he => hx (Subtype.ext he)⟩

theorem full_simple (ne : K ≠ ⊥) (sm : Simple K) (short : ∀ x ∈ K, x ∈ S) :
    Start S K := by
  rcases sm ⁅K,K⁆ (commutator_le_self K) (normalizer_commutator_ge_left K K) with h|h
  · obtain ⟨x,hx,hne⟩ := point ne
    exact abel x (short x hx) hne hx h
  · exact Or.inr ⟨K,ne,short,sm,h,.start⟩

theorem cyclic (ne : K ≠ ⊥) {x : G} (hx : x ∈ S) (xk : x ∈ K)
    (powers : ∀ y ∈ K, ∃ i : ℤ, (x^i)⁻¹*y ∈ (⊥ : Subgroup G)) :
    Start S K := by
  have p (y : G) (hy : y ∈ K) : ∃ i : ℤ, x^i = y := by
    obtain ⟨i,hi⟩ := powers y hy
    exact ⟨i,inv_mul_eq_one.mp (mem_bot.mp hi)⟩
  have xne : x ≠ 1 := by
    intro he
    obtain ⟨y,hy,hne⟩ := point ne
    obtain ⟨i,rfl⟩ := p y hy
    exact hne (by simp [he])
  refine abel x hx xne xk (bot_unique (commutator_le.mpr ?_))
  intro y hy z hz
  obtain ⟨i,rfl⟩ := p y hy
  obtain ⟨j,rfl⟩ := p z hz
  exact mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (by rw [← zpow_add,← zpow_add,add_comm]))

variable [DecidableEq G]

theorem carry (s : Alphabet S) (bd : (S^((2*w+1)*w+1)).card < 2^w)
    (le : J ≤ K) (n : K ≤ normalizer (J : Set G)) (g : ∃ Y : Finset G, Y ⊆ S ∧ gen Y = K)
    (a : Start S J) : Start S K := by
  rcases a with ⟨x,hx,ne,u⟩|⟨A,ne,short,sm,pf,path⟩
  · exact Or.inl ⟨x,hx,ne,NormalPush.extend s bd le n g hx u⟩
  exact Or.inr ⟨A,ne,short,sm,pf,path.step le n⟩

theorem bounded (s : Alphabet S) (bd : (S^((2*w+1)*w+1)).card < 2^w)
    (ne : K ≠ ⊥) (short : ∀ x ∈ K, x ∈ S) : Start S K := by
  classical
  let letters (H : Subgroup G) := S.filter (fun x => x ∈ H)
  suffices ∀ m : ℕ, ∀ H : Subgroup G, H ≠ ⊥ → (∀ x ∈ H, x ∈ S) →
      (letters H).card ≤ m → Start S H from this _ K ne short le_rfl
  intro m
  induction m with
  | zero =>
    intro H _ u c
    have t : 0 < (letters H).card := card_pos.mpr
      ⟨1,mem_filter.mpr ⟨u 1 H.one_mem,H.one_mem⟩⟩
    omega
  | succ m ih =>
    intro H hn u c
    by_cases sm : Simple H
    · exact full_simple hn sm u
    unfold Simple at sm
    push Not at sm
    obtain ⟨N,sub,n,nn,nh⟩ := sm
    have d : (letters N).card < (letters H).card := by
      apply card_lt_card
      refine ⟨?_,?_⟩
      · intro z hz
        obtain ⟨a,b⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨a,sub b⟩
      · intro h
        exact nh (le_antisymm sub fun z hz =>
          (mem_filter.mp (h (mem_filter.mpr ⟨u z hz,hz⟩))).2)
    have e : gen (letters H) = H := le_antisymm (gen_le.mpr fun _ hz => (mem_filter.mp hz).2)
      (fun z hz => letter (mem_filter.mpr ⟨u z hz,hz⟩))
    exact carry s bd sub n ⟨letters H,filter_subset _ _,e⟩
      (ih N nn (fun z hz => u z (sub hz)) (by omega))

theorem start (s : Alphabet S) (bd : (S^((2*w+1)*w+1)).card < 2^w)
    (chain : SeriesAt S K) (ne : K ≠ ⊥) : Start S K := by
  induction chain with
  | start => exact (ne rfl).elim
  | @step J K path sub n step ih =>
    by_cases j : J = ⊥
    · subst J
      rcases step with h|⟨x,hx,xk,p⟩
      · apply bounded s bd ne
        intro z hz
        obtain ⟨y,hy,_,he⟩ := h z hz
        exact inv_mul_eq_one.mp (mem_bot.mp he) ▸ hy
      · exact cyclic ne hx xk p
    have g := (path.step sub n step).inside
    exact carry s bd sub n g (ih j)

end Growth.NormalAscent
end

/- A short normal subgroup with no nontrivial two-letter commutator-subgroup
element. Only the generating alphabet has to be finite. -/
@[expose] public noncomputable section

namespace Growth.NormalMinimal
open BGT.Gap BGT.Walks NormalRelative NormalSum NormalPush
open Subgroup Finset
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S X : Finset G} {A K N : Subgroup G}
    {a b w D : ℕ}

def meets (S : Finset G) (a : ℕ) (N : Subgroup G) : Prop :=
  ∃ x ∈ S^a, x ∈ N ∧ x ≠ 1

/-- The minimum is taken over the number of elements in the ball,
so no finiteness of N or G is needed. -/
theorem minimum [N.Normal] (u : meets S a N) :
    ∃ A : Subgroup G, A ≤ N ∧ A.Normal ∧ meets S a A ∧
      ∀ V : Subgroup G, V ≤ A → V.Normal → meets S a V →
        portion S A a ⊆ portion S V a := by
  classical
  let p := fun k => ∃ U : Subgroup G, U ≤ N ∧ U.Normal ∧ meets S a U ∧
    (portion S U a).card = k
  have ex : ∃ k : ℕ, p k := ⟨_,N,le_rfl,inferInstance,u,rfl⟩
  obtain ⟨U,le,n,y,eq⟩ := Nat.find_spec ex
  refine ⟨U,le,n,y,?_⟩
  intro V sub norm h
  by_contra no
  have small : portion S V a ⊆ portion S U a := fun _ e =>
    NormalRelative.mem.mpr ⟨(NormalRelative.mem.mp e).1,sub (NormalRelative.mem.mp e).2⟩
  have lt := card_lt_card (show portion S V a ⊂ portion S U a from ⟨small,no⟩)
  exact (Nat.find_min' ex ⟨V,sub.trans le,norm,h,rfl⟩).not_gt (lt.trans_eq eq)

theorem first (s : Alphabet S) (top : gen S = ⊤)
    (ap : 2 ≤ a) (p : (2*w+a)*w+a+1 ≤ D) (bd : (S^D).card < 2^w*S.card)
    [N.Normal] (u : meets S a N)
    (down : ∀ U : Subgroup G, U ≤ N → U ≠ ⊥ → ¬ U ≤ ⁅U,U⁆) :
    ∃ K : Subgroup G, K ≤ N ∧ K.Normal ∧ K ≠ ⊥ ∧
      portion S ⁅K,K⁆ 2 = {1} ∧ ∃ X : Finset G, Alphabet X ∧ X ⊆ S^(2*w+a) ∧ gen X = K := by
  obtain ⟨A,le,n,⟨x,hx,xA,nx⟩,best⟩ := minimum u
  let X := spin S (portion S A a) w
  have k : (gen X).Normal := short s top ap p bd
  have i : gen X ≤ A := spin_le_of_norm le_normalizer_of_normal contained _
  have z : gen X ≠ ⊥ := by
    intro e
    have y : x ∈ gen X := letter (spin_base s (NormalRelative.mem.mpr ⟨hx,xA⟩))
    rw [e] at y
    exact nx (mem_bot.mp y)
  refine ⟨_,i.trans le,k,z,?_,X,spin_alpha s (alpha s) w,spin_sub s inside w,rfl⟩
  apply le_antisymm
  · intro y hy
    obtain ⟨f,g⟩ := NormalRelative.mem.mp hy
    apply mem_singleton.mpr
    by_contra no
    have m := best ⁅gen X,gen X⁆ ((commutator_le_self _).trans i)
      inferInstance ⟨y,s.pad f ap,g,no⟩
    exact down _ (i.trans le) z (spin_le_of_norm le_normalizer_of_normal
      ((gen_mono m).trans contained) _)
  · exact singleton_subset_iff.mpr (alpha s).unit

theorem nil (s : Alphabet S) (top : gen S = ⊤)
    (ap : 2 ≤ a) (p : (2*w+a)*w+a+1 ≤ D) (bd : (S^D).card < 2^w*S.card)
    [N.Normal] (u : meets S a N) (hn : Nil N) :
    ∃ K : Subgroup G, K.Normal ∧ Nil K ∧ K ≠ ⊥ ∧
      portion S ⁅K,K⁆ 2 = {1} ∧ ∃ X : Finset G, Alphabet X ∧ X ⊆ S^(2*w+a) ∧ gen X = K := by
  obtain ⟨K,i,n,h⟩ := first s top ap p bd u fun _ l ne =>
    decrease (nil_sub hn l) le_rfl ne
  exact ⟨K,n,nil_sub hn i,h⟩

/-- Any short subset of the derived subgroup is subject to the
absolute volume bound. -/
theorem absolute (s : Alphabet S) (bd : (S^D).card < 2^w*S.card)
    (ker : portion S N 2 = {1}) (e : gen X ≤ N)
    (l : X ⊆ S^a) (p : a+1 ≤ D) : X.card < 2^w := by
  have h := NormalRelative.bound s (fun _ hx => e (letter hx)) l p bd
  rwa [ker,card_singleton,mul_one] at h

end Growth.NormalMinimal
end
