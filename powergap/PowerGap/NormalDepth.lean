/- A local count in a nilpotent subgroup and its last nontrivial derived term.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Group
public import GrowthGap.ShortTower
public import PowerGap.NormalSeeds
public import GrowthGap.GapLeibniz
public import GrowthGap.ShortNormal
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/- Growth project. Short products forced by a balanced nontrivial commutator. -/
@[expose] public noncomputable section

namespace Growth.NormalForest
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

abbrev hull (x : G) := normalClosure ({x} : Set G)
abbrev avoid (x : G) := centralizer (hull x : Set G)

theorem start (x : G) : x ∈ hull x :=
  subset_normalClosure (Set.mem_singleton x)

theorem small {K : Subgroup G} [K.Normal] {x : G} (h : x ∈ K) : hull x ≤ K :=
  normalClosure_le_normal (Set.singleton_subset_iff.mpr h)

theorem inward (x y : G) : avoid x ≤ avoid ⁅x,y⁆ ∧ avoid y ≤ avoid ⁅x,y⁆ := by
  have p : ⁅x,y⁆ ∈ ⁅hull x,hull y⁆ := commutator_mem_commutator (start x) (start y)
  exact ⟨centralizer_le (small (commutator_le_left _ _ p)),
    centralizer_le (small (commutator_le_right _ _ p))⟩

theorem descend {K : Subgroup G} [K.Normal] {x y : G} (h : ⁅x,y⁆ ∉ K) :
    x ∉ K ⊔ avoid y ∧ y ∉ K := by
  have t : ⁅x,y⁆ ∈ ⁅hull x,hull y⁆ := commutator_mem_commutator (start x) (start y)
  refine ⟨?_,fun hy => h (small hy (commutator_le_right _ _ t))⟩
  intro hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup_of_normal_left.mp hx
  have e : y*v = v*y := mem_centralizer_iff.mp hv y (start y)
  have he : ⁅u*v,y⁆ = ⁅u,y⁆ := by
    rw [commutatorElement_def,commutatorElement_def,mul_assoc u v y,← e]
    group
  rw [he] at h
  exact h (commutator_le_left K (hull y) (commutator_mem_commutator hu (start y)))

/-- All leaves are short. Each commutes with its entire normal closure. -/
def tree (X : Set G) : ℕ → G → Prop
  | 0, x => x ∈ X ∧ x ∈ avoid x
  | n+1, a => ∃ x y, tree X n x ∧ tree X n y ∧ a = ⁅x,y⁆

theorem outside {K : Subgroup G} {x : G} (hx : x ∉ K) (i j : Bool)
    (h : (if i then x else 1)⁻¹ * (if j then x else 1) ∈ K) : i = j := by
  cases i <;> cases j <;> simp_all

def pair (n : ℕ) : Fin (2^(2^(n+1))) ≃ Fin (2^(2^n)) × Fin (2^(2^n)) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,
    pow_succ 2 n,mul_two,pow_add])

/-- At a branching, separate the left products modulo the centralizer of the
right root as well as K. Every product from the right centralizes that root. -/
theorem branches (B : ℕ → Set G) (b : ℕ) (one : (1:G) ∈ B b)
    (mul : ∀ i j, ∀ x ∈ B i, ∀ y ∈ B j, x*y ∈ B (i+j))
    {n : ℕ} {x : G} (hx : tree (B b) n x) (K : Subgroup G) [K.Normal] (h : x ∉ K) :
    ∃ f : Fin (2^(2^n)) → G, (∀ i, f i ∈ B (2^n*b)) ∧ (∀ i, f i ∈ avoid x) ∧
      ∀ i j, (f i)⁻¹ * f j ∈ K → i = j := by
  induction n generalizing x K with
  | zero =>
    obtain ⟨h1,h2⟩ := hx
    let e := finTwoEquiv
    refine ⟨fun i => if e i then x else 1,?_,?_,fun i j h' => e.injective (outside h _ _ h')⟩
    · intro i
      change (if e i then x else 1) ∈ B (2^0*b)
      rw [show (2:ℕ)^0*b = b by simp]
      split <;> assumption
    · intro i
      change (if e i then x else 1) ∈ avoid x
      split
      · exact h2
      · exact (avoid x).one_mem
  | succ n ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hx
    have hd := descend h
    obtain ⟨f,hf,cf,ef⟩ := ih hu (K ⊔ avoid v) hd.1
    obtain ⟨g,hg,cg,eg⟩ := ih hv K hd.2
    refine ⟨fun i => f (pair n i).1 * g (pair n i).2,?_,?_,?_⟩
    · intro i
      change f (pair n i).1 * g (pair n i).2 ∈ B (2^(n+1)*b)
      rw [show (2:ℕ)^(n+1)*b=2^n*b+2^n*b by rw [pow_succ,mul_two,add_mul]]
      exact mul _ _ _ (hf _) _ (hg _)
    · intro i
      exact (avoid ⁅u,v⁆).mul_mem ((inward u v).1 (cf _)) ((inward u v).2 (cg _))
    · intro i j hij
      let a := pair n i
      let c := pair n j
      change (f a.1*g a.2)⁻¹*(f c.1*g c.2) ∈ K at hij
      let P := K ⊔ avoid v
      have hf' : a.1 = c.1 := by
        apply ef
        have hh : g a.2 * ((f a.1*g a.2)⁻¹*(f c.1*g c.2)) * (g c.2)⁻¹ ∈ P :=
          P.mul_mem (P.mul_mem ((show avoid v ≤ P from le_sup_right) (cg _)) ((show K ≤ P from le_sup_left) hij)) (P.inv_mem ((show avoid v ≤ P from le_sup_right) (cg _)))
        simpa [mul_assoc] using hh
      rw [hf'] at hij
      have hg' : a.2 = c.2 := eg _ _ (by simpa [mul_assoc] using hij)
      exact (pair n).injective (Prod.ext hf' hg')

end Growth.NormalForest
end

/- Growth project. Detect a normal abelian subgroup if the final tier vanishes. -/
@[expose] public noncomputable section

namespace Growth.NormalTower
open BGT.Gap BGT.Walks NormalOrbit Subgroup Finset
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [DecidableEq G] {S X T B : Finset G} {w n : ℕ}

omit [DecidableEq G] in
theorem nontrivial (h : gen T ≠ ⊥) : ∃ x ∈ T, x ≠ 1 := by
  by_contra! bad
  exact h (bot_unique (gen_le.mpr fun x hx => mem_bot.mpr (bad x hx)))

omit [DecidableEq G] in
theorem abelian (i : gen T ≤ gen S) (nrm : gen S ≤ normalizer (gen T : Set G))
    (h : gen T ≠ ⊥) (b : T ⊆ B) (dead : ⁅gen T,gen T⁆ = ⊥) : witness B (gen S) := by
  obtain ⟨x,hx,ne⟩ := nontrivial h
  refine Or.inr ⟨gen T,i,nrm,⟨x,b hx,letter hx,ne⟩,Or.inl (on_letters ?_)⟩
  intro y hy z hz
  have hmem : ⁅y,z⁆ ∈ ⁅gen T,gen T⁆ := commutator_mem_commutator (letter hy) (letter hz)
  rwa [dead,mem_bot] at hmem

theorem survive (tower : ShortTower S X B w n)
    (nrm : gen S ≤ normalizer (gen X : Set G)) (le : gen X ≤ gen S)
    (ne : gen X ≠ ⊥) (bad : ¬ witness B (gen S)) :
    gen (tier S X w n) ≠ ⊥ := by
  suffices ∀ j ≤ n, gen (tier S X w j) ≠ ⊥ from this n le_rfl
  intro j hj
  induction j with
  | zero => exact ne
  | succ j ih =>
    intro hz
    have t := tower.eq j (by omega)
    have hne := ih (by omega)
    have i : gen (tier S X w j) ≤ gen S := t.le.trans ((derivedAt_le _ _).trans le)
    have m : gen S ≤ normalizer (gen (tier S X w j) : Set G) := by
      rw [t]
      exact derivedAt_norm nrm _
    apply bad
    apply abelian i m hne (tower.sub j (by omega))
    rw [tower.eq _ hj,derivedAt] at hz
    rwa [t]

end Growth.NormalTower
end

/- Growth project. Counting in the derived series of a nilpotent subgroup. -/
@[expose] public noncomputable section

namespace Growth.NormalDepth
open BGT.Gap BGT.Walks NormalOrbit NormalTower NormalShort NormalSum
open Subgroup Finset
set_option maxHeartbeats 600000
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {H U V : Subgroup G}

theorem rotate [U.Normal] [V.Normal] : ⁅U,⁅V,V⁆⁆ ≤ ⁅⁅U,V⁆,V⁆ := by
  rw [commutator_comm U ⁅V,V⁆]
  apply BGT.Gap.three
  · rw [commutator_comm V U]
  exact le_rfl

theorem separate {P Q : Subgroup G} {a b c d : G}
    (bq : b ∈ Q) (dq : d ∈ Q) (sub : P ≤ Q) (h : (a*b)⁻¹*(c*d) ∈ P) :
    a⁻¹*c ∈ Q := by
  have e := Q.mul_mem (Q.mul_mem bq (sub h)) (Q.inv_mem dq)
  simpa [mul_assoc] using e

variable [DecidableEq G] {S : Finset G} {w D n i j : ℕ}

/-- The length of a representative is bounded by the number of leaves
times a fixed bound for all intermediate generating sets. -/
theorem count (s : Alphabet S) (p : Budget w n D) (h : (S^D).card < 2^w)
    [H.Normal] (hn : Nil H) (a : Brief S w 0 H)
    (j i : ℕ) (lo : j ≤ i) (hi : i+j ≤ 2*n)
    [U.Normal] (e : U ≤ H) (u : Brief S w i U) (ne : ⁅U,derivedAt H j⁆ ≠ ⊥) :
    ∃ f : Fin (2^(2^j)) → G,
      (∀ l, f l ∈ U) ∧ (∀ l, f l ∈ S^(2^j*NormalShort.radius w (2*n))) ∧
      ∀ l k, (f l)⁻¹*f k ∈ ⁅U,derivedAt H j⁆ → l = k := by
  induction j generalizing i U with
  | zero =>
    have un : U ≠ ⊥ := by
      intro hz
      exact ne (bot_unique ((commutator_le_left _ _).trans hz.le))
    have no := decrease hn e un
    obtain ⟨X,_,hx,eq⟩ := u
    obtain ⟨x,hx',out⟩ : ∃ x ∈ X, x ∉ ⁅U,H⁆ := by
      by_contra! bad
      exact no (eq.ge.trans (gen_le.mpr bad))
    have xu := eq.le (letter hx')
    have xs : x ∈ S^(NormalShort.radius w (2*n)) := s.pad (hx hx') (NormalShort.mono _ (by omega))
    let b := finTwoEquiv
    refine ⟨fun l => if b l then x else 1,?_,?_,fun l k hl => b.injective
      (NormalForest.outside out _ _ hl)⟩
    · intro l
      change (if b l then x else 1) ∈ U
      split
      · exact xu
      · exact U.one_mem
    · intro l
      change (if b l then x else 1) ∈ S^(2^0*NormalShort.radius w (2*n))
      rw [pow_zero,one_mul]
      split
      · exact xs
      · exact one_mem_pow s.unit
  | succ j ih =>
    let V := derivedAt H j
    have nv : V.Normal := NormalShort.normal _
    let M := ⁅U,V⁆
    have sub : ⁅U,derivedAt H (j+1)⁆ ≤ ⁅M,V⁆ := rotate
    have left : ⁅U,derivedAt H (j+1)⁆ ≤ M := sub.trans (commutator_le_left _ _)
    have nm : M.Normal := inferInstanceAs (⁅U,V⁆ : Subgroup G).Normal
    have mv : ⁅M,V⁆ ≠ ⊥ := fun he => ne (bot_unique (sub.trans he.le))
    have ml : M ≠ ⊥ := fun he => ne (bot_unique (left.trans he.le))
    have i' : i ≤ 2*n := by omega
    have v : Brief S w i V := advance s (by omega : j ≤ i) (derived s p h a (by omega))
    have m : Brief S w (i+1) M := bracket s p h i' u v
    obtain ⟨f,hf,sf,df⟩ := ih i (by omega) (by omega) e u ml
    obtain ⟨g,hg,sg,dg⟩ := ih (i+1) (by omega) (by omega)
      ((commutator_le_left U V).trans e) m mv
    let r := NormalForest.pair j
    refine ⟨fun l => f (r l).1*g (r l).2,?_,?_,?_⟩
    · intro l
      exact U.mul_mem (hf _) (commutator_le_left U V (hg _))
    · intro l
      change f (r l).1*g (r l).2 ∈ S^(2^(j+1)*NormalShort.radius w (2*n))
      exact mem_power_le s.unit (sf _) (sg _) (by rw [pow_succ 2 j,mul_two,add_mul])
    · intro t k htk
      change (f (r t).1*g (r t).2)⁻¹*(f (r k).1*g (r k).2) ∈ ⁅U,derivedAt H (j+1)⁆ at htk
      have ef := df _ _ (separate (hg _) (hg _) left htk)
      rw [ef] at htk
      have eg : (r t).2 = (r k).2 := dg _ _ (sub (by simpa [mul_assoc] using htk))
      exact r.injective (Prod.ext ef eg)

theorem vanish (s : Alphabet S) (p : Budget w n D) (h : (S^D).card < 2^w)
    [H.Normal] (hn : Nil H) (a : Brief S w 0 H) : derivedAt H (n+1) = ⊥ := by
  by_contra bad
  have nn := NormalShort.normal (H:=H) n
  obtain ⟨f,_,hf,df⟩ := count s p h hn a n n le_rfl (by omega)
    (derivedAt_le H n) (derived s p h a (by omega)) bad
  let F : Fin (2^(2^n)) → ↥(S^D) := fun i => ⟨f i,s.pad (hf i) p.count⟩
  have inj : Function.Injective F := by
    intro x y he
    have eq : f x = f y := congrArg Subtype.val he
    apply df
    rw [eq,inv_mul_cancel]
    exact Subgroup.one_mem _
  have l : 2^(2^n) ≤ (S^D).card := by simpa using Fintype.card_le_of_injective F inj
  exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) p.high).trans l)

theorem extract (s : Alphabet S) (top : gen S = ⊤) (p : Budget w n D)
    (h : (S^D).card < 2^w) [H.Normal] (hn : Nil H) (a : Brief S w 0 H)
    (ne : H ≠ ⊥) : witness (S^D) (gen S) := by
  by_contra bad
  have live (i : ℕ) (e : i ≤ n+1) : derivedAt H i ≠ ⊥ := by
    induction i with
    | zero => exact ne
    | succ i ih =>
      intro dead
      have b : i ≤ 2*n := by omega
      obtain ⟨X,_,hx,eq⟩ := derived s p h a b
      have nx : (gen X).Normal := eq.symm ▸ NormalShort.normal (H:=H) i
      apply bad
      apply abelian (T:=X) (by rw [top]; exact le_top) le_normalizer_of_normal
        (fun z => ih (by omega) (eq.symm.trans z))
        (hx.trans (pow_subset_pow_right s.unit (fits p b)))
      rw [eq]
      exact dead
  exact live _ le_rfl (vanish s p h hn a)


/-- Retain ambient normality even when the alphabet generates only H.
This is useful when the volume bound holds only inside H. -/
theorem terminal (s : Alphabet S) (p : Budget w n D) (h : (S^D).card < 2^w)
    [H.Normal] (hn : Nil H) (a : Brief S w 0 H) (ne : H ≠ ⊥) :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ⁅A,A⁆ = ⊥ ∧ Brief S w n A := by
  by_contra bad
  have live (i : ℕ) (e : i ≤ n+1) : derivedAt H i ≠ ⊥ := by
    induction i with
    | zero => exact ne
    | succ i ih =>
      intro dead
      exact bad ⟨derivedAt H i,NormalShort.normal _,ih (by omega),dead,
        advance s (by omega : i ≤ n) (derived s p h a (by omega))⟩
  exact live _ le_rfl (vanish s p h hn a)

end Growth.NormalDepth
end

/- Growth project. Transport the leaves and count distinct products in the ambient ball. -/
@[expose] public noncomputable section

namespace Growth.NormalMove
open BGT.Gap BGT.Walks NormalForest Subgroup Finset
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] {H : Subgroup G} {S : Finset G} {a b n w : ℕ}

theorem across (f : G ≃* G) {x : G} (hx : x ∈ avoid x) : f x ∈ avoid (f x) := by
  apply mem_centralizer_iff.mpr
  intro y hy
  have hi : (hull x).map f.toMonoidHom = hull (f x) := by
    rw [hull,map_normalClosure _ _ f.surjective,Set.image_singleton]
    rfl
  rw [← hi] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact (map_mul f z x).symm.trans
    ((congrArg f (mem_centralizer_iff.mp hx z hz)).trans (map_mul f x z))

theorem transport {X Y : Set G} (f : G ≃* G) (hf : ∀ z ∈ X, f z ∈ Y)
    {x : G} (hx : tree X n x) : tree Y n (f x) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨ha,hb⟩ := hx
    exact ⟨hf _ ha,across f hb⟩
  | succ n ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hx
    exact ⟨f u, f v, ih hu, ih hv,by simp only [commutatorElement_def,map_mul,map_inv]⟩

def act (g : G) (hg : g ∈ normalizer (H : Set G)) : MulAut H :=
  H.normalizerMonoidHom ⟨g,hg⟩

theorem app (g : G) (hg : g ∈ normalizer (H : Set G)) (x : H) :
    ((act g hg x : H) : G) = g*x.val*g⁻¹ := rfl

variable [DecidableEq G]

def ball (S : Finset G) (H : Subgroup G) (i : ℕ) : Set H := {x | x.val ∈ S^i}

theorem moved (s : Alphabet S) (norm : gen S ≤ normalizer (H : Set G))
    {x : H} (hx : tree (ball S H a) n x) {u : G} (hu : u ∈ S^w) :
    tree (ball S H (a+2*w)) n (act u (norm (word hu)) x) := by
  apply transport _ _ hx
  intro z hz
  change u * z.val * u⁻¹ ∈ S^(a+2*w)
  exact mem_power_le s.unit (mem_power hu (show z.val ∈ S^a from hz))
    (inv_power s.inv hu) (by omega)

theorem many (s : Alphabet S) {x : H} (hx : tree (ball S H a) n x) (hne : x.val ≠ 1)
    (h : 2^n*a ≤ b) : 2^(2^n) ≤ (S^b).card := by
  have one : (1:H) ∈ ball S H a := one_mem_pow s.unit
  have mul (i j) : ∀ u ∈ ball S H i, ∀ v ∈ ball S H j, u*v ∈ ball S H (i+j) := by
    intro u hu v hv
    exact mem_power (show u.val ∈ S^i from hu) (show v.val ∈ S^j from hv)
  have out : x ∉ (⊥ : Subgroup H) := fun hg => hne (congrArg Subtype.val (mem_bot.mp hg))
  obtain ⟨f,hf,_,he⟩ := branches _ _ one mul hx _ out
  let F : Fin (2^(2^n)) → ↥(S^b) := fun i =>
    ⟨(f i).val,pow_subset_pow_right s.unit h (hf i)⟩
  have hi : Function.Injective F := by
    intro i j hij
    have hh : f i = f j := Subtype.ext (congrArg (fun t : ↥(S^b) => t.val) hij)
    exact he i j (by rw [hh,inv_mul_cancel]; exact (⊥ : Subgroup H).one_mem)
  simpa using Fintype.card_le_of_injective F hi

end Growth.NormalMove
end

/- Growth project. Products of a family of short normal subgroups. -/
@[expose] public noncomputable section

namespace Growth.NormalWidth
open Subgroup Finset
variable {G : Type} [Group G]

/-- If every generator lies in a subgroup normal in the same group, and
that subgroup has short representatives, the whole product has short
representatives. No simplicity assumption is needed. -/
theorem product (T : Set G) (B : ℕ → Set G) (W : ℕ)
    (one : (1:G) ∈ B 0) (mono : ∀ i j, i ≤ j → B i ⊆ B j)
    (mul : ∀ i, ∀ a ∈ B i, ∀ b ∈ B 1, a*b ∈ B (i+1))
    (pieces : ∀ x ∈ T, ∃ N : Subgroup G, N.Normal ∧ x ∈ N ∧ (N : Set G) ⊆ B 1)
    (bound : ∀ U : Finset G, (∀ x ∈ U, x ∈ B W) → U.card < 2^W) :
    (Subgroup.closure T : Set G) ⊆ B W := by
  classical
  by_contra h
  have many (i : ℕ) (hi : i ≤ W) :
      ∃ K : Subgroup G, (K : Set G) ⊆ B i ∧ ∃ U : Finset G, U.card = 2^i ∧ ∀ x ∈ U, x ∈ K := by
    induction i with
    | zero =>
      refine ⟨⊥,?_,{1},by simp,by simp⟩
      intro x hx
      rw [mem_bot.mp hx]
      exact one
    | succ i ih =>
      obtain ⟨K,hK,U,hu,hm⟩ := ih (by omega)
      have hx : ¬ T ⊆ K := by
        intro ht
        exact h (fun _ he => mono i W (by omega) (hK ((Subgroup.closure_le K).mpr ht he)))
      obtain ⟨x,hx,hout⟩ := Set.not_subset.mp hx
      obtain ⟨N,hn,hxn,hN⟩ := pieces x hx
      let V := U.image (fun g => g*x)
      have dis : Disjoint U V := by
        apply disjoint_left.mpr
        intro y hy hv
        obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
        exact hout ((K.mul_mem_cancel_left (hm _ hg)).mp (hm _ hy))
      have eq : V.card = U.card := card_image_of_injective _
        (fun _ _ h' => mul_right_cancel h')
      refine ⟨K ⊔ N,?_,U ∪ V,?_,?_⟩
      · intro y hy
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp hy
        exact mul _ _ (hK ha) _ (hN hb)
      · rw [card_union_of_disjoint dis,eq,hu,pow_succ]
        omega
      · intro y hy
        rcases mem_union.mp hy with hy|hy
        · exact (show K ≤ K ⊔ N from le_sup_left) (hm _ hy)
        · obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
          exact mul_mem_sup (hm _ ha) hxn
  obtain ⟨K,hK,U,hU,hu⟩ := many W le_rfl
  exact (Nat.ne_of_lt (bound U (fun x hx => hK (hu x hx)))) hU

end Growth.NormalWidth
end

/- Growth project. Length allowance for lifting a normal subgroup after first exit. -/
@[expose] public section

namespace Growth.NormalLength

set_option exponentiation.threshold 25000000

def roof (a w n : ℕ) := (a+2*w)*8^n

structure Room (a w n D : ℕ) : Prop where
  high : w ≤ 2^n
  width : (2*w + roof a w n)*w + roof a w n ≤ D
  leaves : 2^n*(a+n*(2*w)) ≤ D

theorem base (n : ℕ) (hn : 100 ≤ n) : (10000*n)^4 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 100*(10000*(n+1)) ≤ 101*(10000*n) := by omega
    have q := Nat.pow_le_pow_left h 4
    rw [mul_pow, mul_pow 101] at q
    have q' := q.trans (Nat.mul_le_mul_left _ ih)
    rw [pow_succ 2 n]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 100^4 by decide)
    omega

theorem lift {w n J L k : ℕ} (hn : 100 ≤ n) (hj : J = 2^n)
    (hl : L = J^10000) (hk : k ≤ (10000*n)^3) (hw : w ≤ 10000*n*k) :
    Room (2*L^5020) w n (2*L^5021) := by
  have j : 2 ≤ J := by
    rw [hj]
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ n by omega)
  have wj : w ≤ J := by
    rw [hj]
    apply hw.trans
    exact (Nat.mul_le_mul_left _ hk).trans ((pow_succ' (10000*n) 3).symm.le.trans (base n hn))
  have nj : n ≤ J := by rw [hj]; exact (Nat.lt_two_pow_self).le
  have l : 2 ≤ L := by
    rw [hl]
    exact j.trans (Nat.le_self_pow (by decide : 10000 ≠ 0) _)
  have b : 16*J^4 ≤ L := by
    rw [hl]
    have z : 16 ≤ J^4 := (Nat.pow_le_pow_left j 4)
    exact (Nat.mul_le_mul_right _ z).trans ((pow_add J 4 4).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have jj : J ≤ J^4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
  have j2 : J^2 ≤ J^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have a : L ≤ L^5020 := Nat.le_self_pow (by decide : 5020 ≠ 0) _
  have hh : 8^n = J^3 := by rw [hj,←pow_mul,mul_comm,pow_mul]; rfl
  have w0 : w ≤ L^5020 := by omega
  have r : roof (2*L^5020) w n ≤ 4*L^5020*J^3 := by
    rw [roof,hh]
    exact Nat.mul_le_mul_right _ (by omega)
  have rj : 4*L^5020*J^3 ≤ 4*L^5020*J^4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have h0 : 4*L^5020*J^4 ≤ L^5021 := by
    rw [pow_succ L 5020,mul_comm 4, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨by omega,?_,?_⟩
  · have e : 2*w + roof (2*L^5020) w n ≤ 8*L^5020*J^3 := by
      have t : 4*L^5020 ≤ 4*L^5020*J^3 :=
        Nat.le_mul_of_pos_right _ (by positivity)
      rw [show 8*L^5020*J^3 = 2*(4*L^5020*J^3) by ring]
      omega
    have r' : roof (2*L^5020) w n ≤ L^5020*(4*J^4) := (r.trans rj).trans (by ring_nf; exact le_rfl)
    have v := Nat.mul_le_mul e wj
    rw [show 8*L^5020*J^3*J = L^5020*(8*J^4) by ring] at v
    refine (Nat.add_le_add v r').trans ?_
    rw [←mul_add,pow_succ L 5020]
    have : 8*J^4 + 4*J^4 ≤ L := by omega
    exact (Nat.mul_le_mul_left _ this).trans (by omega)
  · have q : n*(2*w) ≤ 2*J^2 := (Nat.mul_le_mul nj (Nat.mul_le_mul_left 2 wj)).trans (by ring_nf; exact le_rfl)
    rw [← hj]
    have q' : 2*L^5020 + n*(2*w) ≤ 4*L^5020 := by omega
    have j' : J ≤ J^4 := jj
    exact (Nat.mul_le_mul j' q').trans ((mul_comm _ _).le.trans (by omega))

end Growth.NormalLength
end

/- Growth project. Auxiliary proofs on short normal subgroups. -/
@[expose] public noncomputable section

namespace Growth.NormalFinite
open BGT.Gap BGT.Walks NormalOrbit NormalMove
open Finset Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    {a w D : ℕ} {H K : Subgroup G} {x : G}

theorem pieces (s : Alphabet S) (hH : gen S ≤ normalizer (H : Set G))
    (hk : K ≤ H) (hw : H ≤ normalizer (K : Set G)) (hm : x ∈ K)
    (cover : ∀ t ∈ K, t ∈ S^a) (y : H) (hy : y.val ∈ spin S {x} w) :
    ∃ N : Subgroup H, N.Normal ∧ y ∈ N ∧ (N : Set H) ⊆ ball S H (2*w+a) := by
  obtain ⟨u,hu,z,hz,he⟩ := mem_spin.mp hy
  have eq : z = x := mem_singleton.mp hz
  subst z
  let f := act u (hH (word hu))
  have hn : (K.subgroupOf H).Normal := (normal_subgroupOf_iff_le_normalizer hk).mpr hw
  refine ⟨(K.subgroupOf H).map f.toMonoidHom, hn.map _ f.surjective,
    ⟨⟨x,hk hm⟩,hm,Subtype.ext he⟩,?_⟩
  rintro t ⟨v,hv,rfl⟩
  exact mem_power_le s.unit (mem_power hu (cover v.val hv)) (inv_power s.inv hu) (by omega)

theorem lift (s : Alphabet S) (hH : gen S ≤ normalizer (H : Set G))
    (wD : (2*w+a)*w+a ≤ D) (h : (S^D).card < 2^w)
    (hk : K ≤ H) (hw : H ≤ normalizer (K : Set G))
    (hm : x ∈ K) (hne : x ≠ 1) (cover : ∀ t ∈ K, t ∈ S^a) :
    witness (S^D) (gen S) := by
  let T := spin S {x} w
  let X : Set H := {y | y.val ∈ T}
  let B (i : ℕ) := ball S H (i*(2*w+a))
  have le : w*(2*w+a) ≤ D := by rw [mul_comm]; omega
  have bound (U : Finset H) (hU : ∀ y ∈ U, y ∈ B w) : U.card < 2^w := by
    have sub : U.image H.subtype ⊆ S^D := by
      intro t ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      exact pow_subset_pow_right s.unit le (hU v hv)
    rw [← card_image_of_injective U H.subtype_injective]
    exact (card_le_card sub).trans_lt h
  have all : (Subgroup.closure X : Set H) ⊆ B w := by
    refine NormalWidth.product X B w (one_mem_pow s.unit) ?_ ?_ ?_ bound
    · intro i j hij y hy
      exact pow_subset_pow_right s.unit (Nat.mul_le_mul_right _ hij) hy
    · intro i y hy z hz
      change y.val*z.val ∈ S^((i+1)*(2*w+a))
      rw [add_mul]
      exact mem_power (show y.val ∈ S^(i*(2*w+a)) from hy)
        (show z.val ∈ S^(1*(2*w+a)) from hz)
    · intro y hy
      unfold B
      rw [one_mul]
      exact pieces s hH hk hw hm cover y hy
  have incl : gen T ≤ (Subgroup.closure X).map H.subtype := by
    refine gen_le.mpr ?_
    intro y hy
    have hy' : y ∈ H := by
      obtain ⟨u,hu,z,hz,rfl⟩ := mem_spin.mp hy
      have eq : z = x := mem_singleton.mp hz
      subst z
      exact (act u (hH (word hu)) ⟨x,hk hm⟩).property
    exact ⟨⟨y,hy'⟩,Subgroup.subset_closure (show (⟨y,hy'⟩:H) ∈ X from hy),rfl⟩
  have hx := cover x hm
  refine Or.inr ⟨gen T,gen_power (spin_sub s (singleton_subset_iff.mpr hx) w),
    orbit s hx ((card_le_card (pow_subset_pow_right s.unit wD)).trans_lt h),
    ⟨x,pow_subset_pow_right s.unit (by omega) hx,letter (spin_base s (mem_singleton_self x)),hne⟩,
    Or.inr ?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := incl hy
  exact pow_subset_pow_right s.unit le (all hz)

end Growth.NormalFinite

namespace Growth.NormalAbel
open BGT.Gap BGT.Walks NormalOrbit NormalMove NormalForest NormalLength
open Finset Subgroup
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    {a w n D : ℕ} {H K : Subgroup G}

theorem room (s : Alphabet S) (p : Room a w n D) (h : (S^D).card < 2^w) :
    (S^((2*w+roof a w n)*w+roof a w n)).card < 2^w :=
  (card_le_card (pow_subset_pow_right s.unit p.width)).trans_lt h

theorem steps (s : Alphabet S) (hH : gen S ≤ normalizer (H : Set G))
    (p : Room a w n D) (h : (S^D).card < 2^w) (bad : ¬ witness (S^D) (gen S))
    (x : H) (hx : x.val ∈ S^a) (hne : x.val ≠ 1) (hab : x ∈ avoid x)
    (i : ℕ) (hi : i ≤ n) :
    ∃ y : H, y.val ≠ 1 ∧ y.val ∈ S^(roof a w i) ∧ tree (ball S H (a+i*(2*w))) i y := by
  induction i with
  | zero =>
    have le : a ≤ roof a w 0 := by simp [roof]
    refine ⟨x,hne,pow_subset_pow_right s.unit le hx,?_⟩
    rw [Nat.zero_mul,add_zero]
    exact ⟨hx,hab⟩
  | succ i ih =>
    obtain ⟨y,hy,hy',hy''⟩ := ih (by omega)
    have rr : roof a w i ≤ roof a w n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 8) (by omega))
    have pp := p.width
    have hy0 : y.val ∈ S^(roof a w n) := pow_subset_pow_right s.unit rr hy'
    have hy1 : y.val ∈ S^D := pow_subset_pow_right s.unit (by omega) hy0
    obtain ⟨u,hu,v,hv,hne'⟩ := pair s hy0 hy1 hy (room s p h) bad
    let f := act u (hH (word hu))
    let g := act v (hH (word hv))
    refine ⟨⁅f y,g y⁆,hne',?_,?_⟩
    · have h0 : 2*w ≤ roof a w i :=
        (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 8^i))
      have f1 : (f y).val ∈ S^(2*w+roof a w i) :=
        mem_power_le s.unit (mem_power hu hy') (inv_power s.inv hu) (by omega)
      have g1 : (g y).val ∈ S^(2*w+roof a w i) :=
        mem_power_le s.unit (mem_power hv hy') (inv_power s.inv hv) (by omega)
      have r : roof a w (i+1) = roof a w i*8 := by rw [roof,roof,pow_succ,← mul_assoc]
      exact mem_power_le s.unit (mem_power (mem_power f1 g1) (inv_power s.inv f1))
        (inv_power s.inv g1) (by omega)
    · rw [show a+(i+1)*(2*w)=a+i*(2*w)+2*w by rw [Nat.succ_mul,←add_assoc]]
      exact ⟨f y,g y,moved s hH hy'' hu,moved s hH hy'' hv,rfl⟩

theorem lift (s : Alphabet S) (hH : gen S ≤ normalizer (H : Set G))
    (p : Room a w n D) (h : (S^D).card < 2^w)
    (hk : K ≤ H) (hw : H ≤ normalizer (K : Set G))
    (x : G) (hx : x ∈ S^a) (hm : x ∈ K) (hne : x ≠ 1)
    (hab : K ≤ centralizer (K : Set G)) : witness (S^D) (gen S) := by
  by_contra bad
  let z : H := ⟨x,hk hm⟩
  have : (K.subgroupOf H).Normal := (normal_subgroupOf_iff_le_normalizer hk).mpr hw
  have hz : z ∈ avoid z := by
    apply mem_centralizer_iff.mpr
    intro y hy
    have hky : y ∈ K.subgroupOf H := small (K:=K.subgroupOf H) (x:=z) hm hy
    exact Subtype.ext (mem_centralizer_iff.mp (hab hm) y.val hky)
  obtain ⟨y,hy,_,hy'⟩ := steps s hH p h bad z hx hne hz n le_rfl
  exact (Nat.not_lt_of_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) p.high).trans (many s hy' hy p.leaves))) h

end Growth.NormalAbel

namespace Growth.NormalLift
open BGT.Gap BGT.Walks NormalOrbit NormalLength Finset Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    {a w n D : ℕ} {H : Subgroup G}

theorem narrow (s : Alphabet S) (hH : gen S ≤ normalizer (H : Set G))
    (p : Room a w n D) (h : (S^D).card < 2^w) (ne : H ≠ ⊥)
    (u : witness (S^a) H) : witness (S^D) (gen S) := by
  rcases u with he|⟨K,hk,hw,⟨x,hx,hm,hne⟩,hab|fin⟩
  · exact (ne he).elim
  · exact NormalAbel.lift s hH p h hk hw x hx hm hne hab
  · have ar : a ≤ roof a w n :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 8^n))
    have v : (2*w+a)*w+a ≤ D :=
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl ar)) ar).trans p.width
    exact NormalFinite.lift s hH v h hk hw hm hne fin

end Growth.NormalLift
end

/- Growth project. A normal subgroup alternative at polynomial word length
from a short subnormal series. -/
@[expose] public noncomputable section

namespace Growth.NormalResult
open BGT.Gap BGT.Gap.Power BGT.Walks
open NormalOrbit NormalAscent NormalShort NormalPush NormalSimple
open Subgroup Finset
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    {w D n a : ℕ}

/-- The input series only needs subnormality. The two possible witnesses
are both normal in the whole group. -/
theorem extract (s : Alphabet S) (top : gen S = ⊤)
    (p : Budget w n D) (h : (S^D).card < 2^w) (chain : SeriesAt S ⊤) :
    witness (S^D) (⊤ : Subgroup G) := by
  by_cases e : (⊤ : Subgroup G) = ⊥
  · exact Or.inl e
  have bd := seed s p h
  rw [← top] at e ⊢
  have z := chain
  rw [← top] at z
  rcases NormalAscent.start s bd z e with ⟨x,hx,ne,N,_,nrm,hn,xn⟩|⟨A,ne,small,sm,pf,path⟩
  · have l : x ∈ S^1 := by rwa [pow_one]
    have m := orbit s l bd
    rw [top] at m
    have nr : (gen (spin S {x} w)).Normal := normalizer_eq_top_iff.mp (top_unique m)
    have i : gen (spin S {x} w) ≤ N :=
      spin_le_of_norm nrm (gen_le.mpr fun y hy => (mem_singleton.mp hy).symm ▸ xn) _
    have live : gen (spin S {x} w) ≠ ⊥ := by
      intro dead
      have a : x ∈ gen (spin S {x} w) := letter (spin_base s (mem_singleton_self x))
      rw [dead] at a
      exact ne (mem_bot.mp a)
    exact NormalDepth.extract s top p h (nil_sub hn i) (early s hx) live
  · rw [top] at path
    obtain ⟨x,hx,nx⟩ := point ne
    have a : A ≤ normalClosure (A : Set G) := fun _ hu => subset_normalClosure hu
    apply NormalFinite.lift s le_normalizer_of_normal (base_fit p) h a
      (normalizes sm pf path) hx nx
    rwa [pow_one]

theorem dyadic (wp : 0 < w) : ∃ n : ℕ, w ≤ 2^n ∧ 2^n ≤ 2*w := by
  induction w,wp using Nat.le_induction with
  | base => exact ⟨0,by decide,by decide⟩
  | succ w _ ih =>
    obtain ⟨n,h,k⟩ := ih
    rcases eq_or_lt_of_le h with e|l
    · exact ⟨n+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩
    · exact ⟨n,l,by omega⟩

theorem budget (wp : 0 < w) : ∃ n : ℕ, Budget w n (1600*w^8) := by
  obtain ⟨n,b,c⟩ := dyadic wp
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
  exact ⟨n,b,by omega,by omega⟩

theorem polynomial (s : Alphabet S) (top : gen S = ⊤)
    (wp : 0 < w) (d : 1600*w^8 ≤ D)
    (h : (S^D).card < 2^w) (chain : SeriesAt S ⊤) :
    witness (S^(1600*w^8)) (⊤ : Subgroup G) := by
  obtain ⟨_,p⟩ := budget wp
  exact extract s top p ((card_le_card (pow_subset_pow_right s.unit d)).trans_lt h) chain

theorem series (s : Alphabet S) (top : gen S = ⊤) (ap : 1 ≤ a)
    (wp : 0 < w) (d : a*(1600*w^8) ≤ D)
    (h : (S^D).card < 2^w) (chain : SeriesAt (S^a) ⊤) :
    witness (S^(a*(1600*w^8))) (⊤ : Subgroup G) := by
  have sub : S ⊆ S^a := by simpa using pow_subset_pow_right s.unit ap
  have eq : gen (S^a) = ⊤ := top_unique (top.ge.trans (gen_mono sub))
  have b := (card_le_card (pow_subset_pow_right s.unit d)).trans_lt h
  rw [pow_mul] at b ⊢
  exact polynomial (s.power a) eq wp le_rfl b chain


/-- A short set generating a nontrivial normal nilpotent subgroup produces
a normal abelian subgroup with a whole set of short generators. -/
theorem nilpotent (s : Alphabet S) (wp : 0 < w) (h : (S^(1600*w^8)).card < 2^w)
    [nrm : (gen S).Normal] (hn : NormalSum.Nil (gen S)) (ne : gen S ≠ ⊥) :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ⁅A,A⁆ = ⊥ ∧
      ∃ X : Finset G, X ⊆ S^(1600*w^8) ∧ gen X = A := by
  obtain ⟨n,p⟩ := budget wp
  have i : Brief S w 0 (gen S) := by
    have r : 1 ≤ NormalShort.radius w 0 := (Nat.le_add_left _ _).trans (low _ _)
    exact ⟨S,s,by simpa using pow_subset_pow_right s.unit r,rfl⟩
  obtain ⟨A,nA,neA,ab,X,_,hx,eq⟩ := NormalDepth.terminal s p h hn i ne
  exact ⟨A,nA,neA,ab,X,hx.trans (pow_subset_pow_right s.unit (fits p (by omega : n ≤ 2*n))),eq⟩

end Growth.NormalResult
end
