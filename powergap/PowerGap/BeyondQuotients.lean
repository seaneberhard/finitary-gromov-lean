/- Growth project. Transporting an obstruction and splitting the relative cost.
   Apache-2.0. -/
module
public import GrowthGap.RelativeNormal
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Finset.Preimage
public import PowerGap.Sections
public import PowerGap.BeyondTransfer
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import PowerGap.Witness

@[expose] public noncomputable section
namespace Growth.SeriesProduct
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
theorem split (n : K ≤ normalizer H) {z : J} (e : z ∈ K ⊔ H) :
    ∃ k ∈ K, ∃ h ∈ H, k*h = z := by
  change z ∈ (↑(K ⊔ H) : Set J) at e
  rw [coe_mul_of_left_le_normalizer_right K H n] at e
  exact e

theorem enlarge (n : K ≤ normalizer H) (p : StepAt B D K) :
    StepAt B (D ⊔ H) (K ⊔ H) := by
  rcases p with a | ⟨g,hg,gk,h⟩
  · left
    intro z hz
    obtain ⟨k,hk,y,hy,rfl⟩ := split n hz
    obtain ⟨v,b,c,d⟩ := a k hk
    refine ⟨v,b,(show K ≤ K ⊔ H from le_sup_left) c,?_⟩
    rw [← mul_assoc]
    exact (D ⊔ H).mul_mem ((show D ≤ D ⊔ H from le_sup_left) d) ((show H ≤ D ⊔ H from le_sup_right) hy)
  refine .inr ⟨g,hg,(show K ≤ K ⊔ H from le_sup_left) gk,?_⟩
  intro z hz
  obtain ⟨k,hk,y,hy,rfl⟩ := split n hz
  obtain ⟨j,e⟩ := h k hk
  refine ⟨j,?_⟩
  rw [← mul_assoc]
  exact (D ⊔ H).mul_mem ((show D ≤ D ⊔ H from le_sup_left) e) ((show H ≤ D ⊔ H from le_sup_right) hy)

theorem product (a : SeriesAt B H) (b : SeriesAt B K) (n : K ≤ normalizer H) :
    SeriesAt B (K ⊔ H) := by
  induction b with
  | start => rwa [bot_sup_eq]
  | @step D K _ sub norm h ih =>
    apply (ih (sub.trans n)).step (sup_le_sup_right sub H) _ (enlarge n h)
    exact sup_le ((le_inf norm n).trans (inf_normalizer_le_normalizer_sup D H))
      ((show H ≤ D ⊔ H from le_sup_right).trans le_normalizer)
end Growth.SeriesProduct
end
@[expose] public noncomputable section
namespace Growth.SeriesProduct
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
def conjugate (g : J) (H : Subgroup J) := H.map (MulAut.conj g).toMonoidHom

theorem conjugate_sub (d : D.Normal) (sub : H ≤ D) (g : J) :
    conjugate g H ≤ D := by
  rintro _ ⟨y,e,rfl⟩
  exact d.conj_mem y (sub e) g

theorem conjugate_norm (d : D.Normal) (n : D ≤ normalizer H) (g : J) :
    D ≤ normalizer (conjugate g H) := by
  have aux (x : J) (hx : x ∈ D) (z : J) (hz : z ∈ conjugate g H) :
      x*z*x⁻¹ ∈ conjugate g H := by
    obtain ⟨y,e,rfl⟩ := hz
    have a := conjugate_mem (n (d.conj_mem x hx g⁻¹)) e
    refine ⟨_,a,?_⟩
    change g*(g⁻¹*x*(g⁻¹)⁻¹*y*(g⁻¹*x*(g⁻¹)⁻¹)⁻¹)*g⁻¹ = x*(g*y*g⁻¹)*x⁻¹
    group
  intro x hx
  exact mem_normalizer_iff.mpr fun y =>
    ⟨aux x hx y,fun e => by simpa [mul_assoc] using aux _ (D.inv_mem hx) _ e⟩

def family (Y C : Finset J) : Finset J :=
  C.biUnion (fun g => Y.image (fun y => g*y*g⁻¹))

theorem empty (Y : Finset J) :
    gen (family Y ∅) = ⊥ := by simp [family,gen]

theorem insert_eq (Y C : Finset J) (g : J) :
    gen (family Y (insert g C)) = conjugate g (gen Y) ⊔ gen (family Y C) := by
  unfold family
  rw [biUnion_insert]
  have sup (X Z : Finset J) : gen (X ∪ Z) = gen X ⊔ gen Z := by
    exact le_antisymm (gen_le.mpr (fun _ hx => (mem_union.mp hx).elim
      (fun h => (show gen X ≤ gen X ⊔ gen Z from le_sup_left) (BGT.Gap.letter h)) (fun h => (show gen Z ≤ gen X ⊔ gen Z from le_sup_right) (BGT.Gap.letter h))))
      (sup_le (gen_mono subset_union_left) (gen_mono subset_union_right))
  rw [sup]
  congr 1
  change gen (Y.image (⇑(MulAut.conj g).toMonoidHom)) = _
  simp only [gen,conjugate,coe_image,MonoidHom.map_closure]
end Growth.SeriesProduct
end
@[expose] public noncomputable section
namespace Growth.SeriesProduct
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
theorem join {T : Finset J} (d : D.Normal) (sub : H ≤ D) (n : D ≤ normalizer H)
    (s : SeriesAt Y H) (eqn : gen T = H) (C : Finset J)
    (cover : ∀ g ∈ C, ∀ y ∈ Y, g*y*g⁻¹ ∈ B) :
    SeriesAt B (gen (family T C)) ∧ D ≤ normalizer (gen (family T C)) := by
  induction C using Finset.induction_on with
  | empty =>
    rw [empty]
    exact ⟨.start,le_normalizer_of_normal⟩
  | @insert g C _ ih =>
    obtain ⟨u,v⟩ := ih (fun x hx => cover _ (mem_insert_of_mem hx))
    have e : SeriesAt B (conjugate g H) := by
      apply (s.map (MulAut.conj g).toMonoidHom).mono
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact cover _ (mem_insert_self _ _) y hy
    rw [insert_eq,eqn]
    exact ⟨product u e ((conjugate_sub d sub g).trans v),
      (le_inf (conjugate_norm d n g) v).trans (inf_normalizer_le_normalizer_sup ..)⟩
end Growth.SeriesProduct
end
@[expose] public noncomputable section
namespace Growth.SeriesTransfer
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
open SeriesProduct
def Short (L : J → ℕ) (r : ℕ) (S : Finset J) : Prop := ∀ x ∈ S, L x ≤ r

def Obstruction (L : J → ℕ) (r : ℕ) : Prop :=
  ∀ D : Subgroup J, D.Normal → ∀ Y : Finset J, Short L r Y → SeriesAt Y D → D = ⊥

theorem powers (d : KernelCover.Metric L) (h : Short L R S) (i : ℕ) :
    Short L (R*i) (S^i) := by
  induction i with
  | zero =>
    intro x hx
    rw [pow_zero,mem_one] at hx
    simp [hx,d.one]
  | succ i ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
    rw [Nat.mul_succ]
    exact (d.mul y z).trans (Nat.add_le_add (ih y hy) (h z hz))

theorem spin_bound (d : KernelCover.Metric L) (h : Short L R S)
    (v : Short L r Y) (hi : i ≤ t) :
    ∀ g ∈ S^i, ∀ y ∈ Y, L (g*y*g⁻¹) ≤ r+2*(R*t) := by
  intro g hg y hy
  linarith only [d.mul (g*y) g⁻¹,d.mul g y,d.inv g,v _ hy,
    (powers d h i g hg).trans (Nat.mul_le_mul_left R hi)]

theorem normal_stage (room : Room L B w t)
    (a : Alphabet S) (b : gen S = ⊤) (h : Short L R S)
    (v : Short L r Y) (bound : r+2*(R*t) ≤ w) :
    ∃ i < t, (gen (spin S Y i)).Normal := by
  have m (i : ℕ) (hi : i ≤ t) (x : J) (hx : x ∈ spin S Y i) : L x ≤ w := by
    obtain ⟨g,hg,y,hy,rfl⟩ := mem_spin.mp hx
    exact (spin_bound room.metric h v hi g hg y hy).trans bound
  obtain ⟨i,p,q⟩ := stabilizes room (spin S Y) (fun i _ => spin_mono a (Nat.le_succ i)) m
  exact ⟨i,p,spin_normal a b q⟩
end Growth.SeriesTransfer
end
@[expose] public noncomputable section
namespace Growth.SeriesTransfer
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
open SeriesProduct
theorem roll (room : Room L B w t)
    (a : Alphabet S) (b : gen S = ⊤) (h : Short L R S)
    (d : D.Normal) (sub : H ≤ D) (n : D ≤ normalizer H)
    (ob : Obstruction L u)
    (s : SeriesAt Y H) (v : Short L r Y)
    (bound : r+2*(R*t) ≤ u) (cap : u ≤ w) : H = ⊥ := by
  obtain ⟨T,le,e⟩ := s.inside
  change gen T = H at e
  obtain ⟨i,p,q⟩ := normal_stage room a b h
    (show Short L r T from fun x hx => v _ (le hx)) (bound.trans cap)
  let C := B.filter (fun x => L x ≤ u)
  have cover (g : J) (hg : g ∈ S^i) (y : J) (hy : y ∈ Y) : g*y*g⁻¹ ∈ C := by
    have z := (spin_bound room.metric h v p.le _ hg _ hy).trans bound
    exact mem_filter.mpr ⟨room.short (z.trans cap),z⟩
  have z : SeriesAt C (gen (spin S T i)) := (SeriesProduct.join d sub n s e _ cover).1
  have u₁ := ob _ q C (fun _ hx => (mem_filter.mp hx).2) z
  apply bot_unique
  rw [← e,← u₁]
  exact gen_mono (spin_base a)
end Growth.SeriesTransfer
end
@[expose] public noncomputable section
namespace Growth.SeriesTransfer
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
open SeriesProduct
theorem descend (room : Room L B w t)
    (a : Alphabet S) (b : gen S = ⊤) (h : Short L R S)
    (d : D.Normal) (ob : Obstruction L u)
    (bound : r+2*(R*t) ≤ u) (cap : u ≤ w) :
    Obstruction (fun x : D => L x.val) r := by
  intro H n Y v s
  have norm : D ≤ normalizer (H.map D.subtype) := by
    let := n
    exact (show D ≤ (normalizer H).map D.subtype by
      rw [normalizer_eq_top,← MonoidHom.range_eq_map,D.range_subtype]).trans
      (H.le_normalizer_map D.subtype)
  have sub : H.map D.subtype ≤ D := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have small : Short L r (Y.image D.subtype) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact v y hy
  have p := roll room a b h d sub norm ob (s.map D.subtype) small bound cap
  apply bot_unique
  intro x hx
  exact mem_bot.mpr (Subtype.ext (mem_bot.mp (p ▸
    (show D.subtype x ∈ H.map D.subtype from mem_map_of_mem _ hx))))
end Growth.SeriesTransfer
end
@[expose] public noncomputable section
namespace Growth.ThinNormal
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
open SeriesTransfer CentralMovement ActionRange
variable {G : Type} [Group G] {U X : Finset J}
  {τ : G →* MulAut J} {K₀ : Subgroup G} {A : ℕ}
theorem center_clear (ob : Obstruction L r) : Clear L ⊤ r := by
  intro z _ l h
  have c : zpowers z ≤ center J :=
    zpowers_le.mpr (mem_center_iff.mpr (fun g => (h _ (mem_top g)).symm))
  have n : (zpowers z).Normal := by
    constructor
    intro x hx y
    rw [mem_center_iff.mp (c hx) y,mul_inv_cancel_right]
    exact hx
  have u : SeriesAt {z} (zpowers z) := by
    apply SeriesAt.start.step bot_le (by rw [normalizer_eq_top];exact le_top)
    refine .inr ⟨z,mem_singleton_self _,mem_zpowers _,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hx
    exact ⟨i,by simp⟩
  have e := ob _ n _ (fun x hx => (mem_singleton.mp hx).symm ▸ l) u
  have m := mem_zpowers z
  rwa [e,mem_bot] at m

theorem clear_sub (ob : Obstruction (fun x : H => L x.val) r) : Clear L H r := by
  intro z hz p c
  have e : (⟨z,hz⟩ : H) = 1 :=
    center_clear ob _ (mem_top _) p (fun y _ => Subtype.ext (c _ y.property))
  exact congrArg Subtype.val e

theorem ball (room : Room L B w t) {R : ℕ} (le : R ≤ w) : Room L B R t :=
  ⟨room.metric,room.steps,
    fun _ hx => room.ball _ (hx.trans (Nat.mul_le_mul_right _ le)),room.count⟩
end Growth.ThinNormal
end
@[expose] public noncomputable section
namespace Growth.ThinNormal
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
open SeriesTransfer CentralMovement ActionRange
variable {G : Type} [Group G] {U X : Finset J}
  {τ : G →* MulAut J} {K₀ : Subgroup G} {A : ℕ}
theorem inside (room : Room L B w t) (D : Subgroup J) :
    ∃ C, Room (fun x : D => L x.val) C w t := by
  let C := B.preimage D.subtype (fun _ _ _ _ e => Subtype.ext e)
  have a : C.card ≤ B.card := card_le_card_of_injOn D.subtype
    (fun _ hx => mem_preimage.mp hx) (fun _ _ _ _ e => Subtype.ext e)
  exact ⟨C,⟨room.metric.one,fun x y => room.metric.mul x.val y.val,
    fun x => room.metric.inv x.val⟩,room.steps,fun _ hx =>
    mem_preimage.mpr (room.ball _ hx),a.trans_lt room.count⟩

theorem alphabet (room : Room L B w t) (p : R ≤ w) (v : Short L R X)
    (e : gen X = ⊤) : ∃ S : Finset J, Alphabet S ∧ gen S = ⊤ ∧ Short L R S := by
  let S := B.filter (fun x => L x ≤ R)
  have inc (x : J) (l : L x ≤ R) : x ∈ S := mem_filter.mpr ⟨room.short (l.trans p),l⟩
  have h : X ⊆ S := fun x hx => inc _ (v _ hx)
  refine ⟨S,⟨inc 1 (by rw [room.metric.one];omega),?_⟩,
    top_unique (e ▸ gen_mono h),fun _ hx => (mem_filter.mp hx).2⟩
  intro x hx
  exact inc _ (by rw [room.metric.inv];exact (mem_filter.mp hx).2)
end Growth.ThinNormal
end
@[expose] public noncomputable section
namespace Growth.ThinNormal
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
open SeriesTransfer CentralMovement ActionRange
variable {G : Type} [Group G] {U X : Finset J}
  {τ : G →* MulAut J} {K₀ : Subgroup G} {A : ℕ}
theorem next (room : Room L B w t) (p : R ≤ w) (b : Base L τ X R)
    (a : ActionRange.Section L τ K₀ R A t U)
    (ob : Obstruction L u) (bound : r+2*(R*t) ≤ u) (cap : u ≤ w) :
    Obstruction (fun x : gen U => L x.val) r := by
  obtain ⟨S,d,e,v⟩ := alphabet room p b.short b.gens
  exact SeriesTransfer.descend room d e v (a.stab.normal b.full) ob bound cap

theorem not_abelian [K₀.Normal] (room : Room L B w t)
    (b : Base L τ X R) (a : ActionRange.Section L τ K₀ R A t U)
    (ob : Obstruction L u) (bound : r+2*(R*t) ≤ u) (cap : u ≤ w)
    (short : 2*maxLength R A t+2*A ≤ r)
    {g : G} (hg : g ∈ K₀) (n : τ g ≠ 1) (h : Move L τ A g)
    (c : ∀ x ∈ K₀, ∀ y ∈ K₀, Commute x y) : False := by
  have le : R ≤ w := by unfold maxLength at short;omega
  have q := next room le b a ob bound cap
  have p : Obstruction L r := by
    intro D d Y y
    exact ob _ d _ (fun x hx => (y x hx).trans (by omega))
  exact CentralMovement.not_abelian b a hg n h c (center_clear p) (clear_sub q) short
end Growth.ThinNormal
end
@[expose] public noncomputable section
namespace Growth.FiniteExclusion
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
open SeriesTransfer CentralMovement ActionRange InnerAction FiniteInner Real
variable {G : Type} [Group G] {X : Finset J} {T : Finset G}
  {τ : G →* MulAut J} {A : ℕ}
theorem length (n t : ℕ) (pos : 0 < n) (a : n ≤ 2^t) :
    16*(t:ℝ)*log (2*(n:ℝ)) ≤ ((16*t*(t+1) : ℕ) : ℝ) := by
  have h : (n:ℝ) ≤ 2^t := by exact_mod_cast a
  have v := log_le_log (show (0:ℝ) < 2*n by positivity)
    (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num))
  rw [← pow_succ',log_pow] at v
  have z := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  push_cast at v ⊢
  exact mul_le_mul_of_nonneg_left (v.trans (by nlinarith [(show (0:ℝ) ≤ t by positivity)]))
    (by positivity)

def cost (R A t : ℕ) := 3*((16*t*(t+1)+1)*(R+2*A))

theorem exclude [Nontrivial J] (room : Room L B w t)
    (ob : Obstruction L u) (hi : cost R A t ≤ u) (cap : u ≤ w)
    (a : Mark L X R A)
    {F : Type} [Group F] [Fintype F] {q : J →* F}
    (onto : Function.Surjective q) (cen : q.ker ≤ center J)
    (small : Nat.card F ≤ 2^t) : False := by
  let Y := B.filter (fun z => L z ≤ u)
  have m : Fintype.card F ≤ 2^t := by rwa [Nat.card_eq_fintype_card] at small
  have s : SeriesAt Y (⊤ : Subgroup J) :=
    FiniteInner.series a onto cen small (length _ _ Fintype.card_pos m)
      (fun z p => mem_filter.mpr ⟨room.short (p.trans (hi.trans cap)),p.trans hi⟩)
  exact top_ne_bot (ob ⊤ inferInstance Y (fun z hz => (mem_filter.mp hz).2) s)
end Growth.FiniteExclusion
end
@[expose] public noncomputable section
namespace Growth.FiniteExclusion
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
open SeriesTransfer CentralMovement ActionRange InnerAction FiniteInner Real
variable {G : Type} [Group G] {X : Finset J} {T : Finset G}
  {τ : G →* MulAut J} {A : ℕ}
theorem central : (MulAut.conj : J →* MulAut J).rangeRestrict.ker ≤ center J := by
  rw [MonoidHom.ker_rangeRestrict]
  intro x hx
  change MulAut.conj x = 1 at hx
  apply mem_center_iff.mpr
  intro y
  have h := DFunLike.congr_fun hx y
  rw [MulAut.conj_apply,MulAut.one_apply] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

theorem finite (f : Full τ) (all : ∀ g, g ∈ T) :
    Finite (MulAut.conj : J →* MulAut J).range ∧
      Nat.card (MulAut.conj : J →* MulAut J).range ≤ T.card := by
  let F := (MulAut.conj : J →* MulAut J).range
  have sub (z : F) : z.val ∈ T.image τ := by
    obtain ⟨x,e⟩ := z.property
    obtain ⟨g,h⟩ := f x
    exact mem_image.mpr ⟨g,all g,h.trans e⟩
  let v : F → (T.image τ) := fun z => ⟨z.val,sub z⟩
  have inj : Function.Injective v := fun _ _ e => Subtype.ext (congrArg (fun z : (T.image τ) => z.val) e)
  let := Fintype.ofInjective v inj
  have a := Fintype.card_le_of_injective v inj
  rw [Fintype.card_coe] at a
  exact ⟨inferInstance,by rw [Nat.card_eq_fintype_card];exact a.trans card_image_le⟩
end Growth.FiniteExclusion
end
@[expose] public noncomputable section
namespace Growth.FiniteExclusion
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 780000
open KernelCover LengthSections
variable {J : Type} [Group J] {H K D : Subgroup J}
  {B C S Y : Finset J} {L : J → ℕ} {R r u w t i : ℕ}
open SeriesTransfer CentralMovement ActionRange InnerAction FiniteInner Real
variable {G : Type} [Group G] {X : Finset J} {T : Finset G}
  {τ : G →* MulAut J} {A : ℕ}
theorem misses [Nontrivial J] (room : Room L B w t)
    (ob : Obstruction L u) (hi : cost R A t ≤ u) (cap : u ≤ w)
    (b : Base L τ X R) (size : T.card < 2^t) (mov : ∀ g ∈ T, Move L τ A g) :
    ∃ g, g ∉ T := by
  by_contra! all
  obtain ⟨fin,v⟩ := finite b.full all
  let := Fintype.ofFinite (MulAut.conj : J →* MulAut J).range
  have m : Mark L X R A := by
    refine ⟨b.metric,b.gens,b.short,?_⟩
    intro z y
    obtain ⟨g,e⟩ := b.full z
    have h := mov g (all g) y
    rw [e,MulAut.conj_apply] at h
    exact h
  exact exclude room ob hi cap m (MulAut.conj : J →* MulAut J).rangeRestrict_surjective
    central (v.trans size.le)
end Growth.FiniteExclusion
end
@[expose] public noncomputable section
namespace Growth.TwoImages
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 760000
variable {G J F E : Type} [Group G] [Group J] [DecidableEq J] [Group F] [Group E]
  {S : Finset G} {H : Subgroup G} {X Y : Finset J} {u w n b D : ℕ}
def fibre (X : Finset J) (q : J →* F) := sectionBall X q.ker 2

theorem count (a : Alphabet X) (q : J →* F) :
    X.card ≤ (X.image q).card * (fibre X q).card := by
  have pick (z : ↥(X.image q)) : ∃ x ∈ X, q x = z.val := mem_image.mp z.property
  choose c hc e using pick
  let v : X → (X.image q) := fun x => ⟨q x.val,mem_image_of_mem _ x.property⟩
  have d (x : ↥X) : (c (v x))⁻¹*x.val ∈ fibre X q := by
    apply section_spec.mpr
    constructor
    · rw [sq]
      exact mul_mem_mul (a.inv _ (hc _)) x.property
    change q ((c (v x))⁻¹*x.val) = 1
    rw [map_mul,map_inv,e]
    exact inv_mul_cancel _
  let f : X → ↥(X.image q) × ↥(fibre X q) :=
    fun x => (v x,⟨_,d x⟩)
  have h : Function.Injective f := by
    intro x y h
    have a₁ : v x = v y := congrArg Prod.fst h
    have b₁ : (c (v x))⁻¹*x.val = (c (v y))⁻¹*y.val := congrArg (fun z => z.2.val) h
    rw [a₁] at b₁
    exact Subtype.ext (mul_left_cancel b₁)
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective _ h
end Growth.TwoImages
end
@[expose] public noncomputable section
namespace Growth.TwoImages
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 760000
variable {G J F E : Type} [Group G] [Group J] [DecidableEq J] [Group F] [Group E]
  {S : Finset G} {H : Subgroup G} {X Y : Finset J} {u w n b D : ℕ}
theorem inside (X : Finset J) (q : J →* F) : fibre X q ⊆ X^2 :=
  fun _ hx => (section_spec.mp hx).1

theorem small (X : Finset J) (q : J →* F) : gen (fibre X q) ≤ q.ker :=
  gen_le.mpr fun _ hx => (section_spec.mp hx).2

theorem products (X : Finset J) (q : J →* F) (b : ℕ) :
    ((X.image q)^b).card * ((fibre X q)^b).card ≤ (X^(3*b)).card := by
  have p := image_kernel (S := X^b) (T := (fibre X q)^b) q
    (gen_le.mpr fun _ hx => small X q (word hx))
  rw [image_pow] at p
  apply p.trans
  apply card_le_card
  rw [show 3*b = b+2*b by omega,pow_add,pow_mul]
  exact mul_subset_mul (Subset.refl _) (pow_subset_pow_left (inside X q))

theorem mass_product (a : Alphabet X) (q : J →* F) (b : ℕ) :
    mass (X.image q) b + mass (fibre X q) b ≤ mass X (3*b)+100 := by
  have y : Alphabet (fibre X q) := section_alpha a _ _
  have z := alpha_image q a
  have low := log_le_log (pos_size a) (show (X.card:ℝ) ≤
    ((X.image q).card:ℝ)*(fibre X q).card by exact_mod_cast count a q)
  have hi := log_le_log (mul_pos (pos_ball z b) (pos_ball y b))
    (show (((X.image q)^b).card:ℝ)*((fibre X q)^b).card ≤ ((X^(3*b)).card:ℝ) by
      exact_mod_cast products X q b)
  rw [log_mul (pos_size z).ne' (pos_size y).ne'] at low
  rw [log_mul (pos_ball z b).ne' (pos_ball y b).ne'] at hi
  unfold mass volume
  linarith only [low,hi]
end Growth.TwoImages
end
@[expose] public noncomputable section
namespace Growth.TwoImages
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 760000
variable {G J F E : Type} [Group G] [Group J] [DecidableEq J] [Group F] [Group E]
  {S : Finset G} {H : Subgroup G} {X Y : Finset J} {u w n b D : ℕ}
theorem split (a : Alphabet X) (p : J →* E) (q : J →* F) (n : ℕ) :
    mass ((fibre X q).image p) n + mass (X.image q) n ≤ mass X (3*(n+1))+100 := by
  have y : Alphabet (fibre X q) := section_alpha a _ _
  linarith only [image_mass p y (le_refl (n+1)),
    mass_mono (alpha_image q a) (Nat.le_succ n),mass_product a q (n+1)]

theorem half (a : Alphabet X) (p : J →* E) (q : J →* F) (n : ℕ) :
    mass ((fibre X q).image p) n ≤ mass X (3*(n+1))/2+50 ∨
    mass (X.image q) n ≤ mass X (3*(n+1))/2+50 := by
  by_contra! h
  linarith only [h.1,h.2,split a p q n]

theorem keep (a : Alphabet X) (q : J →* F) {K : Subgroup J}
    (c : K ≤ q.ker) (Y : Finset J) (b : Y ⊆ X) (e : gen Y = K) :
    K ≤ gen (fibre X q) := by
  rw [← e]
  apply gen_mono
  intro x hx
  exact section_spec.mpr ⟨BGT.Walks.in_power a.unit (b hx) (by decide : 0 < 2),
    c (by rw [← e]; exact BGT.Gap.letter hx)⟩
end Growth.TwoImages
end
@[expose] public noncomputable section
namespace Growth.KernelChoice
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 760000
variable {G J F E : Type} [Group G] [Group J] [Group F] [Group E]
  {S : Finset G} {H : Subgroup G} {X Y : Finset J} {u w n b D : ℕ}
open TwoImages
variable {Z V : Finset H} {p : H →* E} {q : H →* F}
def letters (S : Finset G) (H : Subgroup G) (w : ℕ) :=
  (S^w).preimage H.subtype (fun _ _ _ _ e => Subtype.ext e)

theorem mem {x : H} : x ∈ letters S H w ↔ x.val ∈ S^w := mem_preimage

theorem alpha (a : Alphabet S) (H : Subgroup G) (w : ℕ) :
    Alphabet (letters S H w) :=
  ⟨mem.mpr (one_mem_pow a.unit),
    fun _ hx => mem.mpr ((a.power w).inv _ (mem.mp hx))⟩

theorem score (a : Alphabet S) (h : 2 ≤ w) (H : Subgroup G) (room : w*b+1 ≤ D) :
    mass (letters S H w) b ≤ mass S D :=
  mass_section a (MonoidHom.id H) (alpha a H w)
    (fun y hy => ⟨y,mem.mp hy,rfl⟩)
    (fun _ hy => mem.mpr (a.pad hy h)) room

theorem grow {T : Finset H} (h : T ⊆ letters S H w) (n : ℕ) :
    T^n ⊆ letters S H (w*n) := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero,mem_one] at hx
    exact mem.mpr (by simp [hx])
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
    rw [Nat.mul_succ]
    exact mem.mpr (BGT.Walks.mem_power (mem.mp (ih hy)) (mem.mp (h hz)))
end Growth.KernelChoice
end
@[expose] public noncomputable section
namespace Growth.KernelChoice
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 760000
variable {G J F E : Type} [Group G] [Group J] [Group F] [Group E]
  {S : Finset G} {H : Subgroup G} {X Y : Finset J} {u w n b D : ℕ}
open TwoImages
variable {Z V : Finset H} {p : H →* E} {q : H →* F}
structure Pass (S : Finset G) (T : Finset H) (p : H →* E) (Z : Finset H)
    (w n D : ℕ) : Prop where
  alpha : Alphabet T
  keep : gen Z ≤ gen T
  room : T^n ⊆ letters S H (2*w*n)
  cost : mass (T.image p) n ≤ mass S D/2+50

theorem choose (a : Alphabet S) (h : 2 ≤ w)
    (room : w*(3*(n+1))+1 ≤ D) (p : H →* E) (q : H →* F)
    (z : Z ⊆ letters S H w) (v : V ⊆ letters S H w) (hide : gen Z ≤ q.ker) :
    (∃ T, Pass S T p Z w n D) ∨ (∃ T, Pass S T q V w n D) := by
  let X := letters S H w
  have d : Alphabet X := alpha a H w
  have r := score a h H room
  rcases half d p q n with low|low
  · left
    refine ⟨fibre X q,section_alpha d q.ker 2,keep d q hide _ z rfl,?_,by dsimp [X] at low ⊢;linarith only [r,low]⟩
    have u := grow (show X ⊆ letters S H w from fun _ hx => hx) 2
    rw [mul_comm w 2] at u
    refine grow ?_ n
    intro x hx
    exact u (inside X q hx)
  right
  refine ⟨X,d,gen_mono v,?_,by dsimp [X] at low ⊢;linarith only [r,low]⟩
  have u : X ⊆ letters S H (2*w) :=
    fun _ hx => mem.mpr (a.pad (mem.mp hx) (by omega))
  exact grow u n
end Growth.KernelChoice
end
@[expose] public noncomputable section
namespace Growth.KernelChoice
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 760000
variable {G J F E : Type} [Group G] [Group J] [Group F] [Group E]
  {S : Finset G} {H : Subgroup G} {X Y : Finset J} {u w n b D : ℕ}
open TwoImages
variable {Z V : Finset H} {p : H →* E} {q : H →* F}
theorem lifts {T : Finset H} (a : Pass S T p Z w n D)
    {x : E} (hx : x ∈ (T.image p)^n) :
    ∃ z : H, z.val ∈ S^(2*w*n) ∧ p z = x := by
  rw [← image_pow] at hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact ⟨z,mem.mp (a.room hz),rfl⟩

theorem inner {T : Finset H} (a : Pass S T p Z w n D) : (gen Z).map p ≤ gen (T.image p) := by
  rw [gen_image]
  exact map_mono a.keep

theorem small {T : Finset H} (a : Pass S T p Z w n D)
    (s : Alphabet S) (room : w*(3*(n+1))+1 ≤ D) :
    ∀ x ∈ (T.image p)^n, ∃ z : H, z.val ∈ S^D ∧ p z = x := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := lifts a hx
  exact ⟨z,s.pad hz (by nlinarith),rfl⟩
end Growth.KernelChoice
end


/- Growth project. Restricting the action with the retained denominator.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TransferData
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
structure Frame (L : J → ℕ) (X : Finset J) (T : Finset G)
    (τ : G →* MulAut J) (R A t w u : ℕ) : Prop where
  room : ∃ B, Room L B w t
  base : Base L τ X R
  ob : Obstruction L u
  cap : u ≤ w
  size : T.card < 2^t
  move : ∀ g ∈ T, Move L τ A g
  see : ∀ g ∈ T, g ≠ 1 → τ g ≠ 1

structure Budget (R A t u r : ℕ) : Prop where
  loss : r+2*(R*t) ≤ u
  short : 2*maxLength R A t+2*A ≤ r

theorem Budget.base (e : Budget R A t u r) : R ≤ maxLength R A t ∧
    maxLength R A t ≤ r ∧ r ≤ u := by
  have p := e.loss
  have q := e.short
  unfold maxLength at q ⊢
  omega

theorem Frame.open_ball [Nontrivial J] (f : Frame L X T τ R A t w u)
    (p : FiniteExclusion.cost R A t ≤ u) : ∃ g, g ∉ T := by
  obtain ⟨_,room⟩ := f.room
  exact FiniteExclusion.misses room f.ob p f.cap f.base f.size f.move

theorem Frame.section [K.Normal] (f : Frame L X T τ R A t w u)
    (d : Budget R A t u r) (a : Alphabet S) (b : gen S = ⊤) (i : S ⊆ T) :
    ∃ U, ActionRange.Section L τ K R A t U := by
  obtain ⟨_,room⟩ := f.room
  have m := d.base.2.1.trans (d.base.2.2.trans f.cap)
  exact ActionRange.choose (ThinNormal.ball room m) a b (fun g h => f.move g (i h))
end Growth.TransferData
end
@[expose] public noncomputable section
namespace Growth.TransferData
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
def below (T : Finset G) (K : Subgroup G) :=
  T.preimage K.subtype (fun _ _ _ _ h => Subtype.ext h)

theorem mem_below {z : K} : z ∈ below T K ↔ z.val ∈ T := mem_preimage

theorem below_size (T : Finset G) (K : Subgroup G) : (below T K).card ≤ T.card :=
  card_le_card_of_injOn K.subtype (fun _ h => mem_below.mp h) (fun _ _ _ _ h => Subtype.ext h)

def action (a : ActionRange.Section L τ K R A t U) : K →* MulAut (gen U) :=
  (restrict a.stab).comp K.subtype

theorem full (a : ActionRange.Section L τ K R A t U) :
    Full (action a) := by
  intro z
  obtain ⟨g,hg,e⟩ := mem_source.mp (a.range z.property)
  refine ⟨⟨g,hg⟩,?_⟩
  apply MulEquiv.ext
  intro y
  apply Subtype.ext
  change τ g y.val = z.val*y.val*z.val⁻¹
  rw [e,MulAut.conj_apply]

theorem Frame.descend [K.Normal] (f : Frame L X T τ R A t w u)
    (d : Budget R A t u r) (a : ActionRange.Section L τ K R A t U) :
    Frame (fun z : gen U => L z.val) (generators U) (below T K) (action a)
      (maxLength R A t) A t w r := by
  obtain ⟨_,room⟩ := f.room
  obtain ⟨lo,mid,hi⟩ := d.base
  have ob := ThinNormal.next room (lo.trans (mid.trans (hi.trans f.cap))) f.base a
    f.ob d.loss f.cap
  refine ⟨ThinNormal.inside room _,⟨⟨f.base.metric.one,fun x y =>
    f.base.metric.mul x.val y.val, fun x => f.base.metric.inv x.val⟩,full a,
    full_gen _,fun z hz => a.short z.val (mem_preimage.mp hz)⟩,ob,hi.trans f.cap,
    (below_size ..).trans_lt f.size,fun g hg z => f.move _ (mem_below.mp hg) z.val,?_⟩
  intro g hg n h
  have e : g.val ≠ 1 := fun m => n (Subtype.ext m)
  have p := mem_below.mp hg
  have q := d.short
  exact detected f.base a g.property (f.see _ p e) (f.move _ p)
    (ThinNormal.clear_sub ob) (by omega) ((trivial_iff a.stab).mp h)
end Growth.TransferData
end
@[expose] public noncomputable section
namespace Growth.TransferData
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
theorem Frame.not_abelian [K.Normal] (f : Frame L X T τ R A t w u)
    (d : Budget R A t u r) (a : ActionRange.Section L τ K R A t U)
    {g : G} (hg : g ∈ K) (h : g ∈ T) (n : g ≠ 1)
    (c : ∀ x ∈ K, ∀ y ∈ K, Commute x y) : False := by
  obtain ⟨_,room⟩ := f.room
  exact ThinNormal.not_abelian room f.base a f.ob d.loss f.cap d.short
    hg (f.see _ h n) (f.move _ h) c

theorem Frame.nontrivial [K.Normal] (f : Frame L X T τ R A t w u)
    (a : ActionRange.Section L τ K R A t U)
    {g : G} (hg : g ∈ K) (h : g ∈ T) (n : g ≠ 1) : Nontrivial (gen U) := by
  obtain ⟨z,_,v,ne,_⟩ := seed f.base a hg (f.see _ h n) (f.move _ h)
  exact ⟨⟨⟨τ g z*z⁻¹,BGT.Gap.letter v⟩,1,fun e => ne (congrArg Subtype.val e)⟩⟩

theorem Frame.hidden (f : Frame L X T τ R A t w u)
    (d : Budget R A t u r) (a : ActionRange.Section L τ K R A t U)
    (y : Z ⊆ T) (c : ∀ x ∈ gen Z, ∀ k ∈ K, Commute x k) :
    gen Z ≤ (restrict a.stab).ker :=
  hidden_generators _ Z f.base a rfl (fun _ hz => f.move _ (y hz))
    c (ThinNormal.center_clear f.ob) (d.short.trans d.base.2.2)
end Growth.TransferData
end
@[expose] public noncomputable section
namespace Growth.ActionMarking
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open TransferData
variable {n m b l v : ℕ} {h : ℝ}
def Ready (R A t w u n : ℕ) (h : ℝ) : Prop :=
  ∃ (J : Type) (_instJ : Group J) (G : Type) (_instG : Group G)
      (L : J → ℕ) (X : Finset J) (τ : G →* MulAut J) (S : Finset G),
    Nontrivial J ∧ Alphabet S ∧ gen S = ⊤ ∧
      Frame L X (S^n) τ R A t w u ∧ mass S n ≤ h

theorem alphabet (s : Alphabet S) : Alphabet (generators S) := by
  refine ⟨mem_preimage.mpr s.unit,?_⟩
  intro g hg
  exact mem_preimage.mpr (s.inv g.val (mem_preimage.mp hg))

theorem back (S : Finset G) :
    (generators S).image (gen S).subtype = S := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_preimage.mp hy
  intro h
  exact mem_image.mpr ⟨⟨x,BGT.Gap.letter h⟩,mem_preimage.mpr h,rfl⟩

theorem size (S : Finset G) [DecidableEq (gen S)] (n : ℕ) :
    ((generators S)^n).card = (S^n).card := by
  have m := card_image_of_injective ((generators S)^n)
    (show Function.Injective (gen S).subtype from fun _ _ e => Subtype.ext e)
  rw [image_pow,back] at m
  exact m.symm

theorem mass_exact (S : Finset G) [DecidableEq (gen S)] (n : ℕ) : mass (generators S) n = mass S n := by
  have e := size S 1
  rw [pow_one,pow_one] at e
  unfold mass volume
  rw [size,e]
end Growth.ActionMarking
end
@[expose] public noncomputable section
namespace Growth.ActionMarking
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open TransferData
variable {n m b l v : ℕ} {h : ℝ}
theorem image_ready [DecidableEq G] [K.Normal] (f : Frame L X T τ R A t w u)
    (d : Budget R A t u r) (a : ActionRange.Section L τ K R A t U)
    {g : G} (hg : g ∈ K) (i : g ∈ T) (ne : g ≠ 1)
    (z : Alphabet Z) (keep : K ≤ gen Z) (sub : Z^n ⊆ T)
    (score : mass (Z.image (restrict a.stab)) n ≤ h) :
    Ready (maxLength R A t) A t w r n h := by
  let p := restrict a.stab
  let W := Z.image p
  let : DecidableEq (gen W) := Classical.typeDecidableEq _
  have v := f.descend d a
  refine ⟨gen U,inferInstance,gen W,inferInstance,fun x => L x.val,generators U,
    (gen W).subtype,generators W,f.nontrivial a hg i ne,alphabet (alpha_image p z),
    full_gen _,?_,by rw [mass_exact];exact score⟩
  have keep' : K.map p ≤ gen W := by
    unfold W
    rw [gen_image]
    exact Subgroup.map_mono keep
  have inner : Full (gen W).subtype := by
    intro x
    obtain ⟨b,e⟩ := full a x
    exact ⟨⟨p b.val,keep' (mem_map_of_mem p b.property)⟩,e⟩
  have low : W^n ⊆ T.image p := by
    unfold W
    rw [← image_pow]
    exact image_subset_image sub
  refine ⟨v.room,⟨v.base.metric,inner,v.base.gens,v.base.short⟩,v.ob,v.cap,?_,?_,?_⟩
  · rw [size]
    exact ((card_le_card low).trans card_image_le).trans_lt f.size
  · intro x hx y
    have e : x.val ∈ W^n := by
      have h₁ := mem_image_of_mem (gen W).subtype hx
      rw [image_pow,back] at h₁
      exact h₁
    obtain ⟨b,hb,q⟩ := mem_image.mp (low e)
    change L ((x.val y).val) ≤ L y.val+2*A
    rw [← q]
    exact f.move b hb y.val
  intro x _ n e
  exact n (Subtype.ext e)
end Growth.ActionMarking
end
@[expose] public noncomputable section
namespace Growth.ActionMarking
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open TransferData
variable {n m b l v : ℕ} {h : ℝ}
theorem point (i : Z ⊆ T) (ne : gen Z ≠ ⊥) : ∃ g ∈ gen Z, g ∈ T ∧ g ≠ 1 := by
  by_contra! e
  apply ne
  apply bot_unique
  exact gen_le.mpr fun x hx => mem_bot.mpr (e _ (BGT.Gap.letter hx) (i hx))

theorem reduce (f : Frame L X T τ R A t w u)
    (d : Budget R A t u r) (s : Alphabet S) (b : gen S = ⊤) (i : S ⊆ T)
    (z : Alphabet Z) (nz : gen Z ≠ ⊥) (normal : (gen Z).Normal)
    (sub : Z^(n+1) ⊆ T) (score : mass Z (n+1) ≤ h) :
    Ready (maxLength R A t) A t w r n h := by
  let := normal
  obtain ⟨U,a⟩ := f.section (K := gen Z) d s b i
  have l : Z ⊆ T := fun _ hx => sub (BGT.Walks.in_power z.unit hx (Nat.succ_pos n))
  obtain ⟨g,hg,j,ne⟩ := point l nz
  exact image_ready f d a hg j ne z le_rfl
    ((pow_subset_pow_right z.unit (Nat.le_succ _)).trans sub)
    ((image_mass (restrict a.stab) z le_rfl).trans score)
end Growth.ActionMarking
end
@[expose] public noncomputable section
namespace Growth.TwoRestrictions
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open TransferData
variable {n m b l v : ℕ} {h : ℝ}
open ActionMarking
variable {P Q W Y : Finset K} {U₁ U₂ : Finset J}
theorem below_subset (i : S^m ⊆ T) (p : P ⊆ KernelChoice.letters S K m) :
    P ⊆ below T K :=
  fun _ hx => mem_below.mpr (i (KernelChoice.mem.mp (p hx)))

theorem send {σ : K →* MulAut J} (f : Frame L X (below T K) σ R A t w u)
    (d : Budget R A t u r) (a : ActionRange.Section L σ (gen P) R A t U₁)
    (e : (gen P).Normal) (z : gen P ≠ ⊥)
    (p : P ⊆ below T K) (i : S^(2*b*n) ⊆ T)
    (pass : KernelChoice.Pass S W (restrict a.stab) P b n m) :
    Ready (maxLength R A t) A t w r n (mass S m/2+50) := by
  let := e
  obtain ⟨g,hg,l,ne⟩ := point p z
  exact image_ready f d a hg l ne pass.alpha pass.keep
    (below_subset i pass.room) pass.cost
end Growth.TwoRestrictions
end
@[expose] public noncomputable section
namespace Growth.TwoRestrictions
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open TransferData
variable {n m b l v : ℕ} {h : ℝ}
open ActionMarking
variable {P Q W Y : Finset K} {U₁ U₂ : Finset J}
theorem pair {σ : K →* MulAut J} (f : Frame L X (below T K) σ R A t w u)
    (d : Budget R A t u r) (a : Alphabet S) (g : Alphabet Y)
    (full : gen Y = ⊤) (y : Y ⊆ below T K)
    (p : P ⊆ KernelChoice.letters S K b) (q : Q ⊆ KernelChoice.letters S K b)
    (ep : (gen P).Normal) (eqn : (gen Q).Normal)
    (np : gen P ≠ ⊥) (nq : gen Q ≠ ⊥)
    (c : ∀ x ∈ gen P, ∀ z ∈ gen Q, Commute x z)
    (i : S^(2*b*n) ⊆ T) (j : S^b ⊆ T) (l : 2 ≤ b) (room : b*(3*(n+1))+1 ≤ m) :
    Ready (maxLength R A t) A t w r n (mass S m/2+50) := by
  let := ep
  let := eqn
  obtain ⟨U₁,p₁⟩ := f.section (K := gen P) d g full y
  obtain ⟨U₂,p₂⟩ := f.section (K := gen Q) d g full y
  have h := f.hidden d p₂ (below_subset j p) c
  rcases KernelChoice.choose a l room (restrict p₁.stab) (restrict p₂.stab)
    p q h with ⟨W,pass⟩|⟨W,pass⟩
  · exact send f d p₁ ep np (below_subset j p) i pass
  exact send f d p₂ eqn nq (below_subset j q) i pass
end Growth.TwoRestrictions
end
@[expose] public noncomputable section
namespace Growth.TwoRestrictions
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open TransferData
variable {n m b l v : ℕ} {h : ℝ}
open ActionMarking
variable {P Q W Y : Finset K} {U₁ U₂ : Finset J}
theorem halve [K.Normal] (f : Frame L X T τ R A t w u)
    (d : Budget R A t u r) (d' : Budget (maxLength R A t) A t r v)
    (a : Alphabet S) (e : gen S = ⊤)
    (full : gen (KernelChoice.letters S K b) = ⊤)
    (p : P ⊆ KernelChoice.letters S K b) (q : Q ⊆ KernelChoice.letters S K b)
    (ep : (gen P).Normal) (eqn : (gen Q).Normal)
    (np : gen P ≠ ⊥) (nq : gen Q ≠ ⊥)
    (c : ∀ x ∈ gen P, ∀ z ∈ gen Q, Commute x z)
    (i : S^(2*b*n) ⊆ T) (j : S^b ⊆ T) (l : 2 ≤ b) (room : b*(3*(n+1))+1 ≤ m) :
    Ready (maxLength (maxLength R A t) A t) A t w v n (mass S m/2+50) := by
  have y : S ⊆ T := fun _ hx => j (BGT.Walks.in_power a.unit hx (by omega))
  obtain ⟨U,x⟩ := f.section (K := K) d a e y
  exact pair (f.descend d x) d' a (KernelChoice.alpha a K b) full
    (below_subset j (fun _ hx => hx)) p q ep eqn np nq c i j l room
end Growth.TwoRestrictions
end
@[expose] public noncomputable section
namespace Growth.OriginalAction
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open TransferData
variable {n m b l v : ℕ} {h : ℝ}
open ActionMarking TwoRestrictions
variable {P Q : Finset K}
theorem exists_length (a : Alphabet S) (b : gen S = ⊤) (x : G) :
    ∃ j : ℕ, x ∈ S^j := a.to_word (by rw [b];exact mem_top x)

def length (a : Alphabet S) (b : gen S = ⊤) (x : G) :=
  Nat.find (exists_length a b x)

theorem witness (a : Alphabet S) (b : gen S = ⊤) (x : G) :
    x ∈ S^(length a b x) := Nat.find_spec (exists_length a b x)

theorem ball (a : Alphabet S) (b : gen S = ⊤) {x : G} {j : ℕ} :
    length a b x ≤ j ↔ x ∈ S^j :=
  ⟨fun e => a.pad (witness a b x) e,fun h => Nat.find_min' (exists_length a b x) h⟩

theorem metric (a : Alphabet S) (b : gen S = ⊤) : KernelCover.Metric (length a b) := by
  have e (x : G) : length a b x⁻¹ ≤ length a b x :=
    (ball a b).mpr ((a.power _).inv x (witness a b x))
  refine ⟨Nat.eq_zero_of_le_zero ((ball a b).mpr (by simp)),fun x y => (ball a b).mpr
    (BGT.Walks.mem_power (witness a b x) (witness a b y)),fun x => le_antisymm (e _) ?_⟩
  simpa only [inv_inv] using e x⁻¹

def Blocked (S : Finset G) (u : ℕ) : Prop :=
  ∀ K : Subgroup G, K.Normal → SeriesAt (S^u) K → K = ⊥

theorem prevent (a : Alphabet S) (b : gen S = ⊤) (c : Blocked S u) :
    Obstruction (length a b) u := by
  intro K d Z z s
  exact c K d (s.mono (fun _ hx => (ball a b).mp (z _ hx)))
end Growth.OriginalAction
end
@[expose] public noncomputable section
namespace Growth.OriginalAction
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open TransferData
variable {n m b l v : ℕ} {h : ℝ}
open ActionMarking TwoRestrictions
variable {P Q : Finset K}
theorem start (a : Alphabet S) (e : gen S = ⊤) (c : Blocked S u)
    (p : 0 < t) (size : (S^m).card < 2^t) (room : u*t ≤ m) (short : A ≤ u) :
    Frame (length a e) S (S^A) MulAut.conj 1 A t u u := by
  have d := metric a e
  have ob := prevent a e c
  have v : A ≤ m := short.trans ((Nat.le_mul_of_pos_right _ p).trans room)
  refine ⟨⟨S^m,d,p,fun x hx => (ball a e).mp (hx.trans room),size⟩,
    ⟨d,fun x => ⟨x,rfl⟩,e,fun x hx => (ball a e).mpr (by rwa [pow_one])⟩,ob,le_rfl,
    (card_le_card (pow_subset_pow_right a.unit v)).trans_lt size,?_,?_⟩
  · intro g hg x
    rw [MulAut.conj_apply]
    linarith only [d.mul (g*x) g⁻¹,d.mul g x,d.inv g,(ball a e).mpr hg]
  intro g hg n h
  apply n
  apply ThinNormal.center_clear ob _ (mem_top _) (((ball a e).mpr hg).trans short)
  intro z _
  have u₁ := DFunLike.congr_fun h z
  rw [MulAut.conj_apply,MulAut.one_apply] at u₁
  exact mul_inv_eq_iff_eq_mul.mp u₁
end Growth.OriginalAction
end
@[expose] public noncomputable section
namespace Growth.OriginalAction
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 790000
open KernelCover LengthSections ActionRange CentralMovement SeriesTransfer RestrictInner
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B X : Finset J} {D H : Subgroup J}
  {R A t w u r : ℕ} {S T Z : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open TransferData
variable {n m b l v : ℕ} {h : ℝ}
open ActionMarking TwoRestrictions
variable {P Q : Finset K}
theorem halve [K.Normal] (a : Alphabet S) (e : gen S = ⊤) (c : Blocked S u)
    (t₀ : 0 < t) (size : (S^m).card < 2^t) (room : u*t ≤ m) (short : A ≤ u)
    (d : Budget 1 A t u r) (d' : Budget (maxLength 1 A t) A t r v)
    (full : gen (KernelChoice.letters S K b) = ⊤)
    (p : P ⊆ KernelChoice.letters S K b) (q : Q ⊆ KernelChoice.letters S K b)
    (ep : (gen P).Normal) (eqn : (gen Q).Normal)
    (np : gen P ≠ ⊥) (nq : gen Q ≠ ⊥)
    (comm : ∀ x ∈ gen P, ∀ z ∈ gen Q, Commute x z)
    (i : 2*b*n ≤ A) (j : b ≤ A) (l : 2 ≤ b) (space : b*(3*(n+1))+1 ≤ m) :
    Ready (maxLength (maxLength 1 A t) A t) A t u v n (mass S m/2+50) :=
  TwoRestrictions.halve (start a e c t₀ size room short) d d' a e full p q
    ep eqn np nq comm (pow_subset_pow_right a.unit i) (pow_subset_pow_right a.unit j) l space
end Growth.OriginalAction
end

/- Growth project. The long quotient step in a minimal failure.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LiftSeries
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 670000
variable {G F : Type} [Group G] [Group F] {A B S : Finset G} {C : Finset F}
  {q : G →* F} {H K : Subgroup F} {D d : ℕ}
theorem normal (n : K ≤ normalizer H) : K.comap q ≤ normalizer (H.comap q) := by
  intro x hx
  apply mem_normalizer_iff.mpr
  intro z
  change q z ∈ H ↔ q (x*z*x⁻¹) ∈ H
  rw [map_mul,map_mul,map_inv]
  exact mem_normalizer_iff.mp (n hx) _

theorem lift (a : C ⊆ B.image q) (h : StepAt C H K) :
    StepAt B (H.comap q) (K.comap q) := by
  rcases h with m | ⟨g,hg,gk,v⟩
  · left
    intro x hx
    obtain ⟨z,hz,hk,f⟩ := m (q x) hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (a hz)
    refine ⟨y,hy,hk,?_⟩
    change q (y⁻¹*x) ∈ H
    rwa [map_mul,map_inv]
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (a hg)
  refine .inr ⟨z,hz,gk,?_⟩
  intro x hx
  obtain ⟨j,t⟩ := v (q x) hx
  refine ⟨j,?_⟩
  change q ((z^j)⁻¹*x) ∈ H
  rwa [map_mul,map_inv,map_zpow]
end Growth.LiftSeries
end
@[expose] public noncomputable section
namespace Growth.LiftSeries
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 670000
variable {G F : Type} [Group G] [Group F] {A B S : Finset G} {C : Finset F}
  {q : G →* F} {H K : Subgroup F} {D d : ℕ}
theorem through (a : C ⊆ B.image q) (ker : SeriesAt B q.ker) (h : SeriesAt C H) :
    SeriesAt B (H.comap q) := by
  induction h with
  | start => exact ker
  | step _ sub n w ih => exact ih.step (comap_mono sub) (normal n) (lift a w)

def Wins (S : Finset G) (D : ℕ) := SeriesAt (S^(D/2)) (⊤ : Subgroup G)

theorem win (s : Alphabet S) (sub : d ≤ D)
    (ker : SeriesAt (S^(D/2)) q.ker) (h : Wins (S.image q) d) : Wins S D := by
  have e : (S.image q)^(d/2) ⊆ (S^(D/2)).image q := by
    rw [← image_pow]
    exact image_subset_image (pow_subset_pow_right s.unit (by omega))
  have m := through e ker h
  rwa [comap_top] at m
end Growth.LiftSeries
end
@[expose] public noncomputable section
namespace Growth.LiftSeries
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 670000
variable {G F : Type} [Group G] [Group F] {A B S : Finset G} {C : Finset F}
  {q : G →* F} {H K : Subgroup F} {D d : ℕ}
theorem covered (full : ∀ x, x ∈ S^(D/2)) : Wins S D := by
  refine SeriesAt.start.step bot_le (by rw [normalizer_eq_top]) (.inl ?_)
  exact fun x h => ⟨x,full x,h,by simp⟩

theorem short_point {M : Subgroup G} (p : SeriesAt A M) (ne : M ≠ ⊥) :
    ∃ z ∈ A, z ∈ M ∧ z ≠ 1 := by
  obtain ⟨Y,u,e⟩ := p.inside
  change gen Y = M at e
  by_contra! h
  apply ne
  apply bot_unique
  rw [← e]
  exact gen_le.mpr fun z hz => mem_bot.mpr (h z (u hz) (by rw [← e];exact BGT.Gap.letter hz))
end Growth.LiftSeries
end
@[expose] public noncomputable section
namespace Growth.SmallReserve
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LiftSeries
variable {G F : Type} [Group G] [Group F] {S : Finset G} {M : Subgroup G}
  {q : G →* F} {D d b : ℕ} {V W u v α : ℝ}
def root (D : ℕ) : ℝ := (D:ℝ)^((100:ℝ)⁻¹)

theorem nonneg (D : ℕ) : 0 ≤ root D := rpow_nonneg (Nat.cast_nonneg _) _

theorem hundred (D : ℕ) : root D^100 = (D:ℝ) := by
  unfold root
  convert rpow_inv_natCast_pow (Nat.cast_nonneg D) (show (100:ℕ) ≠ 0 by decide) using 1

theorem loss (D : ℕ) : root D^98 = (D:ℝ)^(98/100:ℝ) := by
  unfold root
  rw [← rpow_mul_natCast (Nat.cast_nonneg D)]
  norm_num

structure Safe (D : ℕ) (V u : ℝ) : Prop where
  pos : 0 ≤ u
  charge : exp (u/100)+min V (root D/4) ≤ root D

theorem fresh (p : 0 ≤ u) (room : (4:ℝ)^100*exp u ≤ D) : Safe D V u := by
  have m : (4:ℝ)*exp (u/100) ≤ root D := by
    apply le_of_pow_le_pow_left₀ (show (100:ℕ) ≠ 0 by decide) (nonneg D)
    rw [mul_pow,hundred,← exp_nat_mul]
    convert room using 2
    norm_num
    ring
  exact ⟨p,by linarith only [m,min_le_right V (root D/4),exp_pos (u/100)]⟩

theorem Safe.scale (s : Safe D V u) (v₀ : 0 ≤ V) : exp (u/100) ≤ root D := by
  have p := le_min v₀ (div_nonneg (nonneg D) (by norm_num : (0:ℝ) ≤ 4))
  linarith only [p,s.charge]

theorem Safe.radius (s : Safe D V u) (v₀ : 0 ≤ V) : exp u ≤ D := by
  have p := pow_le_pow_left₀ (exp_pos _).le (s.scale v₀) 100
  rw [hundred,← exp_nat_mul] at p
  convert p using 2
  norm_num
  ring
end Growth.SmallReserve
end
@[expose] public noncomputable section
namespace Growth.SmallReserve
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LiftSeries
variable {G F : Type} [Group G] [Group F] {S : Finset G} {M : Subgroup G}
  {q : G →* F} {D d b : ℕ} {V W u v α : ℝ}
theorem half_step {a c : ℝ} (a₀ : 2 ≤ a) (c₀ : 0 ≤ c) (cost : a^100 ≤ c^100+a^98) :
    a ≤ c+1/2 := by
  by_contra! h
  have ca : c < a := by linarith
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c₀ ca.le 99) c₀
  have p := mul_lt_mul_of_pos_right h (pow_pos (show 0 < a by linarith) 99)
  have q := mul_le_mul_of_nonneg_left a₀ (pow_nonneg (show 0 ≤ a by linarith) 98)
  linarith only [p,q,cost,v]

theorem Safe.pay (s : Safe D V u) (cost : (D:ℝ) ≤ d+(D:ℝ)^(98/100:ℝ))
    (a : 2 ≤ root D) (drop : W + log 2 ≤ V) (small : W + 1/2 ≤ root D/4) :
    Safe d W u := by
  have p := half_step a (nonneg d) (by rw [hundred,hundred,loss];exact cost)
  have two : (1:ℝ)/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have save : W + 1/2 ≤ min V (root D/4) := le_min (by linarith only [drop,two]) small
  exact ⟨s.pos,by linarith only [s.charge,p,save,min_le_left W (root d/4)]⟩
end Growth.SmallReserve
end
@[expose] public noncomputable section
namespace Growth.SmallReserve
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LiftSeries
variable {G F : Type} [Group G] [Group F] {S : Finset G} {M : Subgroup G}
  {q : G →* F} {D d b : ℕ} {V W u v α : ℝ}
theorem quotient (a : Alphabet S) (s : Safe D (volume S D) u)
    (size : 2 ≤ root D) (step : d+b ≤ D) (short : d+1 ≤ D)
    (cost : (D:ℝ) ≤ d+(D:ℝ)^(98/100:ℝ))
    {x : G} (hx : x ∈ S^b) (hker : x ∈ q.ker) (ne : x ≠ 1)
    (small : mass S D + log (S.image q).card ≤ root D/4) :
    Safe d (volume (S.image q) d) u ∧ mass (S.image q) d ≤ mass S D ∧
      ((S.image q)^d).card < (S^D).card := by
  have c := image_mass q a short
  have h := image_half a step hx hker ne
  have p : 0 < ((S.image q)^d).card := Nat.cast_pos.mp (pos_ball (alpha_image q a) d)
  refine ⟨s.pay cost size (image_drop a step hx hker ne) ?_,c,by omega⟩
  unfold mass at c small
  linarith only [small,c]

theorem absolute (a : Alphabet S) (s : Safe D (volume S D) u)
    (size : 2 ≤ root D) (step : d+b ≤ D) (short : d+1 ≤ D)
    (cost : (D:ℝ) ≤ d+(D:ℝ)^(98/100:ℝ))
    {x : G} (hx : x ∈ S^b) (hker : x ∈ q.ker) (ne : x ≠ 1)
    (small : volume S D ≤ root D/4) :
    Safe d (volume (S.image q) d) u ∧ mass (S.image q) d ≤ mass S D ∧
      ((S.image q)^d).card < (S^D).card := by
  have h := image_half a step hx hker ne
  have p : 0 < ((S.image q)^d).card := Nat.cast_pos.mp (pos_ball (alpha_image q a) d)
  have z := image_drop a step hx hker ne
  refine ⟨s.pay cost size z ?_,image_mass q a short,by omega⟩
  linarith only [small,z,one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
end Growth.SmallReserve
end
@[expose] public noncomputable section
namespace Growth.MinimalVolume
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LiftSeries
variable {G F : Type} [Group G] [Group F] {S : Finset G} {M : Subgroup G}
  {q : G →* F} {D d b : ℕ} {V W u v α : ℝ}
open SmallReserve
variable {m n : ℕ} {Z : Finset F}
structure Eligible (S : Finset G) (D : ℕ) (v α u : ℝ) : Prop where
  mark : Alphabet S
  full : gen S = ⊤
  lower : v ≤ u
  cost : mass S D ≤ u^α
  room : Safe D (volume S D) u

def Good (v α : ℝ) : Prop :=
  ∀ (G : Type) (_inst : Group G) (S : Finset G) (D : ℕ) (u : ℝ),
    Eligible S D v α u → Wins S D

def Fails (v α : ℝ) (m : ℕ) : Prop :=
  ∃ (G : Type) (_inst : Group G) (S : Finset G) (D : ℕ) (u : ℝ),
    Eligible S D v α u ∧ ¬Wins S D ∧ (S^D).card = m

structure First (S : Finset G) (D : ℕ) (v α u : ℝ) : Prop extends Eligible S D v α u where
  fail : ¬Wins S D
  before : ∀ m < (S^D).card, ¬Fails v α m

theorem exists_first (bad : ¬Good v α) :
    ∃ (G : Type) (_inst : Group G) (S : Finset G) (D : ℕ) (u : ℝ), First S D v α u := by
  have p : ∃ m, Fails v α m := by
    by_contra! h
    apply bad
    intro G g S D u z
    by_contra e
    exact h _ ⟨G,g,S,D,u,z,e,rfl⟩
  obtain ⟨G,g,S,D,u,a,b,e⟩ := Nat.find_spec p
  exact ⟨G,g,S,D,u,a,b,fun k h => Nat.find_min p (by rwa [← e])⟩

theorem First.applies (h : First S D v α u) (a : Eligible Z d v α W)
    (less : (Z^d).card < (S^D).card) : Wins Z d := by
  by_contra e
  exact h.before _ less ⟨F,inferInstance,Z,d,W,a,e,rfl⟩
end Growth.MinimalVolume
end
@[expose] public noncomputable section
namespace Growth.MinimalVolume
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LiftSeries
variable {G F : Type} [Group G] [Group F] {S : Finset G} {M : Subgroup G}
  {q : G →* F} {D d b : ℕ} {V W u v α : ℝ}
open SmallReserve
variable {m n : ℕ} {Z : Finset F}
theorem First.exp (h : First S D v α u) : Real.exp u ≤ D :=
  h.room.radius (volume_nonneg _ _)

theorem First.log (h : First S D v α u) : u ≤ Real.log D :=
  (le_log_iff_exp_le ((exp_pos _).trans_le h.exp)).mpr h.exp

theorem First.miss (h : First S D v α u) : ¬∀ x ∈ gen S, x ∈ S^(D/2) := by
  intro cover
  exact h.fail (covered fun x => cover x (by rw [h.full];exact mem_top x))

theorem First.less (h : First S D v α u) : (S^(D/2)).card < (S^D).card := by
  have dp : 0 < (D:ℝ) := (exp_pos _).trans_le h.exp
  have e : 0 < D := Nat.cast_pos.mp dp
  exact strict_card h.mark (by omega) h.miss

theorem First.upper (h : First S D v α u) : ((D/2:ℕ):ℝ) < 4^100*Real.exp u := by
  by_contra! p
  have ok : Eligible S (D/2) v α u :=
    ⟨h.mark,h.full,h.lower,(mass_mono h.mark (by omega : D/2 ≤ D)).trans h.cost,
      fresh h.room.pos p⟩
  exact h.fail ((show SeriesAt (S^(D/2/2)) ⊤ from h.applies ok h.less).mono
    (pow_subset_pow_right h.mark.unit (by omega)))
end Growth.MinimalVolume
end
@[expose] public noncomputable section
namespace Growth.MinimalVolume
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LiftSeries
variable {G F : Type} [Group G] [Group F] {S : Finset G} {M : Subgroup G}
  {q : G →* F} {D d b : ℕ} {V W u v α : ℝ}
open SmallReserve
variable {m n : ℕ} {Z : Finset F}
theorem First.lift (h : First S D v α u) (onto : Function.Surjective q)
    (le : d ≤ D)
    (a : Safe d (volume (S.image q) d) u ∧ mass (S.image q) d ≤ mass S D ∧
      ((S.image q)^d).card < (S^D).card) :
    ¬SeriesAt (S^(D/2)) q.ker := by
  have top : gen (S.image q) = ⊤ := by
    rw [gen_image,h.full,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr onto]
  have e : Eligible (S.image q) d v α u :=
    ⟨alpha_image q h.mark,top,h.lower,a.2.1.trans h.cost,a.1⟩
  exact fun s => h.fail (win h.mark le s (h.applies e a.2.2))

theorem First.small_image (h : First S D v α u) (onto : Function.Surjective q)
    (size : 2 ≤ root D) (step : d+b ≤ D) (short : d+1 ≤ D)
    (cost : (D:ℝ) ≤ d+(D:ℝ)^(98/100:ℝ))
    {x : G} (hx : x ∈ S^b) (hker : x ∈ q.ker) (ne : x ≠ 1)
    (small : mass S D + Real.log (S.image q).card ≤ root D/4) :
    ¬SeriesAt (S^(D/2)) q.ker :=
  h.lift onto (by omega : d ≤ D) (SmallReserve.quotient h.mark h.room size step short
    cost hx hker ne small)
end Growth.MinimalVolume
end
@[expose] public noncomputable section
namespace Growth.OuterObstruction
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LiftSeries
variable {G F : Type} [Group G] [Group F] {S : Finset G} {M : Subgroup G}
  {q : G →* F} {D d b : ℕ} {V W u v α : ℝ}
open SmallReserve MinimalVolume OriginalAction TransferData ActionMarking LengthSections
variable {m n l A t r s w : ℕ} {P Q : Finset M}
theorem blocked (h : First S D v α u)
    (size : 2 ≤ root D) (small : volume S D ≤ root D/4)
    (pos : 1 ≤ b) (half : b ≤ D/2) (budget : (b:ℝ) ≤ (D:ℝ)^(98/100:ℝ)) :
    Blocked S b := by
  intro N normal z
  by_contra ne
  let := normal
  let q := QuotientGroup.mk' N
  obtain ⟨x,hx,inN,out⟩ := short_point z ne
  have e : q.ker = N := QuotientGroup.ker_mk' _
  have p : x ∈ q.ker := by rwa [e]
  have cost : (D:ℝ) ≤ (↑(D-b):ℝ)+(D:ℝ)^(98/100:ℝ) := by
    rw [Nat.cast_sub (by omega : b ≤ D)]
    linarith only [budget]
  have a := SmallReserve.absolute h.mark h.room size
    (by omega : D-b+b ≤ D) (by omega) cost hx p out small
  have j := h.lift (QuotientGroup.mk'_surjective N) (by omega : D-b ≤ D) a
  rw [e] at j
  exact j (z.mono (pow_subset_pow_right h.mark.unit half))

theorem size (h : First S D v α u) (big : 100 ≤ v) : 2 ≤ root D := by
  have a := h.room.scale (volume_nonneg _ _)
  linarith only [a,h.lower,big,add_one_le_exp (u/100)]
end Growth.OuterObstruction
end
@[expose] public noncomputable section
namespace Growth.OuterObstruction
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LiftSeries
variable {G F : Type} [Group G] [Group F] {S : Finset G} {M : Subgroup G}
  {q : G →* F} {D d b : ℕ} {V W u v α : ℝ}
open SmallReserve MinimalVolume OriginalAction TransferData ActionMarking LengthSections
variable {m n l A t r s w : ℕ} {P Q : Finset M}
theorem upper (h : First S D v α u) (big : 300 ≤ v) : log D ≤ 2*u := by
  have dp : 0 < (D:ℝ) := (exp_pos _).trans_le h.exp
  have p : (D:ℝ) ≤ 2*((D/2:ℕ):ℝ)+1 := by
    exact_mod_cast (by omega : D ≤ 2*(D/2)+1)
  have q : (4:ℝ)^100 ≤ exp (200:ℝ) := by
    have two : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) two 200
    rw [← exp_nat_mul] at hh
    norm_num at hh ⊢
    exact hh
  have y : (4:ℝ)^100*exp u ≤ exp (200+u) := by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right q (exp_pos _).le
  have f : 3 ≤ exp (u-200) := by linarith only [add_one_le_exp (u-200),h.lower,big]
  have g : 1 ≤ exp (200+u) := by linarith only [add_one_le_exp (200+u),h.lower,big]
  have k := mul_le_mul_of_nonneg_left f (exp_pos (200+u)).le
  rw [← exp_add,show 200+u+(u-200)=2*u by ring] at k
  apply (log_le_iff_le_exp dp).mpr
  linarith only [h.upper,p,y,g,k]
end Growth.OuterObstruction
end
@[expose] public noncomputable section
namespace Growth.OuterObstruction
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LiftSeries
variable {G F : Type} [Group G] [Group F] {S : Finset G} {M : Subgroup G}
  {q : G →* F} {D d b : ℕ} {V W u v α : ℝ}
open SmallReserve MinimalVolume OriginalAction TransferData ActionMarking LengthSections
variable {m n l A t r s w : ℕ} {P Q : Finset M}
theorem start [M.Normal] (h : First S D v α u) (big : 100 ≤ v)
    (small : volume S D ≤ root D/4)
    (pos : 1 ≤ b) (half : b ≤ D/2) (budget : (b:ℝ) ≤ (D:ℝ)^(98/100:ℝ))
    (t₀ : 0 < t) (count : (S^D).card < 2^t) (room : b*t ≤ D) (short : A ≤ b)
    (d : Budget 1 A t b r) (d' : Budget (maxLength 1 A t) A t r s)
    (full : gen (KernelChoice.letters S M w) = ⊤)
    (p : P ⊆ KernelChoice.letters S M w) (q : Q ⊆ KernelChoice.letters S M w)
    (ep : (gen P).Normal) (eqn : (gen Q).Normal)
    (np : gen P ≠ ⊥) (nq : gen Q ≠ ⊥)
    (comm : ∀ x ∈ gen P, ∀ z ∈ gen Q, Commute x z)
    (i : 2*w*n ≤ A) (j : w ≤ A) (l : 2 ≤ w) (space : w*(3*(n+1))+1 ≤ D) :
    Ready (maxLength (maxLength 1 A t) A t) A t b s n (mass S D/2+50) :=
  OriginalAction.halve h.mark h.full (blocked h (size h big) small pos half budget)
    t₀ count room short d d' full p q ep eqn np nq comm i j l space
end Growth.OuterObstruction
end
