/- The group parameter, its permanence properties and family criteria.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiniteSubnormal
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.GroupTheory.Abelianization.Finite
public import PowerGap.Metric
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Int.Interval
public import PowerGap.RatioDiameterConsequences
public import Mathlib.GroupTheory.Abelianization.Defs

/- The exact parameter in the finite-group estimate. -/
/-! A finite abelian group is (noncanonically) isomorphic to its character group.
Apply the isomorphism to a single element. Its order divides the cardinality of a
cyclic quotient. This avoids an extra factor in the comparison of bounds. -/

@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Subgroup

universe u
variable {G : Type u} [Group G] {m : ℕ}

def CyclicBound (G : Type u) [Group G] (m : ℕ) : Prop :=
  ∀ K : Subgroup G, K.IsSubnormal → ∀ (C : Type u) [Group C] [IsCyclic C]
    (f : K →* C), Function.Surjective f → Nat.card C ≤ m

theorem cyclic_power {B : Type u} [CommGroup B] [Finite B] (x : B) :
    ∃ (N : Subgroup B) (_ : N.Normal), IsCyclic (B ⧸ N) ∧ x ^ Nat.card (B ⧸ N) = 1 := by
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B (AlgebraicClosure ℚ)
  let χ := e.symm x
  let i := QuotientGroup.quotientKerEquivRange χ
  let f := χ.range.subtype.comp i.toMonoidHom
  have hf : Function.Injective f := Subtype.coe_injective.comp i.injective
  refine ⟨χ.ker,inferInstance,?_,?_⟩
  · exact isCyclic_of_injective_ringHom ((Units.coeHom (AlgebraicClosure ℚ)).comp f)
      (Units.val_injective.comp hf)
  apply e.symm.injective
  rw [map_pow,map_one]
  apply MonoidHom.ext
  intro a
  rw [MonoidHom.pow_apply,MonoidHom.one_apply,← map_pow]
  apply MonoidHom.mem_ker.mp
  apply (QuotientGroup.eq_one_iff _).mp
  rw [QuotientGroup.mk_pow,pow_card_eq_one']

theorem of_cyclicBound [Finite G] (h : CyclicBound G m) : Bound G m := by
  intro K sub x hx
  let z : K := ⟨x,hx⟩
  obtain ⟨N,normal,cyc,eq⟩ := cyclic_power (Group.Abelianization.of z)
  let f := (QuotientGroup.mk' N).comp (Group.Abelianization.of (G := K))
  have sf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective N).comp (Group.Abelianization.surjective_of K)
  refine ⟨_,Nat.card_pos,h K sub _ f sf,?_⟩
  rw [← map_pow] at eq
  have mem := MonoidHom.mem_ker.mpr eq
  rw [Group.Abelianization.ker_of] at mem
  rw [← K.map_subtype_commutator]
  exact Subgroup.mem_map_of_mem _ mem

theorem to_cyclicBound (b : Bound G m) : CyclicBound G m := by
  intro K sub C _ cyc f surj
  obtain ⟨g,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  obtain ⟨x,rfl⟩ := surj g
  obtain ⟨p,pos,le,mem⟩ := b K sub x x.property
  rw [← K.map_subtype_commutator] at mem
  obtain ⟨y,my,eq⟩ := Subgroup.mem_map.mp mem
  have e : y = x ^ p := Subtype.ext eq
  rw [e] at my
  have : IsMulCommutative C := IsCyclic.isMulCommutative
  have v := MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker f my)
  rw [map_pow] at v
  rw [← orderOf_eq_card_of_zpowers_eq_top gen]
  exact (Nat.le_of_dvd pos (orderOf_dvd_of_pow_eq_one v)).trans le

theorem bound_iff_cyclic [Finite G] : Bound G m ↔ CyclicBound G m :=
  ⟨to_cyclicBound,of_cyclicBound⟩

end Growth.SubnormalBound
end

/- Sharp lower bound for the diameter of a cyclic group with one generator. -/
@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset Subgroup BGT.Gap.Power
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {g x y : G}

theorem power_along_path (p : (SimpleGraph.mulCayley ({g}:Set G)).Walk x y) :
    ∃ j : ℤ, -(p.length:ℤ) ≤ j ∧ j ≤ p.length ∧ g^j = x⁻¹*y := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | @cons x y z adj p ih =>
    obtain ⟨j,lo,hi,hj⟩ := ih
    rw [SimpleGraph.Walk.length_cons]
    rcases ((SimpleGraph.mulCayley_adj _ _ _).mp adj).2 with l|r
    · have e : g = x⁻¹*y := (Set.mem_singleton_iff.mp l).symm
      refine ⟨1+j,by omega,by omega,?_⟩
      rw [zpow_add,hj,zpow_one,e,mul_assoc,mul_inv_cancel_left]
    have e : g = y⁻¹*x := (Set.mem_singleton_iff.mp r).symm
    refine ⟨-1+j,by omega,by omega,?_⟩
    rw [zpow_add,hj,zpow_neg_one,e,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

theorem connected_singleton [Finite G] (gen : Subgroup.zpowers g = ⊤) :
    (SimpleGraph.mulCayley ({g}:Set G)).Connected := by
  classical
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨1,fun x => ?_⟩
  have m : x ∈ Subgroup.zpowers g := by rw [gen];trivial
  obtain ⟨n,en⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr m)
  have mn : (1:G)⁻¹*x ∈ ball {g} n := by
    rw [inv_one,one_mul,← en,ball,Nat.floor_natCast]
    exact pow_mem_pow (mark_sub {g} (mem_singleton_self g))
  obtain ⟨p,_⟩ := walk_of_ball _ _ _ mn
  rw [coe_singleton] at p
  exact ⟨p⟩

theorem cyclic_size [Finite G] (gen : Subgroup.zpowers g = ⊤) :
    Nat.card G ≤ 2*(SimpleGraph.mulCayley ({g}:Set G)).diam+1 := by
  classical
  let Γ := SimpleGraph.mulCayley ({g}:Set G)
  let := Fintype.ofFinite G
  have conn := connected_singleton gen
  let I := Finset.Icc (-(Γ.diam:ℤ)) (Γ.diam:ℤ)
  have sub : (univ : Finset G) ⊆ I.image (fun j => g^j) := by
    intro x _
    obtain ⟨p,eq⟩ := conn.exists_walk_length_eq_dist 1 x
    have len : p.length ≤ Γ.diam :=
      eq.le.trans (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp conn))
    obtain ⟨j,lo,hi,hj⟩ := power_along_path p
    rw [inv_one,one_mul] at hj
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,hj⟩
  rw [Nat.card_eq_fintype_card,← card_univ]
  apply ((card_le_card sub).trans card_image_le).trans
  unfold I Γ
  rw [Int.card_Icc]
  omega

end Growth.SubnormalBound
end

/- Closed families of finite groups. -/
@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Subgroup

universe u
variable {G : Type u} [Group G] {m : ℕ}

abbrev Family := (G : Type u) → [Group G] → Prop

/-- Closure under quotients is phrased using surjective homomorphisms,
so includes closure under isomorphism. -/
structure Closed (P : Family.{u}) : Prop where
  normal : ∀ {G : Type u} [Group G] [Finite G], P G → ∀ (K : Subgroup G) [K.Normal], P K
  quotient : ∀ {G H : Type u} [Group G] [Group H] [Finite G], P G →
    ∀ (f : G →* H), Function.Surjective f → P H

def CyclicOrders (P : Family.{u}) (m : ℕ) : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] [IsCyclic G], P G → Nat.card G ≤ m

def UniformBound (P : Family.{u}) (m : ℕ) : Prop :=
  ∀ {G : Type u} [Group G] [Finite G], P G → Bound G m

variable {P : Family.{u}}

theorem subnormal_closed (cl : Closed P) [Finite G] (h : P G)
    {K : Subgroup G} (sub : K.IsSubnormal) : P K := by
  induction sub with
  | top => exact cl.normal h ⊤
  | step H K le _ n ih =>
    let e := Subgroup.subgroupOfEquivOfLe le
    exact cl.quotient (cl.normal ih (H.subgroupOf K)) e.toMonoidHom e.surjective

theorem cyclic_iff (cl : Closed P) : CyclicOrders P m ↔ UniformBound P m := by
  constructor
  · intro b G _ _ h
    apply of_cyclicBound
    intro K sub C _ cyc f sf
    have : Finite C := Finite.of_surjective _ sf
    exact b (cl.quotient (subnormal_closed cl h sub) f sf)
  intro b G _ _ cyc h
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  exact to_cyclicBound (b h) ⊤ .top G e.toMonoidHom e.surjective

end Growth.SubnormalBound
end

/- Absorb a fixed upper bound on the exponent of subnormal abelianizations. -/
@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {m n L w D : ℕ} {α β c d R T t q r : ℝ}

/-- The coefficient valid for the entire range (0, β]. -/
def adjusted (β d : ℝ) (m : ℕ) : ℝ := d / (1 + log m)^β

theorem adjust_pos (dp : 0 < d) (pos : 0 < m) : 0 < adjusted β d m := by
  have ml := log_nonneg (by exact_mod_cast pos : (1:ℝ) ≤ m)
  unfold adjusted
  positivity

theorem adjust_cost (dp : 0 < d) (ap : 0 < α) (ab : α ≤ β)
    (pos : 0 < m) (tp : 0 < t) :
    adjusted β d m * (height t)^α ≤ d * (height (t/m))^α := by
  have pm : (1:ℝ) ≤ m := by exact_mod_cast pos
  have ml := log_nonneg pm
  have bp : 1 ≤ 1 + log m := by linarith
  have a : 0 ≤ height t := zero_le_one.trans (le_max_left _ _)
  have b : 1 ≤ height (t/m) := le_max_left _ _
  have l : log t ≤ height (t/m) + log m := by
    have h : log (t/m) ≤ height (t/m) := le_max_right _ _
    rw [log_div tp.ne' (zero_lt_one.trans_le pm).ne'] at h
    linarith
  have e : height t ≤ (1+log m)*height (t/m) := by
    apply max_le
    · exact b.trans (le_mul_of_one_le_left (zero_le_one.trans b) bp)
    nlinarith only [l,ml,b]
  have k := rpow_le_rpow a e ap.le
  rw [Real.mul_rpow (zero_le_one.trans bp) (zero_le_one.trans b)] at k
  have v := k.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le bp ab)
    (rpow_nonneg (zero_le_one.trans b) _))
  apply (mul_le_mul_of_nonneg_left v (adjust_pos dp pos).le).trans
  unfold adjusted
  have n := (rpow_pos_of_pos (zero_lt_one.trans_le bp) β).ne'
  rw [← mul_assoc,div_mul_cancel₀ _ n]

/-- The estimates with no group-specific factor or scale. -/
structure Ordinary (G : Type u) [Group G] (α d : ℝ) : Prop where
  relative : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ∀ {r R : ℝ}, 1 ≤ r → 2*r < R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      d*(height (R/r))^α < between A r R
  absolute : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ∀ {R : ℝ}, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      d*(height R)^α < log ((ball A R).card:ℝ)
  diameter : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ∀ {r : ℝ}, 1 ≤ r → 2*r < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
        r*exp ((log ((Nat.card G:ℝ)/(ball A r).card) / d)^(1/α))
  generators : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
        (d⁻¹ * log ((Nat.card G:ℝ)/A.card))^(1/α)

theorem generator_ratio [Finite G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (big : 2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    between A 1 R ≤ log ((Nat.card G:ℝ)/A.card) := by
  classical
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
  exact (ratio_ceiling A 1 R).trans size

theorem ordinary [Finite G] (est : Estimates.{u} α d) (ab : α ≤ β)
    (pos : 0 < m) (b : Bound G m) : Ordinary G α (adjusted β d m) := by
  have dp : 0 < adjusted β d m := adjust_pos est.positive pos
  have rel : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
      ∀ {r R : ℝ}, 1 ≤ r → 2*r < R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
        adjusted β d m*(height (R/r))^α < between A r R := by
    intro A top r R hr hR endpt
    have p : 0 < R/r := div_pos (by linarith) (by linarith)
    exact (adjust_cost est.positive est.exponent ab pos p).trans_lt
      (relative est.early pos b A top hr hR endpt)
  refine ⟨rel,?_,?_,?_⟩
  · intro A top R hr endpt
    exact (adjust_cost est.positive est.exponent ab pos (zero_lt_one.trans_le hr)).trans_lt
      (absolute est.early est.small pos b A top hr endpt)
  · intro A top r hr big
    let Δ : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
    have rp := zero_lt_one.trans_le hr
    have p : 0 < Δ/r := div_pos (by unfold Δ; linarith) rp
    have l := (rel A top hr big le_rfl).trans_le (ratio_ceiling A r Δ)
    have t := invert dp est.exponent p l
    rw [mul_comm]
    exact (div_lt_iff₀ rp).mp t
  intro A top big
  let Δ : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have p : 0 < Δ := by unfold Δ; linarith
  have h := (rel A top (r := 1) le_rfl (by simpa using big) le_rfl).trans_le
    (generator_ratio A top big)
  rw [div_one] at h
  have f := invert dp est.exponent p h
  rw [div_eq_inv_mul _ (adjusted β d m)] at f
  exact (log_lt_iff_lt_exp p).mpr f

end Growth.SubnormalBound
end

/- The obstruction from unbounded cyclic groups. -/
@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {m n L w D : ℕ} {α β c d R T t q r : ℝ}

variable {P : Family.{u}}

/-- A subpower estimate for some exponent greater than one, using only
the order of the group. -/
def DiameterSaving (P : Family.{u}) : Prop :=
  ∃ (α c : ℝ), 1 < α ∧ 0 < c ∧
    ∀ {G : Type u} [Group G] [Finite G], P G →
      ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
        2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
          log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
            (log (Nat.card G:ℝ) / c)^(1/α)

theorem size_bound {X Y C : ℝ} (p : 1 ≤ X) (l : X ≤ 2*Y+1)
    (s : Y ≤ max C (X^((1:ℝ)/2))) : X ≤ max (2*C+1) 9 := by
  rw [← Real.sqrt_eq_rpow] at s
  rcases le_max_iff.mp s with h | h
  · exact le_max_of_le_left (by linarith)
  apply le_max_of_le_right
  have eq := Real.sq_sqrt (by linarith : 0 ≤ X)
  by_contra! gt
  have big : 3 < √X := by
    nlinarith only [gt,eq,Real.sqrt_nonneg X]
  nlinarith only [l,h,eq,big]

theorem necessary (s : DiameterSaving P) : ∃ m : ℕ, 0 < m ∧ CyclicOrders P m := by
  obtain ⟨α,c,ha,hc,h⟩ := s
  obtain ⟨C,_,v⟩ := subpower_bound ha hc (by norm_num : (0:ℝ) < 1/2)
  refine ⟨⌈max (2*C+1) (9:ℝ)⌉₊,Nat.ceil_pos.mpr ((by norm_num : (0:ℝ) < 9).trans_le (le_max_right _ _)),?_⟩
  intro G _ _ cyc mem
  obtain ⟨g,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  have top : Subgroup.closure (({g}:Finset G):Set G) = ⊤ := by
    rwa [coe_singleton,← Subgroup.zpowers_eq_closure]
  let Δ : ℝ := (SimpleGraph.mulCayley ({g}:Set G)).diam
  have p : (1:ℝ) ≤ Nat.card G := by exact_mod_cast (Nat.card_pos (α := G))
  have size : (Nat.card G:ℝ) ≤ 2*Δ+1 := by
    unfold Δ
    exact_mod_cast cyclic_size gen
  have bd : Δ ≤ max 2 (exp ((log (Nat.card G:ℝ) / c)^(1/α))) := by
    rcases le_or_gt Δ 2 with sm | big
    · exact le_max_of_le_left sm
    have e := h mem {g} top
    rw [coe_singleton] at e
    exact le_max_of_le_right ((log_le_iff_le_exp (by linarith : 0 < Δ)).mp (e big))
  apply (Nat.cast_le (α := ℝ)).mp
  exact (size_bound p size (bd.trans (v _ p))).trans (Nat.le_ceil _)

end Growth.SubnormalBound
end

/- Sharp family criterion under normal subgroups and quotients. -/
@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {m n L w D : ℕ} {α β c d R T t q r : ℝ}

variable {P : Family.{u}}

/-- The usual, unscaled statements simultaneously on every compact upper
range of exponents below four. -/
def FullRange (P : Family.{u}) : Prop :=
  ∀ β : ℝ, 0 < β → β < 4 →
    ∃ c > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β →
      ∀ {G : Type u} [Group G] [Finite G], P G → Ordinary G α c

theorem sufficient
    (input : ∀ β : ℝ, 0 < β → β < 4 →
       ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{u} α d)
    (b : ∃ m : ℕ, 0 < m ∧ UniformBound P m) : FullRange P := by
  obtain ⟨m,pos,uni⟩ := b
  intro β hp up
  obtain ⟨d,dp,w⟩ := input β hp up
  refine ⟨adjusted β d m,adjust_pos dp pos,?_⟩
  intro α ap ab G _ _ h
  exact ordinary (w α ap ab) ab pos (uni h)

theorem one_saving (h : FullRange P) : DiameterSaving P := by
  obtain ⟨d,dp,e⟩ := h 2 (by norm_num) (by norm_num)
  refine ⟨2,d,by norm_num,dp,?_⟩
  intro G _ _ mem A top big
  let Δ : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have p : 0 < Δ := by unfold Δ; linarith
  have l := (e 2 (by norm_num) le_rfl mem).absolute A top
    (by linarith : 1 ≤ Δ) le_rfl
  have v := invert dp (by norm_num : (0:ℝ) < 2) p (l.trans_le (ball_le_order A Δ))
  exact ((log_lt_iff_lt_exp p).mpr v).le

/-- It suffices to know the diameter bound with *any one* exponent above one. -/
theorem criterion (cl : Closed P)
    (input : ∀ β : ℝ, 0 < β → β < 4 →
       ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{u} α d) :
    ((∃ m : ℕ, 0 < m ∧ CyclicOrders P m) ↔ ∃ m : ℕ, 0 < m ∧ UniformBound P m) ∧
    ((∃ m : ℕ, 0 < m ∧ UniformBound P m) ↔ FullRange P) ∧
    (FullRange P ↔ DiameterSaving P) := by
  have e : (∃ m : ℕ, 0 < m ∧ CyclicOrders P m) ↔ ∃ m : ℕ, 0 < m ∧ UniformBound P m :=
    exists_congr fun _ => and_congr_right fun _ => cyclic_iff cl
  have v : DiameterSaving P → ∃ m : ℕ, 0 < m ∧ UniformBound P m :=
    fun h => e.mp (necessary h)
  exact ⟨e,⟨sufficient input,fun h => v (one_saving h)⟩,
    ⟨one_saving,fun h => sufficient input (v h)⟩⟩

end Growth.SubnormalBound
end

/- The subnormal parameter under extensions, quotients and subnormal subgroups. -/
@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Subgroup

universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F]
  {m n : ℕ} {K N : Subgroup G}

/-- The parameter cannot increase when passing to a subnormal subgroup. -/
theorem restrict (b : Bound G m) (s : K.IsSubnormal) : Bound K m := by
  intro H sub x hx
  obtain ⟨p,hp,le,mem⟩ := b _ (sub.trans' s) _ (mem_map_of_mem _ hx)
  rw [← map_commutator] at mem
  obtain ⟨y,my,eq⟩ := mem_map.mp mem
  have e : y = x^p := Subtype.ext eq
  exact ⟨p,hp,le,e ▸ my⟩

/-- The parameter cannot increase under a homomorphic image. -/
theorem descend (b : Bound G m) {f : G →* F} (sf : Function.Surjective f) :
    Bound F m := by
  intro K sub x hx
  obtain ⟨y,rfl⟩ := sf x
  obtain ⟨p,hp,le,mem⟩ := b _ (sub.comap f) y hx
  have h := mem_map_of_mem f mem
  rw [map_pow,map_commutator,map_comap_eq_self_of_surjective sf] at h
  exact ⟨p,hp,le,h⟩

theorem bound_inside (b : Bound N m) (s : K.IsSubnormal) {x : G} (h : x ∈ K)
    (hn : x ∈ N) : ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p ∈ ⁅K,K⁆ := by
  obtain ⟨p,hp,le,mem⟩ := b _ (s.subgroupOf (K := N)) ⟨x,hn⟩ h
  have v := mem_map_of_mem N.subtype mem
  rw [map_pow,map_commutator,subgroupOf_map_subtype] at v
  exact ⟨p,hp,le,commutator_mono inf_le_left inf_le_left v⟩

theorem derived_iff {x : K} : (x:G) ∈ ⁅K,K⁆ ↔ Group.Abelianization.of x = 1 := by
  rw [← K.map_subtype_commutator,← MonoidHom.mem_ker,Group.Abelianization.ker_of]
  constructor
  · intro m
    obtain ⟨y,my,eq⟩ := mem_map.mp m
    exact (show y = x from Subtype.ext eq) ▸ my
  exact mem_map_of_mem K.subtype

/-- A multiplicative bound for an arbitrary extension, with no splitting
or faithfulness hypothesis. -/
theorem extend {f : G →* F} (sf : Function.Surjective f)
    (b : Bound f.ker m) (a : Bound F n) : Bound G (m*n) := by
  intro K sub x hx
  obtain ⟨p,hp,le,mem⟩ := a _ (IsSubnormal.map sf sub) _ (mem_map_of_mem f hx)
  rw [← map_commutator] at mem
  obtain ⟨y,my,eq⟩ := mem_map.mp mem
  have hy := K.commutator_le_self my
  have ker : y⁻¹*x^p ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,eq,inv_mul_cancel]
  obtain ⟨q,hq,le',v⟩ := bound_inside b sub (K.mul_mem (K.inv_mem hy) (K.pow_mem hx p)) ker
  refine ⟨p*q,Nat.mul_pos hp hq,(Nat.mul_le_mul le le').trans (Nat.mul_comm _ _).le,?_⟩
  let X : K := ⟨x,hx⟩
  let Y : K := ⟨y,hy⟩
  have vy := (derived_iff (x := Y)).mp my
  have z := (derived_iff (x := (Y⁻¹*X^p)^q)).mp v
  rw [map_pow,map_mul,map_inv,vy,inv_one,one_mul,← map_pow,← pow_mul] at z
  exact (derived_iff (x := X^(p*q))).mpr z

theorem quotient_extension [N.Normal] (b : Bound N m) (a : Bound (G ⧸ N) n) :
    Bound G (m*n) := by
  refine extend (QuotientGroup.mk'_surjective N) ?_ a
  rwa [QuotientGroup.ker_mk']

end Growth.SubnormalBound
end

/- The uniform variable exponent and the subnormal scale.
   The scalar threshold and diagonal selection adapt Growth.Uniform
   from PowerGap.UniformBelow. -/
@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {m n L w D : ℕ} {α β c d R T t q r : ℝ}

structure OnTail (α T : ℝ) : Prop where
  threshold : 2 < T
  relative : ∀ {G : Type u} [Group G] {m : ℕ}, 0 < m → Bound G m →
    ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
      ∀ {r R : ℝ}, 1 ≤ r → T ≤ R/r/m → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
        (log (R/r/m))^α < between A r R
  absolute : ∀ {G : Type u} [Group G] {m : ℕ}, 0 < m → Bound G m →
    ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
      ∀ {R : ℝ}, T ≤ R/m → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
        (log (R/m))^α < log ((ball A R).card:ℝ)

theorem cost_eventually {c α β : ℝ} (cp : 0 < c) (gap : β < α) :
    ∃ t : ℝ, ∀ x : ℝ, t ≤ x → (log x)^β ≤ c * (log x)^α := by
  have dp := sub_pos.mpr gap
  refine ⟨exp ((1/c)^(1/(α-β))),?_⟩
  intro x h
  have p := log_le_log (exp_pos _) h
  rw [log_exp] at p
  have pos : 0 < log x := lt_of_lt_of_le (by positivity) p
  have z := rpow_le_rpow (by positivity) p dp.le
  rw [← rpow_mul (by positivity : (0:ℝ) ≤ 1/c),one_div (α-β),inv_mul_cancel₀ dp.ne',rpow_one] at z
  rw [show α = α-β+β by ring, rpow_add pos,← mul_assoc]
  exact le_mul_of_one_le_left (rpow_nonneg pos.le _)
    (by rw [mul_comm];exact (div_le_iff₀ cp).mp z)

theorem on_tail (input : ∀ β : ℝ, 0 < β → β < 4 →
       ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{u} α d)
    {δ : ℝ} (ep : 0 < δ) (es : δ ≤ 1) : ∃ T, OnTail.{u} (4-δ) T := by
  let γ := 4 - δ/2
  have p : 0 < γ := by unfold γ; linarith
  obtain ⟨d,dp,g⟩ := input γ p (by unfold γ; linarith)
  have e := g γ p le_rfl
  obtain ⟨u,w⟩ := cost_eventually dp (show 4-δ < γ by unfold γ; linarith)
  have sm {t : ℝ} (l : max 3 u ≤ t) : (log t)^(4-δ) ≤ d*(height t)^γ := by
    have ml := (le_max_left _ _).trans l
    exact (w t ((le_max_right _ _).trans l)).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (log_nonneg (by linarith : 1 ≤ t)) (le_max_right _ _) p.le) dp.le)
  have up {m : ℕ} {t : ℝ} (pos : 0 < m) (l : max 3 u ≤ t/m) : 2 < t := by
    have pm : (1:ℝ) ≤ m := by exact_mod_cast pos
    have z := (le_div_iff₀ (zero_lt_one.trans_le pm)).mp ((le_max_left _ _).trans l)
    linarith
  refine ⟨max 3 u,(by norm_num : (2:ℝ) < 3).trans_le (le_max_left _ _),?_,?_⟩
  · intro G _ m pos b A top r R hr l endpt
    exact (sm l).trans_lt (relative e.early pos b A top hr
      ((lt_div_iff₀ (zero_lt_one.trans_le hr)).mp (up pos l)) endpt)
  intro G _ m pos b A top R l endpt
  exact (sm l).trans_lt (absolute e.early e.small pos b A top
    ((by norm_num : (1:ℝ) < 2).trans (up pos l)).le endpt)

/-- A single nonincreasing loss works for every m, set of generators and pair
of radii. Its argument is the radius ratio after the correction by m. -/
structure Rate (ε : ℝ → ℝ) (T : ℝ) : Prop where
  threshold : 2 < T
  positive : ∀ x, 0 < ε x
  small : ∀ x, ε x ≤ 1
  decreasing : Antitone ε
  vanishing : ∀ δ : ℝ, 0 < δ → ∃ y, ∀ x ≥ y, ε x < δ
  bound : ∀ x ≥ T, ∃ s ≤ x, OnTail.{u} (4-ε x) s

theorem shared_rate (input : ∀ β : ℝ, 0 < β → β < 4 →
       ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{u} α d) :
    ∃ (ε : ℝ → ℝ) (T : ℝ), Rate.{u} ε T := by
  classical
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0 < d n := by unfold d; positivity
  have anti : Antitone d := by
    intro m n h
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _)
  have gives (n : ℕ) := on_tail.{u} input (pos n) ((anti (Nat.zero_le _)).trans (by norm_num [d]))
  let s (n : ℕ) := Classical.choose (gives n)
  have hs (n : ℕ) : OnTail.{u} (4-d n) (s n) := Classical.choose_spec (gives n)
  let P (x : ℝ) (n : ℕ) := s n ≤ x
  let k (x : ℝ) := Nat.findGreatest (P x) ⌊x⌋₊
  have km : Monotone k := by
    intro x y h
    exact Nat.findGreatest_mono (P:=P x) (Q:=P y) (fun _ t => le_trans t h) (Nat.floor_mono h)
  refine ⟨fun x => d (k x),s 0,(hs 0).threshold,fun x => pos (k x),?_,?_,?_,?_⟩
  · intro x
    exact (anti (Nat.zero_le _)).trans (by norm_num [d])
  · intro x y h
    exact anti (km h)
  · intro δ hp
    obtain ⟨n,hi⟩ := exists_nat_gt (1/δ)
    have hi' := (div_lt_iff₀ hp).mp hi
    have dn : d n < δ := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by
      linarith only [hi',hp])
    refine ⟨max (n:ℝ) (s n),?_⟩
    intro x hx
    have nx : n ≤ ⌊x⌋₊ := Nat.le_floor ((le_max_left _ _).trans hx)
    exact (anti (Nat.le_findGreatest (P:=P x) nx ((le_max_right _ _).trans hx))).trans_lt dn
  intro x e
  have ok : P x (k x) := Nat.findGreatest_spec (P:=P x) (Nat.zero_le _) e
  exact ⟨_,ok,hs (k x)⟩


end Growth.SubnormalBound
end

/- Uniform diameter bound on the corrected scale m.
   The scalar conversion adapts PowerGap.UniformIndex. -/
@[expose] public noncomputable section
namespace Growth.SubnormalBound
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {m n L w D : ℕ} {α β c d R T t q r : ℝ}

set_option maxHeartbeats 500000

def lowerRadius (y : ℝ) : ℝ := exp ((max 1 y)^(1/4:ℝ))

theorem radius_mono : Monotone lowerRadius := by
  intro x y e
  exact exp_le_exp.mpr (rpow_le_rpow (by positivity)
    (max_le_max le_rfl e) (by norm_num))

theorem radius_reaches (z : ℝ) : ∃ x, z ≤ lowerRadius x := by
  let b := max 1 z
  have h : 1 ≤ b := le_max_left _ _
  have l := log_nonneg h
  refine ⟨(log b)^(4:ℝ), (le_max_right (1:ℝ) z).trans ?_⟩
  change b ≤ _
  refine (exp_log (show 0 < b by linarith only [h])).symm.le.trans (exp_le_exp.mpr ?_)
  have a := rpow_le_rpow (rpow_nonneg l 4) (le_max_right (1:ℝ) ((log b)^(4:ℝ)))
    (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← rpow_mul l,show (4:ℝ)*(1/4) = 1 by norm_num,rpow_one] at a
  exact a

theorem inverse_cost {x : ℝ} (h : x ≤ 1) (p : 0 ≤ x) :
    1/(4-x) ≤ 1/4+x/12 := by
  rw [div_le_iff₀ (by linarith : 0 < 4-x)]
  nlinarith only [mul_nonneg p (sub_nonneg.mpr h)]

structure IndexRate (ρ : ℝ → ℝ) (Y : ℝ) : Prop where
  threshold : 1 ≤ Y
  positive : ∀ y, 0 < ρ y
  small : ∀ y, ρ y ≤ 1/12
  decreasing : Antitone ρ
  vanishing : ∀ δ : ℝ, 0 < δ → ∃ x, ∀ y ≥ x, ρ y < δ
  bound : ∀ {G : Type u} [Group G] {m : ℕ}, 0 < m → Bound G m →
    ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
      ∀ {r y : ℝ}, 1 ≤ r → Y ≤ y →
        (2*r < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
          between A r ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤ y) →
        ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) < m*r*exp (y^(1/4+ρ y))

theorem inverse_rate {ε : ℝ → ℝ} (s : Rate.{u} ε T) :
    ∃ Y, IndexRate.{u} (fun y => ε (lowerRadius y)/12) Y := by
  obtain ⟨x,h⟩ := radius_reaches T
  refine ⟨max 1 x,le_max_left _ _,fun y => div_pos (s.positive _) (by norm_num),
    fun _ => div_le_div_of_nonneg_right (s.small _) (by norm_num),?_,?_,?_⟩
  · intro a b ab
    exact div_le_div_of_nonneg_right (s.decreasing (radius_mono ab)) (by norm_num)
  · intro δ p
    obtain ⟨z,w⟩ := s.vanishing (δ*12) (by positivity)
    obtain ⟨v,l⟩ := radius_reaches z
    exact ⟨v,fun y le => (div_lt_iff₀ (by norm_num : (0:ℝ) < 12)).mpr
      (w _ (l.trans (radius_mono le)))⟩
  intro G _ m pos b A top r y hr hy upper
  let Δ : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have rp := zero_lt_one.trans_le hr
  have pm : (1:ℝ) ≤ m := by exact_mod_cast pos
  have mp := zero_lt_one.trans_le pm
  have one := (le_max_left _ _).trans hy
  have reached := h.trans (radius_mono ((le_max_right _ _).trans hy))
  rw [mul_comm ((m:ℝ)*r),← mul_assoc,← div_lt_iff₀ rp,← div_lt_iff₀ mp]
  by_cases e : Δ/r/m < lowerRadius y
  · refine e.trans_le ?_
    unfold lowerRadius
    rw [max_eq_right one]
    exact exp_le_exp.mpr (rpow_le_rpow_of_exponent_le one
      (le_add_of_nonneg_right (div_nonneg (s.positive _).le (by norm_num))))
  have d := le_of_not_gt e
  have low := s.threshold.trans_le (reached.trans d)
  have big : 2*r < Δ := by
    have u := (lt_div_iff₀ mp).mp low
    apply (lt_div_iff₀ rp).mp
    linarith
  have dp : 0 < Δ/r/m := by linarith
  have hp : 0 < 4-ε (lowerRadius y) := by linarith only [s.small (lowerRadius y)]
  obtain ⟨t,ht,v⟩ := s.bound _ reached
  have z := log_nonneg (show 1 ≤ Δ/r/m from by linarith)
  have u := rpow_lt_rpow (rpow_nonneg z _)
    ((v.relative pos b A top hr (ht.trans d) le_rfl).trans_le (upper big))
    (by positivity : 0 < 1/(4-ε (lowerRadius y)))
  rw [← rpow_mul z,mul_one_div_cancel hp.ne',rpow_one] at u
  apply (log_lt_iff_lt_exp dp).mp
  exact u.trans_le (rpow_le_rpow_of_exponent_le one
    (inverse_cost (s.small (lowerRadius y)) (s.positive (lowerRadius y)).le))

theorem index_rate (input : ∀ β : ℝ, 0 < β → β < 4 →
       ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{u} α d) :
    ∃ (ρ : ℝ → ℝ) (Y : ℝ), IndexRate.{u} ρ Y := by
  obtain ⟨ε,_,s⟩ := shared_rate input
  exact ⟨_,inverse_rate s⟩

variable {ρ : ℝ → ℝ} {Y y : ℝ}

theorem marked_index [Finite G] (s : IndexRate.{u} ρ Y) (pos : 0 < m) (b : Bound G m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (hy : Y ≤ y) (upper : log ((Nat.card G:ℝ)/(ball A r).card) ≤ y) :
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) < m*r*exp (y^(1/4+ρ y)) :=
  s.bound pos b A top hr hy (fun _ => (ratio_ceiling A r _).trans upper)

theorem generator_index [Finite G] (s : IndexRate.{u} ρ Y) (pos : 0 < m) (b : Bound G m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hy : Y ≤ y) (upper : log ((Nat.card G:ℝ)/A.card) ≤ y) :
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) < m*exp (y^(1/4+ρ y)) := by
  simpa only [mul_one] using s.bound pos b A top (r:=1) le_rfl hy
    (fun big => (generator_ratio A top (by simpa using big)).trans upper)

end Growth.SubnormalBound
end
