/- The connectivity inequality for Cayley graphs and sharp tests at a single radius.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiniteQuotients
public import PowerGap.Metric
public import Mathlib.Data.Finset.Powerset

/- Sharp cyclic obstructions to a single-radius improvement. -/
@[expose] public noncomputable section
namespace Growth.CycleTest
open Growth.KernelGrowth Growth.SubnormalBound
open BGT.Gap.Power BGT.Gap.Power.Ratio Real Finset
open scoped Pointwise Classical
universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F] {g : F}
  {P : Family.{u}} {k : ℕ} {f : G →* F}

theorem three (gen : Subgroup.zpowers g = ⊤) (big : 3 ≤ Nat.card F) :
    (marking ({g}:Finset F)).card = 3 := by
  have ne : g ≠ 1 := by
    intro eq
    rw [← orderOf_eq_card_of_zpowers_eq_top gen,eq,orderOf_one] at big
    omega
  have diff : g ≠ g⁻¹ := by
    intro eq
    have pow : g^2 = 1 := by rw [sq]; exact (congrArg (g * ·) eq).trans (mul_inv_cancel g)
    have small := orderOf_le_of_pow_eq_one zero_lt_two pow
    rw [orderOf_eq_card_of_zpowers_eq_top gen] at small
    omega
  have eq : marking ({g}:Finset F) = {1,g,g⁻¹} := by
    ext x
    simp [marking]
  rw [eq,card_insert_of_notMem (by simp [ne.symm,ne]),card_insert_of_notMem (by simp [diff]),card_singleton]

theorem cycle_volume (g : F) (k : ℕ) :
    (ball ({g}:Finset F) k).card ≤ 2*k+1 := by
  let I := Finset.Icc (-(k:ℤ)) (k:ℤ)
  have sub : ball ({g}:Finset F) k ⊆ I.image (fun j => g^j) := by
    intro x hx
    obtain ⟨p,le⟩ := walk_of_ball ({g}:Finset F) 1 x (by rwa [inv_one,one_mul])
    rw [Nat.floor_natCast] at le
    have aux : ∃ q : (SimpleGraph.mulCayley ({g}:Set F)).Walk 1 x, q.length ≤ k := by
      rw [← coe_singleton]
      exact ⟨p,le⟩
    obtain ⟨q,lq⟩ := aux
    obtain ⟨j,a,b,e⟩ := power_along_path q
    rw [inv_one,one_mul] at e
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,e⟩
  apply ((card_le_card sub).trans card_image_le).trans
  unfold I
  rw [Int.card_Icc]
  omega

theorem log_compare {u v w : ℕ} (up : 0 < u) (vp : 0 < v) (wp : 0 < w)
    (h : log ((u:ℝ)/v) ≤ log ((w:ℝ)/3)) : 3*u ≤ w*v := by
  have a := (Real.log_le_log_iff (by positivity : 0 < (u:ℝ)/v) (by positivity : 0 < (w:ℝ)/3)).mp h
  have b := (div_le_div_iff₀ (by positivity : 0 < (v:ℝ)) (by norm_num : (0:ℝ) < 3)).mp a
  rw [mul_comm (u:ℝ)] at b
  exact_mod_cast b

theorem witness [Finite G] [Finite F] (sf : Function.Surjective f)
    (cyc : IsCyclic F) (big : 3 ≤ Nat.card F) :
    ∃ T : Finset G, Subgroup.closure (T:Set G) = ⊤ ∧ marking T = T ∧
      Nat.card F ≤ 2*(SimpleGraph.mulCayley (T:Set G)).diam+1 ∧
      3*Nat.card G ≤ Nat.card F*T.card ∧
      ∀ k : ℕ, 3*(ball T k).card ≤ (2*k+1)*T.card := by
  let _ := Fintype.ofFinite G
  obtain ⟨g,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  have top : Subgroup.closure (({g}:Finset F):Set F) = ⊤ := by
    rwa [coe_singleton,← Subgroup.zpowers_eq_closure]
  obtain ⟨T,th,fixed,mem,im⟩ := full_lift sf _ top
  let D := (SimpleGraph.mulCayley (T:Set G)).diam
  have all : ∀ x, x ∈ ball T D := at_diameter T th
  have count : (ball T D).card = Nat.card G := by
    rw [eq_univ_of_forall all,card_univ,Nat.card_eq_fintype_card]
  have tp : 0 < T.card := by rw [← fixed]; exact card_pos.mpr ⟨1,mark_unit T⟩
  have b (q : ℝ) : 3*(ball T q).card ≤ (ball ({g}:Finset F) q).card*T.card := by
    have ratio := lifted_ratio sf fixed mem im q
    rw [logRatio,logRatio,fixed,three gen big] at ratio
    push_cast at ratio
    exact log_compare (Nat.cast_pos.mp (ball_pos _ _)) tp (Nat.cast_pos.mp (ball_pos _ _)) ratio
  refine ⟨T,th,fixed,?_,?_,fun k => (b k).trans (Nat.mul_le_mul_right _ (cycle_volume _ _))⟩
  · have le := diam_of_cover ({g}:Finset F) (Nat.cast_nonneg D : 0 ≤ (D:ℝ)) (fun y => by
      obtain ⟨x,rfl⟩ := sf y
      rw [← im]
      exact mem_image_of_mem _ (all x))
    rw [coe_singleton] at le
    have d : (SimpleGraph.mulCayley ({g}:Set F)).diam ≤ D := Nat.cast_le.mp le
    exact (cyclic_size gen).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 d) 1)
  have h := b D
  rw [count] at h
  let _ := Fintype.ofFinite F
  have v : (ball ({g}:Finset F) D).card ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact card_le_univ _
  exact h.trans (Nat.mul_le_mul_right _ v)

def Radius (P : Family.{u}) (k : ℕ) : Prop :=
  ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
    k < (SimpleGraph.mulCayley (A:Set G)).diam →
      (2*k+1)*(ball A 1).card < 3*(ball A k).card

theorem first_ball (A : Finset G) : ball A 1 = marking A := by
  classical
  simp [ball]

theorem uniform (cl : Inherited P) (hk : 2 ≤ k) (h : Radius P k) :
    UniformBound P (2*k+1) := by
  intro G _ _ mem
  apply of_cyclicBound
  intro K sub F _ cyc f sf
  have : Finite F := Finite.of_surjective _ sf
  by_contra! lt
  obtain ⟨T,th,fix,le,_,b⟩ := witness sf cyc (by omega)
  have x := h (cl mem K sub) T th (by omega)
  have e : ball T 1 = T := (first_ball T).trans fix
  rw [e] at x
  exact x.not_ge (b k)

def Saving (P : Family.{u}) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ C < 3/2 ∧ 2 ≤ D ∧
  ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
    D ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) * (A.card:ℝ) ≤ C*(Nat.card G:ℝ)

theorem save_bound {C D X Y N M : ℝ} (xp : 0 ≤ X) (small : C < 3/2) (np : 0 < N)
    (diam : X ≤ 2*Y+1) (size : 3*N ≤ X*M) (yp : 0 ≤ Y)
    (h : D ≤ Y → Y*M ≤ C*N) :
    X ≤ max (2*D+1) (3/(3-2*C)) := by
  rcases lt_or_ge Y D with low|big
  · exact le_max_of_le_left (by linarith)
  apply le_max_of_le_right
  have yn := mul_le_mul_of_nonneg_left size yp
  have xv := mul_le_mul_of_nonneg_left (h big) xp
  have a : 3*Y ≤ X*C := by
    apply le_of_mul_le_mul_right _ np
    linarith only [yn,xv]
  apply (le_div_iff₀ (by linarith : 0 < 3-2*C)).mpr
  linarith only [diam,a]

theorem from_saving (cl : Inherited P) (h : Saving P) :
    ∃ m : ℕ, 0 < m ∧ UniformBound P m := by
  obtain ⟨C,D,_,small,dp,b⟩ := h
  let U := max (2*D+1) (3/(3-2*C))
  have low : 3 ≤ U := (show 3 ≤ 2*D+1 by linarith).trans (le_max_left _ _)
  refine ⟨⌈U⌉₊,Nat.ceil_pos.mpr (by linarith),?_⟩
  intro G _ _ mem
  apply of_cyclicBound
  intro K sub F _ cyc f sf
  have : Finite F := Finite.of_surjective _ sf
  apply (Nat.cast_le (α:=ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil U)
  rcases le_or_gt 3 (Nat.card F) with big|lt
  · obtain ⟨T,th,_,diam,size,_⟩ := witness sf cyc big
    exact save_bound (Y:=(SimpleGraph.mulCayley (T:Set K)).diam) (M:=T.card) (N:=Nat.card K)
      (Nat.cast_nonneg _) small (Nat.cast_pos.mpr Nat.card_pos) (by exact_mod_cast diam)
      (by exact_mod_cast size) (Nat.cast_nonneg _) (b (cl mem K sub) T th)
  exact (show (Nat.card F:ℝ) ≤ 3 by exact_mod_cast lt.le).trans low

theorem exists_radius (h : FullRange P) : ∃ k : ℕ, 2 ≤ k ∧ Radius P k := by
  obtain ⟨d,dp,f⟩ := h 2 (by norm_num) (by norm_num)
  obtain ⟨C,_,bound⟩ := subpower_bound (by norm_num : (1:ℝ) < 2) dp (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨k,lt⟩ := exists_nat_gt (max C 2)
  have big := lt_of_le_of_lt (le_max_right _ _) lt
  have p : (1:ℝ) ≤ k := by linarith
  have q := zero_lt_one.trans_le p
  refine ⟨k,by exact_mod_cast big.le,?_⟩
  intro G _ _ mem A top diam
  have gr := (f 2 (by norm_num) le_rfl mem).relative A top
    (le_refl (1:ℝ)) (by linarith : (2:ℝ)*1 < k) (Nat.cast_le.mpr diam.le)
  rw [div_one] at gr
  by_contra! fail
  have v : (ball A k).card ≤ k*(ball A 1).card := by
    have z : 2*k+1 ≤ 3*k := by
      have a : 2 < k := by exact_mod_cast big
      omega
    have r := fail.trans (Nat.mul_le_mul_right _ z)
    rw [mul_assoc 3 k] at r
    exact Nat.le_of_mul_le_mul_left r (by decide)
  have cap : between A 1 k ≤ log k := by
    apply log_le_log (div_pos (ball_pos _ _) (ball_pos _ _))
    exact (div_le_iff₀ (ball_pos A 1)).mpr (by exact_mod_cast v)
  have viol := (invert dp (by norm_num : (0:ℝ) < 2) q (gr.trans_le cap)).trans_le
    ((le_max_right _ _).trans (bound _ p))
  rw [← Real.sqrt_eq_rpow] at viol
  have rt : √(k:ℝ) ≤ k := by nlinarith only [p,Real.sq_sqrt q.le,Real.sqrt_nonneg (k:ℝ)]
  exact viol.not_ge (max_le ((le_max_left _ _).trans lt.le) rt)

theorem saving (h : FullRange P) : Saving P := by
  obtain ⟨d,dp,f⟩ := h 2 (by norm_num) (by norm_num)
  obtain ⟨C,_,bound⟩ := subpower_bound (by norm_num : (1:ℝ) < 2) dp (by norm_num : (0:ℝ) < 1/2)
  refine ⟨1,max C 2+1,by norm_num,by norm_num,by linarith [le_max_right C 2],?_⟩
  intro G _ _ mem A top huge
  let D : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have large : max C 2 < D := by unfold D; linarith
  have big := lt_of_le_of_lt (le_max_right _ _) large
  have e := (f 2 (by norm_num) le_rfl mem).generators A top big
  let _ := Fintype.ofFinite G
  by_cases ap : 0 < (A.card:ℝ)
  · have p : 1 ≤ (Nat.card G:ℝ)/A.card := by
      rw [one_le_div ap,Nat.card_eq_fintype_card]
      exact Nat.cast_le.mpr (card_le_univ _)
    rw [← div_eq_inv_mul] at e
    have l : D < max C (((Nat.card G:ℝ)/A.card)^((1:ℝ)/2)) :=
      ((log_lt_iff_lt_exp (by linarith : 0 < D)).mp e).trans_le
        ((le_max_right _ _).trans (bound _ p))
    have a := (lt_max_iff.mp l).resolve_left (not_lt.mpr ((le_max_left _ _).trans large.le))
    rw [← Real.sqrt_eq_rpow] at a
    have s : √((Nat.card G:ℝ)/A.card) ≤ (Nat.card G:ℝ)/A.card := by
      nlinarith only [p,Real.sq_sqrt (zero_le_one.trans p)]
    rw [one_mul]
    exact (le_div_iff₀ ap).mp (a.le.trans s)
  have z := le_antisymm (not_lt.mp ap) (Nat.cast_nonneg _)
  rw [z,mul_zero]
  positivity

theorem criterion (cl : Inherited P)
    (input : ∀ β : ℝ, 0 < β → β < 4 →
       ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{u} α d) :
    (FullRange P ↔ ∃ k : ℕ, 2 ≤ k ∧ Radius P k) ∧ (FullRange P ↔ Saving P) := by
  refine ⟨⟨exists_radius,?_⟩,⟨saving,fun s => sufficient input (from_saving cl s)⟩⟩
  rintro ⟨k,hk,h⟩
  exact sufficient input ⟨2*k+1,by positivity,uniform cl hk h⟩

end Growth.CycleTest
end

/- Cayley version of the connectivity bound of Watkins and Mader.
   Minimize the external boundary and then the number of vertices. -/
@[expose] public noncomputable section
namespace Growth.CayleyBoundary
open Finset
open scoped Pointwise
universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
  {S X H K : Finset G}

def Live (S X : Finset G) : Prop := X.Nonempty ∧ (X*S).card < Fintype.card G

structure Atom (S H : Finset G) : Prop where
  live : Live S H
  small : ∀ X : Finset G, Live S X → (H*S).card + X.card ≤ (X*S).card + H.card
  tiny : ∀ X : Finset G, Live S X → (X*S).card + H.card ≤ (H*S).card + X.card → H.card ≤ X.card

omit [Fintype G] in
theorem grows (one : (1:G) ∈ S) (X : Finset G) : X.card ≤ (X*S).card :=
  card_le_card (fun _ h => by simpa using mul_mem_mul h one)

theorem minimize (one : (1:G) ∈ S) (live : Live S X) : ∃ H, Atom S H := by
  classical
  let C := (univ : Finset (Finset G)).filter (Live S)
  have mem (Y : Finset G) : Y ∈ C ↔ Live S Y := by simp [C]
  let f (Y : Finset G) := (Y*S).card - Y.card
  obtain ⟨L,ml,best⟩ := C.exists_min_image f ⟨X,(mem _).mpr live⟩
  let D := C.filter (fun Y => f Y ≤ f L)
  obtain ⟨H,mh,tiny⟩ := D.exists_min_image card ⟨L,mem_filter.mpr ⟨ml,le_rfl⟩⟩
  obtain ⟨lh,fe⟩ := mem_filter.mp mh
  refine ⟨H,(mem _).mp lh,?_,?_⟩
  · intro Y ly
    have le := fe.trans (best Y ((mem _).mpr ly))
    have p := grows one H
    have q := grows one Y
    unfold f at le
    omega
  intro Y ly le
  apply tiny
  refine mem_filter.mpr ⟨(mem _).mpr ly,le_trans ?_ fe⟩
  unfold f
  omega

theorem move (b : Atom S H) (g : G) : Atom S ({g}*H) := by
  have l := b.live
  have q : Live S ({g}*H) := by
    refine ⟨card_pos.mp (by rw [card_singleton_mul]; exact card_pos.mpr l.1),?_⟩
    rw [mul_assoc,card_singleton_mul]
    exact l.2
  refine ⟨q,?_,?_⟩
  · intro X x
    rw [mul_assoc,card_singleton_mul,card_singleton_mul]
    exact b.small X x
  intro X x le
  rw [mul_assoc,card_singleton_mul,card_singleton_mul] at le
  rw [card_singleton_mul]
  exact b.tiny X x le

theorem dual (sym : ∀ x ∈ S, x⁻¹ ∈ S) (b : Atom S H) :
    H.card + (H*S).card ≤ Fintype.card G := by
  let Y := univ \ (H*S)
  have c : Y.card = Fintype.card G - (H*S).card := by
    unfold Y
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have ly : Y.Nonempty := card_pos.mp (by have := b.live.2; omega)
  have miss : Disjoint (Y*S) H := by
    refine disjoint_left.mpr ?_
    intro z hz inH
    obtain ⟨y,hy,s,hs,rfl⟩ := mem_mul.mp hz
    exact (mem_sdiff.mp hy).2 (by simpa using mul_mem_mul inH (sym s hs))
  have d := card_le_univ ((Y*S) ∪ H)
  rw [card_union_of_disjoint miss] at d
  have p := card_pos.mpr b.live.1
  have q := b.live.2
  have bound := b.tiny Y ⟨ly,by omega⟩ (by omega)
  omega

theorem intersection (sym : ∀ x ∈ S, x⁻¹ ∈ S) (b : Atom S H) (g : G)
    (ne : (H ∩ ({g}*H)).Nonempty) : {g}*H = H := by
  let J := {g}*H
  have a : J.card = H.card := card_singleton_mul _ _
  have t : (J*S).card = (H*S).card := by unfold J; rw [mul_assoc,card_singleton_mul]
  have big := dual sym b
  have u := card_union_add_card_inter H J
  have v := card_union_add_card_inter (H*S) (J*S)
  have w := card_le_card (show (H ∩ J)*S ⊆ (H*S) ∩ (J*S) from inter_mul_subset)
  have q := card_pos.mpr (show (H ∩ J).Nonempty from ne)
  have sub : H ∩ J ⊆ H := inter_subset_left
  have live : Live S (H ∩ J) :=
    ⟨ne,(card_le_card (mul_subset_mul_right sub)).trans_lt b.live.2⟩
  have ub : (H*S).card + (H ∪ J).card ≤ ((H ∪ J)*S).card + H.card := by
    rcases lt_or_ge ((H ∪ J)*S).card (Fintype.card G) with sm|lg
    · exact b.small _ ⟨b.live.1.mono subset_union_left,sm⟩
    omega
  rw [union_mul] at ub
  have lb := b.tiny _ live (by omega)
  have he := eq_of_subset_of_card_le sub lb
  have h : H ⊆ J := by
    intro x hx
    exact (mem_inter.mp (show x ∈ H ∩ J by rwa [he])).2
  exact (eq_of_subset_of_card_le h a.le).symm

theorem subgroup (one : (1:G) ∈ S) (sym : ∀ x ∈ S, x⁻¹ ∈ S) (live : Live S X) :
    ∃ H, Atom S H ∧ (1:G) ∈ H ∧ ∀ x ∈ H, {x}*H = H := by
  obtain ⟨J,b⟩ := minimize one live
  obtain ⟨g,hg⟩ := b.live.1
  let H := {g⁻¹}*J
  have e : (1:G) ∈ H := by
    simpa using mul_mem_mul (mem_singleton_self g⁻¹) hg
  have t := move b g⁻¹
  refine ⟨H,t,e,?_⟩
  intro x hx
  exact intersection sym t x ⟨x,mem_inter.mpr ⟨hx,by simpa using mul_mem_mul (mem_singleton_self x) e⟩⟩

end Growth.CayleyBoundary
end

/- The case of two cosets in the Cayley connectivity estimate. -/
@[expose] public noncomputable section
namespace Growth.CayleyBoundary
open Finset
open scoped Pointwise
universe u
variable {G : Type u} [Group G] [DecidableEq G]
  {S X Y H W : Finset G} {x y : G}

structure Block (H : Finset G) : Prop where
  unit : (1:G) ∈ H
  fixed : ∀ x ∈ H, {x}*H = H

theorem Block.mul (b : Block H) (hx : x ∈ H) (hy : y ∈ H) : x*y ∈ H := by
  have v := mul_mem_mul (mem_singleton_self x) hy
  rwa [b.fixed x hx] at v

theorem Block.inv (b : Block H) (hx : x ∈ H) : x⁻¹ ∈ H := by
  have v : (1:G) ∈ {x}*H := by rw [b.fixed x hx]; exact b.unit
  obtain ⟨u,hu,y,hy,e⟩ := mem_mul.mp v
  rw [mem_singleton.mp hu] at e
  rwa [show x⁻¹ = y by rw [← mul_eq_one_iff_inv_eq]; exact e]

theorem Block.square (b : Block H) : H*H = H := by
  refine Finset.Subset.antisymm (mul_subset_iff.mpr (fun _ hx _ hy => b.mul hx hy)) ?_
  intro x hx
  simpa using mul_mem_mul hx b.unit

theorem Block.separate (b : Block H) (hx : x ∉ H) : Disjoint H (H*{x}) := by
  apply disjoint_left.mpr
  intro z hz h
  obtain ⟨a,ha,t,ht,rfl⟩ := mem_mul.mp h
  rw [mem_singleton.mp ht] at hz
  exact hx (by simpa using b.mul (b.inv ha) hz)

theorem Block.compare (b : Block H) (h : ¬ Disjoint (H*{x}) (H*{y})) : x*y⁻¹ ∈ H := by
  obtain ⟨z,hx,hy⟩ := not_disjoint_iff.mp h
  obtain ⟨a,ha,t,ht,e⟩ := mem_mul.mp hx
  obtain ⟨d,hd,u,hu,g⟩ := mem_mul.mp hy
  rw [mem_singleton.mp ht] at e
  rw [mem_singleton.mp hu] at g
  have v : x*y⁻¹ = a⁻¹*d := by
    calc
      x*y⁻¹ = a⁻¹*(a*x)*y⁻¹ := by group
      _ = a⁻¹*d := by rw [e,← g];group
  rw [v]
  exact b.mul (b.inv ha) hd

theorem coset_pair (b : Block H) (unit : (1:G) ∈ S) (low : (H*S).card < 3*H.card)
    (hx : x ∈ S \ H) (hy : y ∈ S \ H) : x*y⁻¹ ∈ H := by
  obtain ⟨xs,xh⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yh⟩ := mem_sdiff.mp hy
  apply b.compare
  intro dis
  have inc : H ∪ ((H*{x}) ∪ (H*{y})) ⊆ H*S := by
    apply union_subset
    · exact fun _ h => by simpa using mul_mem_mul h unit
    exact union_subset (mul_subset_mul_left (singleton_subset_iff.mpr xs))
      (mul_subset_mul_left (singleton_subset_iff.mpr ys))
  have le := card_le_card inc
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨b.separate xh,b.separate yh⟩),
    card_union_of_disjoint dis,card_mul_singleton,card_mul_singleton] at le
  omega

theorem Block.dense (b : Block H) (sym : ∀ x ∈ W, x⁻¹ ∈ W)
    (pair : ∀ x ∈ W, ∀ y ∈ W, x*y⁻¹ ∈ H) (large : H.card < 2*W.card) :
    W*W = H := by
  refine Finset.Subset.antisymm (mul_subset_iff.mpr ?_) ?_
  · exact fun x hx y hy => by simpa using pair x hx _ (sym y hy)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
  have inc : W ⊆ H*{x} := fun y hy => by
    simpa using mul_mem_mul (pair y hy x hx) (mem_singleton_self x)
  intro z hz
  have inc' : {z}*W ⊆ H*{x} := by
    have v := mul_subset_mul_left (s:=({z}:Finset G)) inc
    rwa [← mul_assoc,b.fixed z hz] at v
  have cross : ¬ Disjoint W ({z}*W) := by
    intro dis
    have t := card_le_card (union_subset inc inc')
    rw [card_union_of_disjoint dis,card_singleton_mul,card_mul_singleton] at t
    omega
  obtain ⟨y,hy,e⟩ := not_disjoint_iff.mp cross
  obtain ⟨a,ha,d,hd,rfl⟩ := mem_mul.mp e
  rw [mem_singleton.mp ha] at hy
  simpa using mul_mem_mul hy (sym _ hd)

theorem all_of_invariant (one : (1:G) ∈ X) (sym : ∀ x ∈ S, x⁻¹ ∈ S)
    (top : Subgroup.closure (S:Set G) = ⊤) (step : X*S ⊆ X) :
    ∀ x : G, x ∈ X := by
  have moves (g : G) (m : g ∈ Subgroup.closure (S:Set G)) :
      ∀ y ∈ X, y*g ∈ X ∧ y*g⁻¹ ∈ X := by
    induction m using Subgroup.closure_induction with
    | mem g hg =>
      exact fun y hy => ⟨step (mul_mem_mul hy hg),step (mul_mem_mul hy (sym g hg))⟩
    | one => intro y h;simpa using h
    | mul a b _ _ ia ib =>
      intro y h
      exact ⟨by simpa [mul_assoc] using (ib _ (ia y h).1).1,
        by simpa [mul_assoc] using (ia _ (ib y h).2).2⟩
    | inv a _ ia =>
      intro y h
      exact ⟨(ia _ h).2,by simpa using (ia _ h).1⟩
  intro x
  simpa using (moves x (by rw [top]; trivial) _ one).1

theorem span (b : Block H) (one : (1:G) ∈ S) :
    H*S = H ∪ (H*(S \ H)) := by
  refine Finset.Subset.antisymm (mul_subset_iff.mpr ?_) (union_subset ?_ ?_)
  · intro h hh s hs
    by_cases m : s ∈ H
    · exact mem_union_left _ (b.mul hh m)
    exact mem_union_right _ (mul_mem_mul hh (mem_sdiff.mpr ⟨hs,m⟩))
  · exact fun _ h => by simpa using mul_mem_mul h one
  exact mul_subset_mul_left sdiff_subset

theorem stable (b : Block H) (one : (1:G) ∈ S) (eq : (S \ H)*(S \ H) = H) :
    H*S*S ⊆ H*S := by
  let W := S \ H
  have sq : W*W = H := eq
  have sw : W*H = H*W := by
    calc
      W*H = W*(W*W) := by rw [sq]
      _ = H*W := by rw [← mul_assoc,sq]
  have le : S ⊆ H ∪ W := by
    intro x hx
    by_cases h : x ∈ H
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have v := mul_subset_mul_left (s:=H*S) le
  rw [span b one]
  change (H ∪ H*W)*S ⊆ H ∪ H*W
  rw [span b one] at v
  refine v.trans ?_
  change (H ∪ H*W)*(H ∪ W) ⊆ H ∪ H*W
  have l : H*W*H = H*W := by rw [mul_assoc,sw,← mul_assoc,b.square]
  have r : H*W*W = H := by rw [mul_assoc,sq,b.square]
  rw [union_mul,mul_union,mul_union,b.square,l,r]
  exact union_subset (fun _ h => h) (union_subset subset_union_right subset_union_left)

/-- A sharp connectivity estimate for every nonempty proper expansion.
    For a Cayley graph of degree d the right hand side is 2(d+1). -/
theorem boundary [Fintype G] (one : (1:G) ∈ S) (sym : ∀ x ∈ S, x⁻¹ ∈ S)
    (top : Subgroup.closure (S:Set G) = ⊤) (live : Live S X) :
    3*X.card + 2*S.card ≤ 3*(X*S).card := by
  obtain ⟨H,a,unit,fix⟩ := subgroup one sym live
  have b : Block H := ⟨unit,fix⟩
  have fee := a.small X live
  have sub : S ⊆ H*S := fun _ h => by simpa using mul_mem_mul unit h
  have size := card_le_card sub
  rcases le_or_gt (3*H.card) (H*S).card with high|low
  · omega
  have proper := a.live.2
  have outside : (S \ H).Nonempty := by
    by_contra empty
    have inc : S ⊆ H := not_not.mp (mt sdiff_nonempty.mpr empty)
    have keep : H*S ⊆ H := (mul_subset_mul_left inc).trans b.square.le
    have eq := eq_univ_of_forall (all_of_invariant unit sym top keep)
    have le := grows one H
    have full : H.card = Fintype.card G := by rw [eq,card_univ]
    omega
  obtain ⟨x,hx⟩ := outside
  obtain ⟨xs,xh⟩ := mem_sdiff.mp hx
  have two : 2*H.card ≤ (H*S).card := by
    have inc : H ∪ (H*{x}) ⊆ H*S := union_subset (fun _ h => by simpa using mul_mem_mul h one)
      (mul_subset_mul_left (singleton_subset_iff.mpr xs))
    have t := card_le_card inc
    rw [card_union_of_disjoint (b.separate xh),card_mul_singleton] at t
    omega
  have card : S.card ≤ H.card + (S \ H).card := by
    have sub : S ⊆ H ∪ (S \ H) := by
      intro y hy
      by_cases m : y ∈ H
      · exact mem_union_left _ m
      exact mem_union_right _ (mem_sdiff.mpr ⟨hy,m⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  by_contra! fail
  have inv : ∀ y ∈ S \ H, y⁻¹ ∈ S \ H := by
    intro y hy
    obtain ⟨ys,yh⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨sym y ys,fun h => yh (by simpa using b.inv h)⟩
  have v := b.dense inv (fun _ hu _ hv => coset_pair b one low hu hv) (by omega)
  have all := all_of_invariant (X:=H*S) (by simpa using mul_mem_mul unit one) sym top (stable b one v)
  rw [eq_univ_of_forall all,card_univ] at proper
  exact lt_irrefl _ proper

end Growth.CayleyBoundary
end

/- Sharp linear volume and diameter estimates for arbitrary finite groups. -/
@[expose] public noncomputable section
namespace Growth.CayleyBoundary
open Finset BGT.Gap.Power BGT.Gap.Power.Ratio
open Growth.KernelGrowth (at_diameter)
open scoped Pointwise
universe u
variable {G : Type u} [Group G] {k n : ℕ} {r R : ℝ}

/-- Before the last sphere every new layer has size at least
    two thirds of the one-ball. -/
theorem inside [Finite G] (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (kn : 1 ≤ k) (lt : k < (SimpleGraph.mulCayley (A:Set G)).diam) :
    (2*k+1)*(marking A).card ≤ 3*(ball A k).card := by
  classical
  let _ := Fintype.ofFinite G
  let S := marking A
  have h : (2*k+1)*S.card ≤ 3*(S^k).card := by
    induction k, kn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have low := ih (Nat.lt_of_succ_lt lt)
      have live : Live S (S^n) := by
        refine ⟨⟨1,one_mem_pow (mark_unit A)⟩,?_⟩
        apply lt_of_not_ge
        intro cover
        rw [← pow_succ] at cover
        have eq : S^(n+1) = univ := eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ])
        have diam := diam_of_cover A (Nat.cast_nonneg (n+1) : 0 ≤ ((n+1:ℕ):ℝ)) (fun x => by
          rw [ball,Nat.floor_natCast]
          exact (show x ∈ S^(n+1) by rw [eq]; exact mem_univ _))
        exact lt.not_ge (Nat.cast_le.mp diam)
      have step := boundary (mark_unit A) (mark_inv A) (mark_gen A top) live
      rw [pow_succ]
      rw [show 2*(n+1)+1 = (2*n+1)+2 by omega,add_mul]
      exact (Nat.add_le_add_right low  _).trans step
  rwa [ball,Nat.floor_natCast]

theorem separate [Finite G] (A : Finset G)
    (lt : n+1 < (SimpleGraph.mulCayley (A:Set G)).diam) :
    (ball A n).card + (marking A).card ≤ Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨y,hy⟩ : ∃ y, y ∉ ball A ((n+1:ℕ):ℝ) := by
    by_contra! h
    exact lt.not_ge (Nat.cast_le.mp (diam_of_cover A (Nat.cast_nonneg _) h))
  have dis : Disjoint (ball A n) ({y}*marking A) := by
    apply disjoint_left.mpr
    intro z hz e
    obtain ⟨x,hx,g,hg,rfl⟩ := mem_mul.mp e
    rw [mem_singleton.mp hx] at hz
    rw [ball,Nat.floor_natCast,pow_succ] at hy
    rw [ball,Nat.floor_natCast] at hz
    exact hy (by simpa using mul_mem_mul hz (mark_inv A g hg))
  have t := card_le_univ (ball A n ∪ ({y}*marking A))
  rw [card_union_of_disjoint dis,card_singleton_mul] at t
  rwa [Nat.card_eq_fintype_card]

theorem linear [Finite G] (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 < (SimpleGraph.mulCayley (A:Set G)).diam) :
    2*(SimpleGraph.mulCayley (A:Set G)).diam*(marking A).card ≤ 3*Nat.card G := by
  let D := (SimpleGraph.mulCayley (A:Set G)).diam
  let n := D-2
  have dp : 2 < D := big
  have i := inside A top (by omega : 1 ≤ n) (show n < D by omega)
  have j := separate A (show n+1 < D by omega)
  change 2*D*(marking A).card ≤ _
  rw [show 2*D = 2*n+1+3 by omega,add_mul]
  omega

theorem radius_change [Finite G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (hr : 1 ≤ r) :
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)/r ≤
    ((SimpleGraph.mulCayley (ball A r:Set G)).diam:ℝ) := by
  let D : ℝ := (SimpleGraph.mulCayley (ball A r:Set G)).diam
  have p : 0 ≤ D := by unfold D;positivity
  have rp := zero_lt_one.trans_le hr
  have le := diam_of_cover A (mul_nonneg rp.le p)
    (fun x => remark_ball A hr p (at_diameter _ (gen_ball A top hr) x))
  exact (div_le_iff₀ rp).mpr ((mul_comm r D) ▸ le)

theorem relative_linear [Finite G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (hr : 1 ≤ r)
    (big : 2*r < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    2*(((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)/r)*(ball A r).card ≤ 3*(Nat.card G:ℝ) := by
  let M := (SimpleGraph.mulCayley (ball A r:Set G)).diam
  have le := radius_change A top hr
  have high : 2 < (M:ℝ) := ((lt_div_iff₀ (zero_lt_one.trans_le hr)).mpr big).trans_le le
  have t := linear (ball A r) (gen_ball A top hr) (show 2 < M by exact_mod_cast high)
  rw [mark_ball] at t
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)) ?_
  exact_mod_cast t

theorem two_radii [Finite G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (hr : 1 ≤ r)
    (big : 2*r < R) (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    let j := ⌊R/r⌋₊
    let extra : ℕ := if (j:ℝ)*r < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) then 1 else 0
    (2*j+extra)*(ball A r).card ≤ 3*(ball A R).card := by
  classical
  let _ := Fintype.ofFinite G
  let D : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  let j := ⌊R/r⌋₊
  have p := zero_lt_one.trans_le hr
  have q : 2 < R/r := (lt_div_iff₀ p).mpr big
  have j1 : 1 ≤ j := Nat.le_floor (by push_cast;linarith)
  have jr : (j:ℝ) ≤ R/r := Nat.floor_le (by linarith)
  have t : (j:ℝ)*r ≤ R := (le_div_iff₀ p).mp jr
  by_cases h : (j:ℝ)*r < D
  · have e := ((lt_div_iff₀ p).mpr h).trans_le (radius_change A top hr)
    have v := inside (ball A r) (gen_ball A top hr) j1 (Nat.cast_lt.mp e)
    rw [mark_ball] at v
    have sub : ball (ball A r) j ⊆ ball A R := by
      rw [mul_comm] at t
      exact (remark_ball A hr (Nat.cast_nonneg _)).trans (ball_mono A t)
    dsimp only
    rw [ite_eq_left h]
    exact v.trans (Nat.mul_le_mul_left 3 (card_le_card sub))
  have eq : R = D := le_antisymm endpt ((le_of_not_gt h).trans t)
  have all : ∀ x, x ∈ ball A R := by rw [eq];exact at_diameter A top
  have count : (ball A R).card = Nat.card G := by
    rw [eq_univ_of_forall all,card_univ,Nat.card_eq_fintype_card]
  have l := relative_linear A top hr (big.trans_le endpt)
  rw [eq] at jr
  have b := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left jr
    (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg (ball A r).card)).trans l
  dsimp only
  rw [ite_eq_right h,add_zero,count]
  exact_mod_cast b

/-- Thus equality at one fixed radius is the only obstruction
    to the strict test at that radius. -/
theorem avoids {P : Growth.SubnormalBound.Family.{u}} (hk : 2 ≤ k) :
    Growth.CycleTest.Radius P k ↔
      ∀ {G : Type u} [Group G] [Finite G], P G →
        ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
        k < (SimpleGraph.mulCayley (A:Set G)).diam →
          (2*k+1)*(ball A 1).card ≠ 3*(ball A k).card := by
  constructor
  · exact fun h _ _ _ p A top lt => (h p A top lt).ne
  intro h G _ _ p A top lt
  apply lt_of_le_of_ne _ (h p A top lt)
  rw [Growth.CycleTest.first_ball]
  exact inside A top (by omega) lt

end Growth.CayleyBoundary
end
