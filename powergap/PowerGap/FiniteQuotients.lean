/- Metric transfer through quotients and kernels with bounded conjugation width.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Universe
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import PowerGap.RatioBetween
public import PowerGap.FiniteFamilies
public import Mathlib.GroupTheory.OrderOfElement

/- Transfer across abelian kernels with bounded width under conjugation. -/
/-! The shortest representatives in the quotient can conjugate every kernel
generator as required because elements of the kernel commute with one another.
Nothing here requires the extension to split. -/

@[expose] public noncomputable section
namespace Growth.KernelGrowth
open BGT.Gap.Power
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F]
  {K : Subgroup G} {S X : Set G} {k L : ℕ} {f : G →* F}

/-- The union of the conjugates of X. -/
def orbit (X : Set G) : Set G := {y | ∃ x ∈ X, ∃ g : G, g*x*g⁻¹ = y}

/-- L factors from the union of the conjugates suffice for each element,
for any generating set containing the identity. -/
def Width (K : Subgroup G) (L : ℕ) : Prop :=
  ∀ X : Set G, 1 ∈ X → Subgroup.closure X = K → (K:Set G) ⊆ (orbit X)^L

theorem transitive (h : ∀ x ∈ K, x ≠ 1 → ∀ y ∈ K, y ≠ 1 → ∃ g : G, g*x*g⁻¹ = y) :
    Width K 1 := by
  intro X one top
  rw [pow_one]
  intro y hy
  by_cases e : y = 1
  · exact ⟨1,one,1,by simp [e]⟩
  have : ∃ x ∈ X, x ≠ 1 := by
    by_contra! s
    have i : K ≤ ⊥ := by
      rw [← top]
      exact (Subgroup.closure_le _).mpr (fun x hx => Subgroup.mem_bot.mpr (s x hx))
    exact e (Subgroup.mem_bot.mp (i hy))
  obtain ⟨x,hx,ne⟩ := this
  exact ⟨x,hx,h x (by rw [← top]; exact Subgroup.subset_closure hx) ne y hy e⟩

theorem inv_power (sym : ∀ a ∈ S, a⁻¹ ∈ S) (k : ℕ) : ∀ t ∈ S^k, t⁻¹ ∈ S^k := by
  induction k with
  | zero => simp
  | succ n ih =>
    intro t ht
    rw [pow_succ] at ht
    obtain ⟨u,hu,a,ha,rfl⟩ := Set.mem_mul.mp ht
    rw [mul_inv_rev,pow_succ']
    exact Set.mul_mem_mul (sym _ ha) (ih _ hu)

/-- Schreier generators, without choosing a transversal. -/
theorem schreier (one : 1 ∈ S) (sym : ∀ a ∈ S, a⁻¹ ∈ S)
    (top : Subgroup.closure S = ⊤) (lift : ∀ y : F, ∃ t ∈ S^k, f t = y) :
    Subgroup.closure (S^(2*k+1) ∩ (f.ker:Set G)) = f.ker := by
  let X := S^(2*k+1) ∩ (f.ker:Set G)
  let H := Subgroup.closure X
  refine le_antisymm ((Subgroup.closure_le _).mpr Set.inter_subset_right) ?_
  have step (t : G) (ht : t ∈ S^k) (a : G) (ha : a ∈ S) (z : G) (hz : z ∈ S^k)
      (eq : f (t*a) = f z) : t*a*z⁻¹ ∈ H := by
    apply Subgroup.subset_closure
    refine ⟨?_,MonoidHom.mem_ker.mpr ?_⟩
    · rw [show 2*k+1 = k+1+k by omega,pow_add,pow_succ]
      exact Set.mul_mem_mul (Set.mul_mem_mul ht ha) (inv_power sym k z hz)
    rw [map_mul,map_inv,eq,mul_inv_cancel]
  have chain (x : G) : ∀ t ∈ S^k, ∀ z ∈ S^k, f (t*x) = f z → t*x*z⁻¹ ∈ H := by
    have mem : x ∈ Subgroup.closure S := by rw [top];trivial
    refine Subgroup.closure_induction
      (p := fun a _ => ∀ t ∈ S^k, ∀ z ∈ S^k, f (t*a) = f z → t*a*z⁻¹ ∈ H)
      (fun a ha t ht => step t ht a ha) (fun t ht => step t ht 1 one) ?_ ?_ mem
    · intro a b _ _ ha hb t ht z hz eq
      obtain ⟨u,hu,eu⟩ := lift (f (t*a))
      have eq' : f (u*b) = f z := by
        rw [map_mul,eu,← map_mul,mul_assoc,eq]
      have v := H.mul_mem (ha t ht u hu eu.symm) (hb u hu z hz eq')
      rw [show t*(a*b)*z⁻¹ = t*a*u⁻¹*(u*b*z⁻¹) by group]
      exact v
    intro a _ ha t ht z hz eq
    have e : f (z*a) = f t := by
      rw [map_mul,← eq,← map_mul,inv_mul_cancel_right]
    have v := H.inv_mem (ha z hz t ht e)
    rwa [mul_inv_rev,inv_inv,mul_inv_rev,← mul_assoc] at v
  intro x hx
  have e : f (1*x) = f 1 := by rw [one_mul,MonoidHom.mem_ker.mp hx,map_one]
  simpa only [one_mul,inv_one,mul_one] using chain x 1 (Set.one_mem_pow one) 1 (Set.one_mem_pow one) e

theorem orbit_in_ball (sym : ∀ a ∈ S, a⁻¹ ∈ S) (lift : ∀ y : F, ∃ t ∈ S^k, f t = y)
    (comm : ∀ x ∈ f.ker, ∀ y ∈ f.ker, x*y = y*x) :
    orbit (S^(2*k+1) ∩ (f.ker:Set G)) ⊆ S^(4*k+1) := by
  rintro _ ⟨x,⟨hx,kx⟩,g,rfl⟩
  obtain ⟨t,ht,e⟩ := lift (f g)
  have ke : t⁻¹*g ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  have eq : g*x*g⁻¹ = t*x*t⁻¹ := by
    calc
      _ = t*((t⁻¹*g)*x)*g⁻¹ := by group
      _ = _ := by rw [comm _ ke _ kx]; group
  rw [eq,show 4*k+1 = k+(2*k+1)+k by omega,pow_add,pow_add]
  exact Set.mul_mem_mul (Set.mul_mem_mul ht hx) (inv_power sym k _ ht)

theorem cover (one : 1 ∈ S) (sym : ∀ a ∈ S, a⁻¹ ∈ S)
    (top : Subgroup.closure S = ⊤) (lift : ∀ y : F, ∃ t ∈ S^k, f t = y)
    (comm : ∀ x ∈ f.ker, ∀ y ∈ f.ker, x*y = y*x) (width : Width f.ker L) :
    ∀ x : G, x ∈ S^((4*L+1)*k+L) := by
  have a := width (S^(2*k+1) ∩ (f.ker:Set G)) ⟨Set.one_mem_pow one, f.ker.one_mem⟩
    (schreier one sym top lift)
  have b : (f.ker:Set G) ⊆ S^((4*k+1)*L) := by
    rw [pow_mul]
    exact a.trans (Set.pow_subset_pow_left (orbit_in_ball sym lift comm))
  intro x
  obtain ⟨t,ht,e⟩ := lift (f x)
  have h : x*t⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
  rw [show (4*L+1)*k+L=(4*k+1)*L+k by ring,pow_add]
  exact Set.mem_mul.mpr ⟨_,b h,t,ht,inv_mul_cancel_right _ _⟩

end Growth.KernelGrowth
end

/- Lifting relative volume and covers from a quotient. -/
@[expose] public noncomputable section
namespace Growth.KernelGrowth
open BGT.Gap.Power BGT.Gap.Power.Ratio Finset Real
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F]
 {m k L : ℕ} {f : G →* F} {α β c d r R q t : ℝ}

section
open scoped Classical

/-- Choose one lift in B for each point of f(B). Then (a,y) maps
injectively to (f(a), a lift(y)). No control of individual fibres is needed. -/
theorem projection (f : G →* F) (A B : Finset G) :
    A.card*(B.image f).card ≤ (A.image f).card*(A*B).card := by
  classical
  choose! s hs using (show ∀ y ∈ B.image f, ∃ x ∈ B, f x = y from
    fun _ h => mem_image.mp h)
  rw [← card_product,← card_product]
  refine card_le_card_of_injOn (fun p : G × F => (f p.1,p.1*s p.2)) ?_ ?_
  · rintro ⟨a,y⟩ v
    obtain ⟨ha,hy⟩ := mem_product.mp v
    exact mem_product.mpr ⟨mem_image_of_mem f ha,mul_mem_mul ha (hs y hy).1⟩
  rintro ⟨a,y⟩ m ⟨b,z⟩ n h
  obtain ⟨fa,eq⟩ := Prod.mk.inj h
  have g : f a = f b := fa
  have e : a*s y = b*s z := eq
  have v := congrArg f e
  rw [map_mul,map_mul,g,(hs y (mem_product.mp m).2).2,(hs z (mem_product.mp n).2).2] at v
  obtain rfl := mul_left_cancel v
  exact Prod.ext (mul_right_cancel e) rfl

theorem projection_top (sf : Function.Surjective f) (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) :
    Subgroup.closure (((marking A).image f):Set F) = ⊤ := by
  rw [coe_image,← MonoidHom.map_closure,mark_gen A top,Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr sf

theorem projection_mark (f : G →* F) (A : Finset G) :
    marking ((marking A).image f) = (marking A).image f := by
  apply Subset.antisymm _ (mark_sub _)
  intro x hx
  unfold marking at hx
  rcases mem_insert.mp hx with e|h
  · exact mem_image.mpr ⟨1,mark_unit A,(map_one f).trans e.symm⟩
  rcases mem_union.mp h with u|v
  · exact u
  obtain ⟨y,hy,rfl⟩ := mem_inv.mp v
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨z⁻¹,mark_inv A _ hz,map_inv f z⟩

theorem projection_ball (f : G →* F) (A : Finset G) (t : ℝ) :
    ball ((marking A).image f) t = (ball A t).image f := by
  unfold ball
  rw [projection_mark,Finset.image_pow]

theorem projection_ratio (f : G →* F) (A : Finset G)
    (tp : 0 ≤ t) (room : t+1 ≤ q) :
    logRatio ((marking A).image f) t ≤ logRatio A q := by
  let B := (marking A).image f
  have b : 0 < ((marking B).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit B⟩)
  have a : 0 < ((marking A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit A⟩)
  have le : (marking A)*(ball A t) ⊆ ball A q := by
    have h : ⌊t⌋₊+1 ≤ ⌊q⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith only [Nat.floor_le tp,room]
    unfold ball
    simpa only [pow_succ'] using pow_subset_pow_right (mark_unit A) h
  apply log_le_log (div_pos (ball_pos B t) b)
  apply (div_le_div_iff₀ b a).mpr
  rw [projection_ball,projection_mark,mul_comm _ ((marking A).card:ℝ),mul_comm ((ball A q).card:ℝ)]
  exact_mod_cast (projection f (marking A) (ball A t)).trans
    (Nat.mul_le_mul_left _ (card_le_card le))

end
end Growth.KernelGrowth
end

/- The effective correction factor for an abelian normal subgroup. -/
@[expose] public noncomputable section
namespace Growth.KernelGrowth
open BGT.Gap.Power BGT.Gap.Power.Ratio Finset Real
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F]
 {m k L : ℕ} {f : G →* F} {α β c d r R q t : ℝ}

open Growth.SubnormalBound

/-- Early covering with parameter m in a specified group. -/
def Test (G : Type u) [Group G] (α d : ℝ) (m : ℕ) : Prop :=
  ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
    ∀ {q : ℝ}, 2 < q → logRatio A q ≤ d*(height (q/m))^α →
      ∃ k : ℕ, (k:ℝ) < q ∧ ∀ x, x ∈ ball A k

/-- A uniform linear bound on the cost of lifting a cover, for all markings. -/
def Lift (f : G →* F) (a b : ℕ) : Prop :=
  ∀ S : Set G, 1 ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure S = ⊤ →
    ∀ k : ℕ, (∀ y : F, ∃ t ∈ S^k, f t = y) → ∀ x : G, x ∈ S^(a*k+b)

theorem lift_room (a b k : ℕ) (big : 2 < t) (lt : (k:ℝ) < t)
    (eq : t*((a+b+1:ℕ):ℝ) = q) :
    ((a*k+b:ℕ):ℝ) < q := by
  rw [← eq]
  push_cast
  have h := mul_le_mul_of_nonneg_left lt.le (Nat.cast_nonneg (α := ℝ) a)
  have v := mul_le_mul_of_nonneg_left big.le (Nat.cast_nonneg (α := ℝ) b)
  linarith only [big,h,v,Nat.cast_nonneg (α := ℝ) b]

theorem linear_lift {a j : ℕ} (est : Estimates.{v} α d) (pos : 0 < m) (b : Bound F m)
    (sf : Function.Surjective f) (ap : 0 < a) (lft : Lift f a j) :
    Test G α d ((a+j+1)*m) := by
  classical
  intro A top q big cap
  let C : ℕ := a+j+1
  let t := q/(C:ℝ)
  have cp : (2:ℝ) ≤ C := by exact_mod_cast (show 2 ≤ C by unfold C;omega)
  have mp : (1:ℝ) ≤ m := by exact_mod_cast pos
  have tp : 0 < t := div_pos (by linarith) (by linarith)
  have eq : t*(C:ℝ) = q := div_mul_cancel₀ _ (by linarith)
  have e : q/(((a+j+1)*m:ℕ):ℝ) = t/m := by
    change q/((C*m:ℕ):ℝ) = q/(C:ℝ)/m
    rw [Nat.cast_mul]
    ring
  rw [e] at cap
  rcases le_or_gt t 2 with sm | lg
  · have p := div_pos tp (zero_lt_one.trans_le mp)
    have u : t/m ≤ 2 := (div_le_iff₀ (zero_lt_one.trans_le mp)).mpr (by linarith)
    have low := (log_le_sub_one_of_pos p).trans (show t/m-1 ≤ 1 by linarith)
    rw [height,max_eq_left low,one_rpow,mul_one] at cap
    exact ⟨2,by simpa using big,square A top big.le (cap.trans_lt est.small)⟩
  have room : t+1 ≤ q := by
    linarith only [eq,lg,mul_le_mul_of_nonneg_left cp tp.le]
  obtain ⟨k,lt,all⟩ := est.early pos b _ (projection_top sf A top) lg
    ((projection_ratio f A tp.le room).trans cap)
  have lift : ∀ y : F, ∃ t ∈ (marking A:Set G)^k, f t = y := by
    intro y
    have a := all y
    rw [projection_ball,ball,Nat.floor_natCast] at a
    rw [← Finset.coe_pow]
    exact mem_image.mp a
  refine ⟨_,lift_room a j k lg lt eq,?_⟩
  intro x
  rw [ball,Nat.floor_natCast,← mem_coe,Finset.coe_pow]
  exact lft _ (show 1 ∈ (marking A:Set G) from mark_unit A) (mark_inv A) (mark_gen A top)
    k lift x

theorem transfer (est : Estimates.{v} α d) (pos : 0 < m) (b : Bound F m)
    (sf : Function.Surjective f) (comm : ∀ x ∈ f.ker, ∀ y ∈ f.ker, x*y = y*x)
    (w : Width f.ker L) : Test G α d ((5*L+2)*m) := by
  rw [show 5*L+2 = 4*L+1+L+1 by omega]
  refine linear_lift est pos b sf (by omega) ?_
  exact fun _ one sym gen _ lift => cover one sym gen lift comm w

end Growth.KernelGrowth
end

@[expose] public noncomputable section
namespace Growth.KernelGrowth
open BGT.Gap.Power BGT.Gap.Power.Ratio Finset Real
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F]
 {m k L : ℕ} {f : G →* F} {α β c d r R q t : ℝ}

open Growth.SubnormalBound

theorem test_relative (h : Test G α d m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (hR : 2*r < R)
    (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    d*(height (R/r/m))^α < between A r R := by
  have p : 0 < r := zero_lt_one.trans_le hr
  have big := (lt_div_iff₀ p).mpr hR
  apply lt_of_not_ge
  intro cap
  have im := (remark_ratio A hr (by linarith : 0 ≤ R)).trans cap
  obtain ⟨j,lt,all⟩ := h _ (gen_ball A top hr) big im
  have z : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have bd := diam_of_cover A (mul_nonneg p.le z) (fun x => remark_ball A hr z (all x))
  have cost := (lt_div_iff₀ p).mp lt
  rw [mul_comm] at cost
  exact cost.not_ge (endpt.trans bd)

theorem test_absolute (h : Test G α d m) (dl : d < 1/4)
    (pos : 0 < m)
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
  have hr := test_relative h A top (le_refl (1:ℝ)) (by linarith : 2*1 < R) endpt
  rw [div_one,between] at hr
  have lb := ball_two top (le_refl (1:ℝ))
  apply hr.trans_le
  exact log_le_log (div_pos (ball_pos _ _) (ball_pos _ _))
    (div_le_self (ball_pos A R).le (by linarith))

theorem test_diameter [Finite G] (h : Test G α d m) (dp : 0 < d) (ap : 0 < α)
    (pos : 0 < m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (big : 2*r < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
      m*r*exp ((log ((Nat.card G:ℝ)/(ball A r).card) / d)^(1/α)) := by
  let D : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have rp := zero_lt_one.trans_le hr
  have pm : 0 < (m:ℝ) := by exact_mod_cast pos
  have tp : 0 < D/r/m := div_pos (div_pos (by unfold D; linarith) rp) pm
  have l := (test_relative h A top hr big le_rfl).trans_le (ratio_ceiling A r D)
  have t := invert dp ap tp l
  have f := (div_lt_iff₀ rp).mp ((div_lt_iff₀ pm).mp t)
  rw [mul_assoc,mul_comm] at f
  exact f

theorem test_generators [Finite G] (h : Test G α d m) (dp : 0 < d) (ap : 0 < α)
    (pos : 0 < m) (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
      m*exp ((log ((Nat.card G:ℝ)/A.card) / d)^(1/α)) := by
  let D : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have l := (test_relative h A top (le_refl (1:ℝ)) (by simpa using big) le_rfl).trans_le
    (generator_ratio A top big)
  rw [div_one] at l
  have pm : 0 < (m:ℝ) := by exact_mod_cast pos
  have dp' : 0 < D := by unfold D; linarith
  have t := invert dp ap (div_pos dp' pm) l
  rw [mul_comm]
  exact (div_lt_iff₀ pm).mp t

theorem test_ordinary [Finite G] (est : Estimates.{v} α d) (ab : α ≤ β)
    (pos : 0 < m) (h : Test G α d m) : Ordinary G α (adjusted β d m) := by
  have dp : 0 < adjusted β d m := adjust_pos est.positive pos
  have rel : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
      ∀ {r R : ℝ}, 1 ≤ r → 2*r < R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
        adjusted β d m*(height (R/r))^α < between A r R := by
    intro A top r R hr hR endpt
    have p : 0 < R/r := div_pos (by linarith) (by linarith)
    exact (adjust_cost est.positive est.exponent ab pos p).trans_lt
      (test_relative h A top hr hR endpt)
  refine ⟨rel,?_,?_,?_⟩
  · intro A top R hr endpt
    exact (adjust_cost est.positive est.exponent ab pos (zero_lt_one.trans_le hr)).trans_lt
      (test_absolute h est.small pos A top hr endpt)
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

/-- Uniformly for every α ≤ β, take the same correction to the coefficient. -/
theorem ordinary_of_width [Finite G] (est : Estimates.{v} α d) (ab : α ≤ β)
    (pos : 0 < m) (b : Bound F m) (sf : Function.Surjective f)
    (comm : ∀ x ∈ f.ker, ∀ y ∈ f.ker, x*y = y*x) (w : Width f.ker L) :
    Ordinary G α (adjusted β d ((5*L+2)*m)) :=
  test_ordinary est ab (Nat.mul_pos (by omega) pos) (transfer est pos b sf comm w)

end Growth.KernelGrowth
end

@[expose] public noncomputable section
namespace Growth.KernelGrowth
open BGT.Gap.Power
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F]
  {K : Subgroup G} {S X : Set G} {k L : ℕ} {f : G →* F}

theorem orbit_power (a : G) (i : ℕ) :
    ∀ x ∈ (orbit X)^i, a*x*a⁻¹ ∈ (orbit X)^i := by
  induction i with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    obtain ⟨y,hy,_,⟨u,hu,g,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
    have v : (a*g)*u*(a*g)⁻¹ ∈ orbit X := ⟨u,hu,a*g,rfl⟩
    rw [show a*(y*(g*u*g⁻¹))*a⁻¹ = (a*y*a⁻¹)*((a*g)*u*(a*g)⁻¹) by group]
    exact Set.mul_mem_mul (ih _ hy) v

theorem plateau [Finite G] (one : 1 ∈ X) (i : ℕ)
    (stop : (orbit X)^(i+1) ⊆ (orbit X)^i) :
    (Subgroup.closure X:Set G) ⊆ (orbit X)^i := by
  let T := (orbit X)^i
  have unit : (1:G) ∈ T := Set.one_mem_pow (show (1:G) ∈ orbit X from ⟨1,one,1,by simp⟩)
  have acts (x : G) (hx : x ∈ Subgroup.closure X) : ∀ y ∈ T, y*x ∈ T := by
    refine Subgroup.closure_induction (p := fun z _ => ∀ y ∈ T, y*z ∈ T) ?_ ?_ ?_ ?_ hx
    · intro z hz y hy
      apply stop
      rw [pow_succ]
      exact Set.mul_mem_mul hy (show z ∈ orbit X from ⟨z,hz,1,by simp⟩)
    · intro y hy
      rwa [mul_one]
    · intro a b _ _ ha hb y hy
      rw [← mul_assoc]
      exact hb _ (ha _ hy)
    intro a _ ha y hy
    have p (n : ℕ) : y*a^n ∈ T := by
      induction n with
      | zero => simpa using hy
      | succ n ih => rw [pow_succ,← mul_assoc]; exact ha _ ih
    have e : a^(Nat.card G-1) = a⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ Nat.card G from Nat.card_pos),pow_card_eq_one']
    rw [← e]
    exact p _
  intro x hx
  simpa only [one_mul] using acts x hx 1 unit

/-- Representatives need not be distinct. -/
theorem count_orbits [Finite G] [K.Normal] (v : Fin L → G)
    (hits : ∀ x ∈ K, x ≠ 1 → ∃ i : Fin L, ∃ a : G, a*(v i)*a⁻¹ = x) :
    Width K L := by
  classical
  intro X one gen
  have u : (1:G) ∈ orbit X := ⟨1,one,1,by simp⟩
  by_cases h : ∃ j ≤ L, (orbit X)^(j+1) ⊆ (orbit X)^j
  · obtain ⟨j,le,stop⟩ := h
    rw [← gen]
    exact (plateau one j stop).trans (Set.pow_subset_pow_right u le)
  have step (i : Fin (L+1)) : ∃ j : Fin L,
      v j ∈ (orbit X)^(i.val+1) ∧ v j ∉ (orbit X)^i.val := by
    have fail : ¬ (orbit X)^(i.val+1) ⊆ (orbit X)^i.val :=
      fun e => h ⟨_,Nat.le_of_lt_succ i.isLt,e⟩
    obtain ⟨x,hx,miss⟩ := Set.not_subset.mp fail
    have ne : x ≠ 1 := by rintro rfl;exact miss (Set.one_mem_pow u)
    have kx : x ∈ K := by
      -- The conjugates of X are in K by normality.
      have sub : orbit X ⊆ (K:Set G) := by
        rintro _ ⟨z,hz,a,rfl⟩
        have ez : z ∈ K := by rw [← gen];exact Subgroup.subset_closure hz
        exact Subgroup.Normal.conj_mem z ez a
      have contained (n : ℕ) : (orbit X)^n ⊆ (K:Set G) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          rintro _ ⟨u,hu,w,hw,rfl⟩
          exact K.mul_mem (ih hu) (sub hw)
      exact contained _ hx
    obtain ⟨j,a,rfl⟩ := hits x kx ne
    refine ⟨j,?_,fun e => miss (orbit_power a _ _ e)⟩
    have p := orbit_power a⁻¹ _ _ hx
    rwa [show a⁻¹*(a*v j*a⁻¹)*(a⁻¹)⁻¹ = v j by group] at p
  choose f hf using step
  have order {i j : Fin (L+1)} (lt : i < j) : f i ≠ f j := by
    intro eq
    have v := (hf i).1
    rw [eq] at v
    exact (hf j).2 (Set.pow_subset_pow_right u lt v)
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (order h eq)
    · exact h
    exact False.elim (order h eq.symm)
  have t := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at t
  omega

end Growth.KernelGrowth
end

/- Descent to quotients without assuming quotient closure. -/
/-! Full preimages of marked balls preserve normalized volume. A relative
diameter estimate on normal subgroups therefore controls every cyclic section.
The connectivity argument follows PowerGap.Universe and PowerGap.Metric. -/

@[expose] public noncomputable section
namespace Growth.KernelGrowth
open BGT.Gap.Power BGT.Gap.Power.Ratio Finset Real
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F]
 {m k L : ℕ} {f : G →* F} {α β c d r R q t : ℝ}

open Growth.SubnormalBound
open scoped Classical

theorem walk_ball (T : Finset G) {x y : G} (p : (SimpleGraph.mulCayley (T:Set G)).Walk x y) :
    x⁻¹*y ∈ (marking T)^p.length := by
  induction p with
  | nil => simp
  | @cons a b z adj p ih =>
    have h : a⁻¹*b ∈ marking T := by
      rcases ((SimpleGraph.mulCayley_adj _ _ _).mp adj).2 with h|h
      · exact mark_sub T h
      simpa only [mul_inv_rev,inv_inv] using mark_inv T _ (mark_sub T h)
    rw [SimpleGraph.Walk.length_cons,pow_succ']
    simpa only [mul_assoc,mul_inv_cancel_left] using mul_mem_mul h ih

theorem reach (T : Finset G) (top : Subgroup.closure (T:Set G) = ⊤) :
    (SimpleGraph.mulCayley (T:Set G)).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨1, fun x => ?_⟩
  let S := marking T
  have hx : x ∈ Subgroup.closure (S:Set G) := by rw [mark_gen T top];trivial
  have all : ∃ n : ℕ, x ∈ S^n := by
    refine Subgroup.closure_induction (p := fun z _ => ∃ n : ℕ, z ∈ S^n) ?_ ?_ ?_ ?_ hx
    · exact fun _ h => ⟨1,by rwa [pow_one]⟩
    · exact ⟨1,by rw [pow_one];exact mark_unit T⟩
    · rintro a b _ _ ⟨n,ha⟩ ⟨m,hb⟩
      exact ⟨n+m,by rw [pow_add]; exact mul_mem_mul ha hb⟩
    · rintro a _ ⟨n,ha⟩
      refine ⟨n,?_⟩
      rw [← mem_coe,Finset.coe_pow] at ha ⊢
      exact inv_power (S := (S:Set G)) (mark_inv T) n a ha
  obtain ⟨n,hn⟩ := all
  have b : (1:G)⁻¹*x ∈ ball T n := by rwa [inv_one,one_mul,ball,Nat.floor_natCast]
  obtain ⟨p,_⟩ := walk_of_ball T 1 x b
  exact ⟨p⟩

theorem at_diameter [Finite G] (T : Finset G) (top : Subgroup.closure (T:Set G) = ⊤)
    (x : G) : x ∈ ball T (SimpleGraph.mulCayley (T:Set G)).diam := by
  have c := reach T top
  obtain ⟨p,hp⟩ := c.exists_walk_length_eq_dist 1 x
  have len := hp.le.trans (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp c))
  have l := walk_ball T p
  rw [inv_one,one_mul] at l
  rw [ball,Nat.floor_natCast]
  exact pow_subset_pow_right (mark_unit T) len l

theorem full_lift [Finite G] (sf : Function.Surjective f) (A : Finset F)
    (top : Subgroup.closure (A:Set F) = ⊤) :
    ∃ T : Finset G, Subgroup.closure (T:Set G) = ⊤ ∧ marking T = T ∧
      (∀ x : G, x ∈ T ↔ f x ∈ marking A) ∧
      ∀ q : ℝ, (ball T q).image f = ball A q := by
  let _ := Fintype.ofFinite G
  let T : Finset G := univ.filter (fun x => f x ∈ marking A)
  have mem (x : G) : x ∈ T ↔ f x ∈ marking A := by simp [T]
  have fixed : marking T = T := by
    apply Subset.antisymm _ (mark_sub T)
    intro x hx
    apply (mem x).mpr
    unfold marking at hx
    rcases mem_insert.mp hx with rfl|h
    · rw [map_one];exact mark_unit _
    rcases mem_union.mp h with h|h
    · exact (mem _).mp h
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp h
    rw [map_inv]
    exact mark_inv _ _ ((mem y).mp hy)
  have proj : T.image f = marking A := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem _).mp hx
    intro hy
    obtain ⟨x,rfl⟩ := sf y
    exact mem_image.mpr ⟨x,(mem _).mpr hy,rfl⟩
  refine ⟨T,?_,fixed,mem,fun q => ?_⟩
  · have v : (Subgroup.closure (T:Set G)).map f = ⊤ := by
      rw [MonoidHom.map_closure,← coe_image,proj,mark_gen A top]
    apply top_unique
    intro x _
    have fx : f x ∈ (Subgroup.closure (T:Set G)).map f := by rw [v];trivial
    obtain ⟨y,hy,e⟩ := Subgroup.mem_map.mp fx
    have z : y⁻¹*x ∈ T := by
      rw [mem,map_mul,map_inv,e,inv_mul_cancel]
      exact mark_unit _
    simpa only [mul_inv_cancel_left] using
      (Subgroup.closure (T:Set G)).mul_mem hy (Subgroup.subset_closure z)
  rw [ball,ball,fixed,Finset.image_pow,proj]

theorem lifted_ratio {A : Finset F} {T : Finset G} (sf : Function.Surjective f)
    (fixed : marking T = T) (mem : ∀ x : G, x ∈ T ↔ f x ∈ marking A)
    (im : ∀ q : ℝ, (ball T q).image f = ball A q) (q : ℝ) :
    logRatio T q ≤ logRatio A q := by
  choose s hs using sf
  have h : (ball T q).card*(marking A).card ≤ (ball A q).card*T.card := by
    rw [← card_product,← card_product]
    let u (x : G) (a : F) := x*(s (f x))⁻¹*s a
    have v (x : G) (a : F) : f (u x a) = a := by simp [u,hs]
    refine card_le_card_of_injOn (fun p : G × F => (f p.1,u p.1 p.2)) ?_ ?_
    · rintro ⟨x,a⟩ e
      have hx : f x ∈ ball A q := im q ▸ mem_image_of_mem f (mem_product.mp e).1
      exact mem_product.mpr ⟨hx,(mem _).mpr (by rw [v]; exact (mem_product.mp e).2)⟩
    rintro ⟨x,a⟩ e ⟨y,b⟩ e' eq
    obtain ⟨first,second⟩ := Prod.mk.inj eq
    have h : u x a = u y b := second
    have fxy : f x = f y := first
    have t := congrArg f h
    rw [v,v] at t
    subst b
    unfold u at h
    rw [fxy] at h
    exact Prod.ext (mul_right_cancel (mul_right_cancel h)) rfl
  have tp : 0 < ((marking T).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit T⟩)
  have ap : 0 < ((marking A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit A⟩)
  apply log_le_log (div_pos (ball_pos T q) tp)
  apply (div_le_div_iff₀ tp ap).mpr
  rw [fixed]
  exact_mod_cast h

theorem quotient_test [Finite G] (sf : Function.Surjective f)
    (h : Test G α d m) : Test F α d m := by
  intro A top q big cap
  obtain ⟨T,gen,fixed,mem,im⟩ := full_lift sf A top
  obtain ⟨k,lt,all⟩ := h T gen big ((lifted_ratio sf fixed mem im q).trans cap)
  refine ⟨k,lt,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := sf y
  rw [← im]
  exact mem_image_of_mem f (all x)

theorem quotient_metric [Finite G] [Finite F] (sf : Function.Surjective f) (A : Finset F)
    (top : Subgroup.closure (A:Set F) = ⊤) :
    ∃ T : Finset G, Subgroup.closure (T:Set G) = ⊤ ∧
      ((SimpleGraph.mulCayley (A:Set F)).diam:ℝ) ≤
        ((SimpleGraph.mulCayley (T:Set G)).diam:ℝ) ∧
      0 ≤ log ((Nat.card G:ℝ)/T.card) ∧
      log ((Nat.card G:ℝ)/T.card) ≤ log (Nat.card F:ℝ) := by
  let _ := Fintype.ofFinite G
  obtain ⟨T,gen,fixed,mem,im⟩ := full_lift sf A top
  let D : ℝ := (SimpleGraph.mulCayley (T:Set G)).diam
  have all : ∀ x, x ∈ ball T D := at_diameter T gen
  have count : (ball T D).card = Nat.card G := by
    rw [eq_univ_of_forall all,card_univ,Nat.card_eq_fintype_card]
  have tp : 0 < (T.card:ℝ) := by
    rw [← fixed]
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit T⟩)
  refine ⟨T,gen,diam_of_cover _ (show 0 ≤ D by unfold D;positivity) ?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := sf y
    rw [← im]
    exact mem_image_of_mem f (all x)
  · apply log_nonneg
    rw [one_le_div tp,Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (card_le_univ _)
  have h := lifted_ratio sf fixed mem im D
  rw [logRatio,count,fixed,logRatio] at h
  refine h.trans (le_trans ?_ (ball_le_order A D))
  have ap : 1 ≤ ((marking A).card:ℝ) := by
    exact_mod_cast (show 1 ≤ (marking A).card from card_pos.mpr ⟨1,mark_unit A⟩)
  exact log_le_log (div_pos (ball_pos _ _) (zero_lt_one.trans_le ap))
    (div_le_self (ball_pos _ _).le ap)

/- A relative diameter inequality on a normally closed family.
   Here we need no assumption that the family is closed under quotients. -/

variable {P : Family.{u}}

def RelativeSaving (P : Family.{u}) : Prop :=
  ∃ (α d : ℝ), 1 < α ∧ 0 < d ∧
    ∀ {G : Type u} [Group G] [Finite G], P G →
      ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
        2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
          log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
            (d⁻¹ * log ((Nat.card G:ℝ)/A.card))^(1/α)

def Quotients (P : Family.{u}) : Family.{u} := fun F _ =>
  ∃ (G : Type u) (_ : Group G) (_ : Finite G), P G ∧ ∃ f : G →* F, Function.Surjective f

theorem quotient_saving (h : RelativeSaving P) : DiameterSaving (Quotients P) := by
  obtain ⟨α,d,ap,dp,s⟩ := h
  refine ⟨α,d,ap,dp,?_⟩
  intro F _ _ mem A top big
  obtain ⟨G,g,fin,h,f,sf⟩ := mem
  obtain ⟨T,gen,le,nn,cost⟩ := quotient_metric sf A top
  have l := log_le_log (by linarith : 0 < ((SimpleGraph.mulCayley (A:Set F)).diam:ℝ)) le
  have v := s h T gen (big.trans_le le)
  rw [← div_eq_inv_mul] at v
  have p : 0 < α := by linarith
  exact (l.trans v).trans (rpow_le_rpow (div_nonneg nn dp.le)
    (div_le_div_of_nonneg_right cost dp.le) (by positivity))

/-- The subnormal formulation simply iterates closure under normal subgroups. -/
def Inherited (P : Family.{u}) : Prop :=
  ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ (K : Subgroup G), K.IsSubnormal → P K

theorem normal_necessity (inheritance : Inherited P) (h : RelativeSaving P) :
    ∃ m : ℕ, 0 < m ∧ UniformBound P m := by
  obtain ⟨m,pos,b⟩ := necessary (quotient_saving h)
  refine ⟨m,pos,?_⟩
  intro G _ _ mem
  apply of_cyclicBound
  intro K sub F _ _ f sf
  have : Finite F := Finite.of_surjective _ sf
  exact b (show Quotients P F from ⟨K,inferInstance,inferInstance,inheritance mem K sub,f,sf⟩)

theorem relative_saving (h : FullRange P) : RelativeSaving P := by
  obtain ⟨d,dp,e⟩ := h 2 (by norm_num) (by norm_num)
  refine ⟨2,d,by norm_num,dp,?_⟩
  intro G _ _ mem A top big
  exact ((e 2 (by norm_num) le_rfl mem).generators A top big).le

theorem normal_criterion (inheritance : Inherited P)
    (input : ∀ β : ℝ, 0 < β → β < 4 →
       ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{u} α d) :
    ((∃ m : ℕ, 0 < m ∧ UniformBound P m) ↔ FullRange P) ∧
    (FullRange P ↔ RelativeSaving P) := by
  have a := normal_necessity inheritance
  exact ⟨⟨sufficient input,fun h => a (relative_saving h)⟩,
    ⟨relative_saving,fun h => sufficient input (a h)⟩⟩

end Growth.KernelGrowth
end
