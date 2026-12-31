/- Sharp criteria for absolute bounds and dependence on the initial volume.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiniteSubnormal
public import PowerGap.FiniteQuotients
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Analysis.MeanInequalitiesPow

/- Recovering absolute growth from bounds on cyclic quotients.
   Arithmetic estimates, valid uniformly in the group. -/
@[expose] public noncomputable section
namespace Growth.AbsoluteFamily
open Real Growth.SubnormalBound
variable {X Y V M R D C n c α s : ℝ}

theorem positive (t : ℝ) : 0 < height t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem split (p : 0 < R) (mp : 1 ≤ M) :
    height R ≤ height (R/M) + log M := by
  apply max_le
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right (log_nonneg mp))
  have h : log (R/M) ≤ height (R/M) := le_max_right _ _
  rw [log_div p.ne' (zero_lt_one.trans_le mp).ne'] at h
  linarith only [h]

theorem order_bound (sp : 0 < s) (cp : 0 < c) (p : 1 ≤ X) (np : 0 < n)
    (le : n ≤ 2*D+1) (h : 2 < D → log D ≤ (log X/c)^s) :
    log n ≤ (log 5 + (1/c)^s) * (height X)^s := by
  have a : 0 ≤ log X := log_nonneg p
  have lb : log 5 ≤ log 5*(height X)^s :=
    le_mul_of_one_le_right (log_nonneg (by norm_num)) (one_le_rpow (le_max_left _ _) sp.le)
  have rb : (log X/c)^s ≤ (1/c)^s*(height X)^s := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1/c) (positive X).le,one_div,inv_mul_eq_div]
    exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      (show log X ≤ height X from le_max_right _ _) cp.le) sp.le
  rw [add_mul]
  refine le_trans ?_ (add_le_add lb rb)
  rcases le_or_gt D 2 with sm|big
  · exact (log_le_log np (by linarith : n ≤ 5)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ (log X/c)^s))
  have l := log_le_log np (by linarith : n ≤ 5*D)
  rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0) (by linarith : D ≠ 0)] at l
  exact l.trans (add_le_add_right (h big) _)

def enlarged (s C : ℝ) : ℝ := C*2^s + (2*C)^(1/(1-s))

theorem enlarged_pos (cp : 0 < C) : 0 < enlarged s C := by
  unfold enlarged
  positivity

theorem small_kernel (sp : 0 < s) (su : s < 1) (cp : 0 < C)
    (hp : 1 ≤ Y) (np : 1 ≤ n) (card : X = n*Y)
    (h : log n ≤ C * (height X)^s) :
    log n ≤ enlarged s C * (height Y)^s := by
  have v := zero_lt_one.trans_le hp
  have u := zero_lt_one.trans_le np
  have x := positive X
  have y := positive Y
  have top : log n ≤ height X :=
    (log_le_log u (by rw [card];exact le_mul_of_one_le_right u.le hp)).trans (le_max_right _ _)
  have add : height X ≤ log n + height Y := by
    apply max_le
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left (log_nonneg np))
    rw [card,Real.log_mul u.ne' v.ne']
    exact add_le_add_right (le_max_right _ _) _
  unfold enlarged
  rw [add_mul]
  rcases le_or_gt (height X) (2*height Y) with le|gt
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) y.le]
    exact h.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow x.le le sp.le) cp.le)
  have comp : (height X)^(1-s) ≤ 2*C := by
    rw [rpow_sub x,rpow_one,div_le_iff₀ (by positivity : 0 < (height X)^s)]
    linarith only [h,gt,add]
  have t : 0 < 1-s := sub_pos.mpr su
  have pw := rpow_le_rpow (rpow_nonneg x.le _) comp (by positivity : 0 ≤ 1/(1-s))
  rw [← rpow_mul x.le,mul_one_div_cancel t.ne',rpow_one] at pw
  exact le_add_of_nonneg_of_le (by positivity)
    ((top.trans pw).trans (le_mul_of_one_le_right (by positivity) (one_le_rpow (le_max_left _ _) sp.le)))

def loss (α C c : ℝ) := (1/c)^(1/α) + C*4^(1/α)

theorem loss_pos (cp : 0 < c) (p : 0 < C) : 0 < loss α C c := by
  unfold loss
  positivity

theorem absorb (ap : 0 < α) (cp : 0 < c) (p : 0 < C) (rp : 0 < R)
    (mp : 1 ≤ M) (two : 2 ≤ V) (budget : log M ≤ C*(height V)^(1/α))
    (growth : c*(height (R/M))^α < log V) :
    (1/(loss α C c)^α)*(height R)^α < log V := by
  have vp : (1:ℝ)/4 ≤ log V := by
    have t := log_le_log (by norm_num : (0:ℝ) < 2) two
    linarith only [t,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have lp : 0 < log V := by linarith
  have sp : 0 < 1/α := by positivity
  have bound : log M ≤ C*4^(1/α)*(log V)^(1/α) := by
    rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) lp.le]
    have v : height V ≤ 4*log V := max_le (by linarith) (by linarith)
    exact budget.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (positive V).le v sp.le) p.le)
  have a := positive (R/M)
  have u := (lt_div_iff₀ cp).mpr ((mul_comm _ _).le.trans_lt growth)
  have t := rpow_lt_rpow (rpow_nonneg a.le α) u sp
  rw [← rpow_mul a.le,mul_one_div_cancel ap.ne',rpow_one] at t
  have large : height R < loss α C c*(log V)^(1/α) := by
    unfold loss
    rw [add_mul,← Real.mul_rpow (by positivity : 0 ≤ 1/c) lp.le,one_div,inv_mul_eq_div]
    exact (split rp mp).trans_lt (add_lt_add_of_lt_of_le t bound)
  have e := rpow_lt_rpow (positive R).le large ap
  have x : 0 < loss α C c := loss_pos cp p
  rw [Real.mul_rpow x.le (by positivity),← rpow_mul lp.le,one_div_mul_cancel ap.ne',rpow_one] at e
  rwa [one_div,inv_mul_lt_iff₀ (by positivity : 0 < loss α C c ^ α)]

end Growth.AbsoluteFamily
end

@[expose] public noncomputable section
namespace Growth.AbsoluteFamily
open Real Finset BGT.Gap.Power BGT.Gap.Power.Ratio
open Growth.SubnormalBound (Family height cyclic_size invert)
open Growth.KernelGrowth (Inherited quotient_metric)
universe u
variable {G : Type u} [Group G] {P : Family.{u}} {c C R α : ℝ}

def DiameterAt (P : Family.{u}) (α : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
      2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤ (log (Nat.card G:ℝ)/c)^(1/α)

def OrderControl (P : Family.{u}) (α : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ N : Subgroup G, ∀ [N.Normal], IsCyclic (G ⧸ N) →
      log (Nat.card (G ⧸ N):ℝ) ≤ C*(height (Nat.card G))^(1/α)

def KernelControl (P : Family.{u}) (α : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ N : Subgroup G, ∀ [N.Normal], IsCyclic (G ⧸ N) →
      log (Nat.card (G ⧸ N):ℝ) ≤ C*(height (Nat.card N))^(1/α)

def GrowthAt (P : Family.{u}) (α : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
      ∀ R : ℝ, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      c*(height R)^α < log ((ball A R).card:ℝ)

theorem cyclic_lower [Finite G] (N : Subgroup G) [N.Normal] (cyc : IsCyclic (G ⧸ N)) :
    ∃ T : Finset G, Subgroup.closure (T:Set G) = ⊤ ∧
      (Nat.card (G ⧸ N):ℝ) ≤ 2*((SimpleGraph.mulCayley (T:Set G)).diam:ℝ)+1 := by
  obtain ⟨g,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  have top : Subgroup.closure (({g}:Finset (G ⧸ N)):Set (G ⧸ N)) = ⊤ := by
    rwa [coe_singleton,← Subgroup.zpowers_eq_closure]
  obtain ⟨T,h,le,_⟩ := quotient_metric (QuotientGroup.mk'_surjective N) _ top
  rw [coe_singleton] at le
  have s : (Nat.card (G ⧸ N):ℝ) ≤ 2*((SimpleGraph.mulCayley ({g}:Set (G ⧸ N))).diam:ℝ)+1 := by
    exact_mod_cast cyclic_size gen
  exact ⟨T,h,by linarith only [s,le]⟩

theorem control_of_diameter (ap : 0 < α) (h : DiameterAt P α) : OrderControl P α := by
  obtain ⟨c,cp,f⟩ := h
  have : 0 < log 5 := log_pos (by norm_num)
  refine ⟨log 5 + (1/c)^(1/α),by positivity,?_⟩
  intro G _ _ mem N _ cyc
  obtain ⟨T,top,le⟩ := cyclic_lower N cyc
  have p : (1:ℝ) ≤ Nat.card G := by exact_mod_cast (Nat.card_pos (α:=G))
  have np : (0:ℝ) < Nat.card (G ⧸ N) := Nat.cast_pos.mpr Nat.card_pos
  exact order_bound (by positivity : 0 < 1/α) cp p np le (f mem T top)

theorem kernel_of_order (a : 1 < α) (h : OrderControl P α) : KernelControl P α := by
  obtain ⟨C,cp,f⟩ := h
  have ap := zero_lt_one.trans a
  have sp : 0 < 1/α := by positivity
  have su : 1/α < 1 := (div_lt_one ap).mpr a
  refine ⟨enlarged (1/α) C,enlarged_pos cp,?_⟩
  intro G _ _ mem N _ cyc
  have hp : (1:ℝ) ≤ Nat.card N := by exact_mod_cast (Nat.card_pos (α:=N))
  have np : (1:ℝ) ≤ Nat.card (G ⧸ N) := by exact_mod_cast (Nat.card_pos (α:=G ⧸ N))
  have card : (Nat.card G:ℝ) = (Nat.card (G ⧸ N):ℝ)*Nat.card N := by
    exact_mod_cast Subgroup.card_eq_card_quotient_mul_card_subgroup N
  exact small_kernel sp su cp hp np card (f mem N cyc)

theorem kernel_card {K : Subgroup G} {U : Finset G} {N : Subgroup K}
    (inside : ∀ x ∈ N, (x:G) ∈ U) : Nat.card N ≤ U.card := by
  let i : N → U := fun x => ⟨x,inside _ x.property⟩
  have hi : Function.Injective i := by
    intro x y e
    have v : ((x:K):G) = ((y:K):G) := congrArg (fun z : U => (z:G)) e
    exact Subtype.ext (Subtype.ext v)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective i hi

theorem local_floor [Finite G] (ap : 0 < α) (cp : 0 < C) (U : Finset G)
    (lim : ∀ K : Subgroup G, K.IsSubnormal →
      ∀ N : Subgroup K, ∀ [N.Normal], IsCyclic (K ⧸ N) →
        log (Nat.card (K ⧸ N):ℝ) ≤ C*(height (Nat.card N))^(1/α)) :
    ∃ m : ℕ, 0 < m ∧ Growth.LocalSections.Local U m ∧
      log (m:ℝ) ≤ C*(height U.card)^(1/α) := by
  let X := C*(height U.card)^(1/α)
  have hx : 0 ≤ X := mul_nonneg cp.le (rpow_nonneg (positive _).le _)
  let m := ⌊exp X⌋₊
  have pos : 0 < m := Nat.floor_pos.mpr (Real.one_le_exp hx)
  refine ⟨m,pos,?_,(log_le_iff_le_exp (Nat.cast_pos.mpr pos)).mpr (Nat.floor_le (exp_pos _).le)⟩
  intro K s N _ cyc inside
  have inc : (Nat.card N:ℝ) ≤ U.card := Nat.cast_le.mpr (kernel_card inside)
  have v : height (Nat.card N) ≤ height U.card :=
    max_le_max le_rfl (log_le_log (Nat.cast_pos.mpr Nat.card_pos) inc)
  apply Nat.le_floor
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mp
  exact (lim K s N cyc).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (positive _).le v (by positivity)) cp.le)

theorem growth_of_kernel (inheritance : Inherited P)
    (est : Growth.LocalSections.Estimates.{u} α c) (h : KernelControl P α) :
    GrowthAt P α := by
  classical
  obtain ⟨C,cp,f⟩ := h
  have lp : 0 < loss α C c := loss_pos est.positive cp
  refine ⟨1/(loss α C c)^α,by positivity,?_⟩
  intro G _ _ mem A top R big endpt
  obtain ⟨m,pos,b,budget⟩ := local_floor est.exponent cp (ball A R)
    (fun K s => f (inheritance mem K s))
  have : Nontrivial G := by
    by_contra! u
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp (ball_pos A 0))
    have z := diam_of_cover A (le_refl (0:ℝ)) (fun x => by rwa [Subsingleton.elim x y])
    linarith
  have gr := Growth.LocalSections.absolute est.early est.small pos A top b big endpt
  exact absorb est.exponent est.positive cp (zero_lt_one.trans_le big)
    (show (1:ℝ) ≤ m by exact_mod_cast pos) (ball_two top big) budget gr

theorem diameter_of_growth (ap : 0 < α) (h : GrowthAt P α) : DiameterAt P α := by
  obtain ⟨d,dp,e⟩ := h
  refine ⟨d,dp,?_⟩
  intro G _ _ mem A top big
  let Δ : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have p : 0 < Δ := by unfold Δ; linarith
  have l := e mem A top Δ (by unfold Δ;linarith) le_rfl
  have v := invert dp ap p (l.trans_le (ball_le_order A Δ))
  exact ((log_lt_iff_lt_exp p).mpr v).le

/-- The equivalence is at exactly the same exponent, including when
    the quotient group is not a member of the family. -/
theorem criterion (inheritance : Inherited P) (a : 1 < α)
    (est : Growth.LocalSections.Estimates.{u} α c) :
    (DiameterAt P α ↔ OrderControl P α) ∧ (OrderControl P α ↔ KernelControl P α) ∧
    (KernelControl P α ↔ GrowthAt P α) ∧ (GrowthAt P α ↔ DiameterAt P α) := by
  have f := control_of_diameter (P:=P) est.exponent
  have g := kernel_of_order (P:=P) a
  have i := growth_of_kernel inheritance est
  have j := diameter_of_growth (P:=P) est.exponent
  exact ⟨⟨f,j ∘ i ∘ g⟩,⟨g,f ∘ j ∘ i⟩,⟨i,g ∘ f ∘ j⟩,⟨j,i ∘ g ∘ f⟩⟩

end Growth.AbsoluteFamily
end

/- A full fibre of one element, before adjoining the identity and inverses. -/
@[expose] public noncomputable section
namespace Growth.CyclicFibre
open BGT.Gap.Power BGT.Gap.Power.Ratio Finset Real
open Growth.KernelGrowth (at_diameter)
open Growth.SubnormalBound (cyclic_size)
open scoped Pointwise Classical
universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F] {f : G →* F}

/-- A generating set of size the order of the kernel.
    It works also when the quotient is trivial. -/
theorem lift [Finite G] [Finite F] (sf : Function.Surjective f) {g : F}
    (gen : Subgroup.zpowers g = ⊤) :
    ∃ T : Finset G, Subgroup.closure (T:Set G) = ⊤ ∧ (∀ x, x ∈ T ↔ f x = g) ∧
      T.card = Nat.card f.ker ∧
      (Nat.card F:ℝ) ≤ 2*((SimpleGraph.mulCayley (T:Set G)).diam:ℝ)+1 := by
  let _ := Fintype.ofFinite G
  let T : Finset G := univ.filter (fun x => f x = g)
  have mem (x : G) : x ∈ T ↔ f x = g := by simp [T]
  obtain ⟨z,hz⟩ := sf g
  have mz := (mem z).mpr hz
  have im : T.image f = {g} := by
    ext x
    rw [mem_image,mem_singleton]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (mem y).mp hy
    intro h
    rw [h]
    exact ⟨z,mz,hz⟩
  have th : Subgroup.closure (T:Set G) = ⊤ := by
    have v : (Subgroup.closure (T:Set G)).map f = ⊤ := by
      rw [MonoidHom.map_closure,← coe_image,im,coe_singleton,← Subgroup.zpowers_eq_closure,gen]
    apply top_unique
    intro x _
    have fx : f x ∈ (Subgroup.closure (T:Set G)).map f := by rw [v];trivial
    obtain ⟨y,hy,e⟩ := Subgroup.mem_map.mp fx
    have b : z*(y⁻¹*x) ∈ T := by rw [mem,map_mul,map_mul,map_inv,e,inv_mul_cancel,mul_one,hz]
    have a := (Subgroup.closure (T:Set G)).inv_mem (Subgroup.subset_closure mz)
    simpa only [inv_mul_cancel_left,mul_inv_cancel_left] using
      (Subgroup.closure (T:Set G)).mul_mem hy
        ((Subgroup.closure (T:Set G)).mul_mem a (Subgroup.subset_closure b))
  refine ⟨T,th,mem,?_,?_⟩
  · let e : T ≃ f.ker := {
      toFun x := ⟨z⁻¹*x,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,hz,(mem _).mp x.property,inv_mul_cancel])⟩
      invFun y := ⟨z*y,(mem _).mpr (by rw [map_mul,hz,MonoidHom.mem_ker.mp y.property,mul_one])⟩
      left_inv x := Subtype.ext (mul_inv_cancel_left _ _)
      right_inv y := Subtype.ext (inv_mul_cancel_left _ _) }
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  let D : ℝ := (SimpleGraph.mulCayley (T:Set G)).diam
  have sub : (marking T).image f ⊆ marking ({g}:Finset F) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    unfold marking at hx
    rcases mem_insert.mp hx with rfl|h
    · rw [map_one];exact mark_unit _
    rcases mem_union.mp h with k|k
    · exact mark_sub _ (mem_singleton.mpr ((mem _).mp k))
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp k
    rw [map_inv]
    exact mark_inv _ _ (mark_sub _ (mem_singleton.mpr ((mem _).mp hy)))
  have inc : (ball T D).image f ⊆ ball ({g}:Finset F) D := by
    rw [ball,Finset.image_pow,ball]
    exact pow_subset_pow sub (mark_unit _) le_rfl
  have le := diam_of_cover ({g}:Finset F) (show 0 ≤ D by unfold D;positivity) (fun y => by
    obtain ⟨x,rfl⟩ := sf y
    exact inc (mem_image_of_mem _ (at_diameter T th x)))
  rw [coe_singleton] at le
  have h : (Nat.card F:ℝ) ≤ 2*((SimpleGraph.mulCayley ({g}:Set F)).diam:ℝ)+1 := by
    exact_mod_cast cyclic_size gen
  unfold D at le
  linarith only [le,h]

end Growth.CyclicFibre
end

/- The sharp dependence on the size of the initial set for normally
   hereditary families of finite groups. -/
@[expose] public noncomputable section
namespace Growth.GeneratorLoss
open scoped Pointwise
open Real Finset BGT.Gap.Power BGT.Gap.Power.Ratio
open Growth.SubnormalBound (Family height generator_ratio)
open Growth.KernelGrowth (Inherited)
open Growth.AbsoluteFamily (positive split kernel_card)
universe u
variable {G : Type u} [Group G] {P : Family.{u}} {F : ℝ → ℝ}
  {a c C D K R t x y z α s M : ℝ}

/-- One-sided regularity. This follows from monotonicity and
    F(t+u) ≤ K (F(t) + u^(1/α)). We only need nonnegative inputs. -/
structure Regular (α : ℝ) (F : ℝ → ℝ) : Prop where
  one : ∀ {t : ℝ}, 0 ≤ t → 1 ≤ F t
  bound : ∃ K > (0:ℝ), ∀ {t u v : ℝ}, 0 ≤ t → 0 ≤ u → 0 ≤ v → v ≤ t+u →
    F v ≤ K*(F t + u^(1/α))

/-- Test only cyclic quotients of members. -/
def Control (P : Family.{u}) (F : ℝ → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ N : Subgroup G, ∀ [N.Normal], IsCyclic (G ⧸ N) →
      log (Nat.card (G ⧸ N):ℝ) ≤ C * F (log (Nat.card N:ℝ))

def TwoRadius (P : Family.{u}) (α : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
    ∀ r R : ℝ, 1 ≤ r → r ≤ R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      height (R/r) ≤ C*(F (log ((ball A r).card:ℝ)) + (between A r R)^(1/α))

def Diameter (P : Family.{u}) (α : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
      2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
        C*(F (log (A.card:ℝ)) + (log ((Nat.card G:ℝ)/A.card))^(1/α))

theorem log_card_nonneg {n : ℕ} (p : (0:ℝ) < n) : 0 ≤ log (n:ℝ) :=
  log_nonneg (by exact_mod_cast (Nat.cast_pos.mp p))

theorem between_nonneg (A : Finset G) {r R : ℝ} (h : r ≤ R) : 0 ≤ between A r R :=
  log_nonneg ((one_le_div (ball_pos _ _)).mpr (Nat.cast_le.mpr (card_le_card (ball_mono A h))))

theorem height_bound (ap : 0 < α) (cp : 0 < c) (rp : 0 < R) (mp : 1 ≤ M)
    (u : 0 ≤ x) (v : c*(height (R/M))^α < x) :
    height R ≤ (1/c)^(1/α)*x^(1/α) + log M := by
  have h := positive (R/M)
  have w := (lt_div_iff₀ cp).mpr ((mul_comm _ _).le.trans_lt v)
  have e := rpow_lt_rpow (rpow_nonneg h.le α) w (by positivity : 0 < 1/α)
  rw [← rpow_mul h.le,mul_one_div_cancel ap.ne',rpow_one] at e
  rw [← Real.mul_rpow (by positivity : 0 ≤ 1/c) u,one_div,inv_mul_eq_div]
  exact (split rp mp).trans (add_le_add e.le le_rfl)

theorem integer_cap [Finite G] (U : Finset G) (p : 0 ≤ x)
    (lim : ∀ K : Subgroup G, K.IsSubnormal → ∀ N : Subgroup K, ∀ [N.Normal],
      IsCyclic (K ⧸ N) → (∀ z ∈ N, (z:G) ∈ U) → log (Nat.card (K ⧸ N):ℝ) ≤ x) :
    ∃ m : ℕ, 0 < m ∧ Growth.LocalSections.Local U m ∧ log (m:ℝ) ≤ x := by
  have pos : 0 < ⌊exp x⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp p)
  refine ⟨_,pos,?_,(log_le_iff_le_exp (Nat.cast_pos.mpr pos)).mpr (Nat.floor_le (exp_pos _).le)⟩
  intro J sj N _ cyc inside
  apply Nat.le_floor
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mp (lim J sj N cyc inside)

theorem two_radius (inheritance : Inherited P)
    (est : Growth.LocalSections.Estimates.{u} α c) (reg : Regular α F) (ctrl : Control P F) :
    TwoRadius P α F := by
  classical
  obtain ⟨K,kp,k⟩ := reg.bound
  obtain ⟨C,cp,f⟩ := ctrl
  have cc := est.positive
  let Z := (1/c)^(1/α)
  have zp : 0 < Z := by unfold Z; positivity
  refine ⟨Z+C*K+1,by positivity,?_⟩
  intro G _ _ mem A top r R hr rR endpt
  have rp := zero_lt_one.trans_le hr
  have q := div_pos (rp.trans_le rR) rp
  let t := log ((ball A r).card:ℝ)
  let u := between A r R
  let B := F t + u^(1/α)
  have tp : 0 ≤ t := log_card_nonneg (ball_pos _ _)
  have up : 0 ≤ u := between_nonneg A rR
  have fp := reg.one tp
  have bo : 1 ≤ B := fp.trans (le_add_of_nonneg_right (rpow_nonneg up _))
  have bp := zero_lt_one.trans_le bo
  change height (R/r) ≤ (Z+C*K+1)*B
  rcases le_or_gt R (2*r) with sm|big
  · have ub := (div_le_iff₀ rp).mpr sm
    have v : height (R/r) ≤ 1 :=
      max_le le_rfl ((log_le_sub_one_of_pos q).trans (by linarith))
    exact v.trans (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (by positivity)) bo)
  have add : log ((ball A R).card:ℝ) ≤ t + u := by
    unfold t u between
    rw [log_div (ball_pos _ _).ne' (ball_pos _ _).ne']
    linarith
  have lim : ∀ J : Subgroup G, J.IsSubnormal → ∀ N : Subgroup J, ∀ [N.Normal],
      IsCyclic (J ⧸ N) → (∀ z ∈ N, (z:G) ∈ ball A R) → log (Nat.card (J ⧸ N):ℝ) ≤ C*K*B := by
    intro J sj N _ cyc inside
    have np : (0:ℝ) < Nat.card N := Nat.cast_pos.mpr Nat.card_pos
    have bound := (log_le_log np (Nat.cast_le.mpr (kernel_card inside))).trans add
    rw [mul_assoc]
    exact (f (inheritance mem J sj) N cyc).trans
      (mul_le_mul_of_nonneg_left (k tp up (log_card_nonneg np) bound) cp.le)
  obtain ⟨m,pos,b,budget⟩ := integer_cap (ball A R) (by positivity : 0 ≤ C*K*B) lim
  have growth := Growth.LocalSections.relative est.early pos A top b hr big endpt
  have e := height_bound est.exponent cc q (show (1:ℝ) ≤ m by exact_mod_cast pos) up growth
  have v : u^(1/α) ≤ B := le_add_of_nonneg_left (zero_le_one.trans fp)
  rw [add_mul,add_mul,one_mul]
  exact e.trans (le_add_of_le_of_nonneg (add_le_add (mul_le_mul_of_nonneg_left v zp.le) budget) bp.le)

theorem gen_size [Finite G] (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    (0:ℝ) < A.card ∧ (A.card:ℝ) ≤ Nat.card G := by
  classical
  let := Fintype.ofFinite G
  have ne : 0 < A.card := by
    by_contra! z
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero z)
    have bot : (⊥ : Subgroup G) = ⊤ := by simpa [emp] using top
    have f := diam_of_cover A (le_refl (0:ℝ)) (fun x => by
      have mem : x ∈ (⊥ : Subgroup G) := by rw [bot];trivial
      simp [ball,Subgroup.mem_bot.mp mem])
    linarith
  rw [Nat.card_eq_fintype_card]
  exact ⟨Nat.cast_pos.mpr ne,Nat.cast_le.mpr (card_le_univ _)⟩

theorem diameter (ap : 0 < α) (reg : Regular α F) (h : TwoRadius P α F) :
    Diameter P α F := by
  obtain ⟨K,kp,k⟩ := reg.bound
  obtain ⟨C,cp,f⟩ := h
  refine ⟨C*(K+1),by positivity,?_⟩
  intro G _ _ mem A top big
  let Δ : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have le : 1 ≤ Δ := by unfold Δ; linarith
  have g := f mem A top 1 Δ le_rfl le le_rfl
  rw [div_one] at g
  obtain ⟨p,b⟩ := gen_size A top big
  have tp := log_card_nonneg p
  have up := log_nonneg ((one_le_div p).mpr b)
  have v : log ((ball A 1).card:ℝ) ≤ log (A.card:ℝ) + log ((Nat.card G:ℝ)/A.card) := by
    rw [log_div (Nat.cast_pos.mpr Nat.card_pos).ne' p.ne']
    linarith only [ball_le_order A 1]
  have comp := k tp up (log_card_nonneg (ball_pos _ _)) v
  have pow := rpow_le_rpow (between_nonneg A le) (generator_ratio A top big) (by positivity : 0 ≤ 1/α)
  rw [mul_assoc,add_mul,one_mul]
  refine ((le_max_right _ _).trans g).trans (mul_le_mul_of_nonneg_left (add_le_add comp ?_) cp.le)
  exact pow.trans (le_add_of_nonneg_left (zero_le_one.trans (reg.one tp)))

theorem absorb_power (su : s < 1) (cp : 0 < C) (xp : 0 ≤ x) (yp : 1 ≤ y)
    (h : x ≤ C*(y + x^s)) : x ≤ (2*C + (2*C)^(1/(1-s)))*y := by
  have yp' := zero_lt_one.trans_le yp
  rw [add_mul]
  rcases le_or_gt x (2*C*y) with le|gt
  · exact le_add_of_le_of_nonneg le (by positivity)
  have p : 0 < x := lt_trans (by positivity : 0 < 2*C*y) gt
  have comp : x^(1-s) ≤ 2*C := by
    rw [rpow_sub p,rpow_one,div_le_iff₀ (by positivity : 0 < x^s)]
    linarith only [h,gt]
  have t : 0 < 1-s := sub_pos.mpr su
  have pw := rpow_le_rpow (rpow_nonneg xp _) comp (by positivity : 0 ≤ 1/(1-s))
  rw [← rpow_mul xp,mul_one_div_cancel t.ne',rpow_one] at pw
  exact le_add_of_nonneg_of_le (by positivity) (pw.trans (le_mul_of_one_le_right (by positivity) yp))

theorem log_lower {n : ℝ} (np : 0 < n) (le : n ≤ 2*D+1) (xp : 0 ≤ x)
    (diam : 2 < D → log D ≤ x) : log n ≤ log 5 + x := by
  rcases le_or_gt D 2 with sm|big
  · exact (log_le_log np (by linarith : n ≤ 5)).trans (le_add_of_nonneg_right xp)
  have l := log_le_log np (by linarith : n ≤ 5*D)
  rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0) (by linarith : D ≠ 0)] at l
  exact l.trans (add_le_add le_rfl (diam big))

/-- The necessity direction only uses F ≥ 1. No monotonicity or
    regularity is required of the competing bound. -/
theorem necessary (a : 1 < α) (one : ∀ t : ℝ, 0 ≤ t → 1 ≤ F t)
    (h : Diameter P α F) : Control P F := by
  obtain ⟨C,cp,f⟩ := h
  have ap := zero_lt_one.trans a
  have su : 1/α < 1 := (div_lt_one ap).mpr a
  let L := log 5 + C
  have lp : 0 < log 5 := log_pos (by norm_num)
  have l : 0 < L := by unfold L; positivity
  refine ⟨2*L + (2*L)^(1/(1-1/α)),by positivity,?_⟩
  intro G _ _ mem N _ cyc
  obtain ⟨g,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  obtain ⟨T,th,_,size,lower⟩ := Growth.CyclicFibre.lift (QuotientGroup.mk'_surjective N) gen
  rw [QuotientGroup.ker_mk'] at size
  have hp : (0:ℝ) < Nat.card N := Nat.cast_pos.mpr Nat.card_pos
  have np : (0:ℝ) < Nat.card (G ⧸ N) := Nat.cast_pos.mpr Nat.card_pos
  have xp := log_card_nonneg np
  have yp := one _ (log_card_nonneg hp)
  apply absorb_power su l xp yp
  let B := F (log (Nat.card N:ℝ)) + (log (Nat.card (G ⧸ N):ℝ))^(1/α)
  have bo : 1 ≤ B := yp.trans (le_add_of_nonneg_right (rpow_nonneg xp _))
  have bp := zero_lt_one.trans_le bo
  have diam : 2 < ((SimpleGraph.mulCayley (T:Set G)).diam:ℝ) →
      log ((SimpleGraph.mulCayley (T:Set G)).diam:ℝ) ≤ C*B := by
    intro big
    have card : (Nat.card G:ℝ) = (Nat.card (G ⧸ N):ℝ)*Nat.card N := by
      exact_mod_cast Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have d := f mem T th big
    rwa [size,card,mul_div_cancel_right₀ _ hp.ne'] at d
  unfold L
  rw [add_mul]
  exact (log_lower np lower (by positivity) diam).trans
    (add_le_add (le_mul_of_one_le_right lp.le bo) le_rfl)

theorem criterion (inheritance : Inherited P) (a : 1 < α)
    (est : Growth.LocalSections.Estimates.{u} α c) (reg : Regular α F) :
    (Control P F ↔ TwoRadius P α F) ∧ (TwoRadius P α F ↔ Diameter P α F) ∧
    (Diameter P α F ↔ Control P F) := by
  have i := two_radius inheritance est reg
  have j := diameter (P:=P) est.exponent reg
  have k := necessary (P:=P) a (F:=F) (fun _ p => reg.one p)
  exact ⟨⟨i,k ∘ j⟩,⟨j,i ∘ k⟩,⟨k,j ∘ i⟩⟩

end Growth.GeneratorLoss
end

/- Generating sets of prescribed cardinality inside the fibre of a cyclic
   generator. -/
@[expose] public noncomputable section
namespace Growth.SmallFibre
open Finset Real BGT.Gap.Power BGT.Gap.Power.Ratio
open Growth.KernelGrowth (at_diameter)
open scoped Pointwise Classical
universe u
variable {G : Type u} [Group G] [Finite G] {A T : Finset G} {n : ℕ}

theorem twice {K H : Subgroup G} (lt : K < H) :
    2*Nat.card K ≤ Nat.card H := by
  have g := Subgroup.card_lt_of_lt lt
  obtain ⟨d,e⟩ := Subgroup.card_dvd_of_le lt.le
  have pos := Nat.card_pos (α:=K)
  rw [e,mul_comm]
  apply Nat.mul_le_mul_left
  rw [e] at g
  by_contra! small
  have q := Nat.mul_le_mul_left (Nat.card K) (show d ≤ 1 by omega)
  omega

def score (N : Subgroup G) (A : Finset G) :=
  Nat.card (N ⊓ Subgroup.closure (A:Set G) : Subgroup G)

theorem choose_small (N : Subgroup G) (mem : ∀ x ∈ T, ∀ y ∈ T, x*y⁻¹ ∈ N)
    (non : T.Nonempty) (top : Subgroup.closure (T:Set G) = ⊤) :
    ∃ A ⊆ T, A.Nonempty ∧ Subgroup.closure (A:Set G) = ⊤ ∧
      ((A.card:ℝ)-1)*log 2 ≤ log (Nat.card N:ℝ) := by
  let C := T.powerset.filter (fun A => A.Nonempty ∧ 2^A.card ≤ 2*score N A)
  obtain ⟨z,hz⟩ := non
  have seed : {z} ∈ C := by
    unfold C
    rw [mem_filter]
    refine ⟨mem_powerset.mpr (singleton_subset_iff.mpr hz),singleton_nonempty _,?_⟩
    rw [card_singleton,pow_one]
    exact le_mul_of_one_le_right (by decide) (Nat.card_pos (α:=↥(N ⊓ Subgroup.closure (({z}:Finset G):Set G))))
  obtain ⟨A,ha,best⟩ := C.exists_max_image card ⟨_,seed⟩
  obtain ⟨sub,ne,count⟩ := mem_filter.mp ha
  have st := mem_powerset.mp sub
  refine ⟨A,st,ne,?_,?_⟩
  · rw [← top]
    apply le_antisymm (Subgroup.closure_mono st)
    apply (Subgroup.closure_le _).mpr
    intro x hx
    by_contra out
    have nx : x ∉ A := fun h => out (Subgroup.subset_closure h)
    let B := insert x A
    have lt : (N ⊓ Subgroup.closure (A:Set G) : Subgroup G) <
        N ⊓ Subgroup.closure (B:Set G) := by
      refine lt_of_le_not_ge (inf_le_inf_left _ (Subgroup.closure_mono (show (A:Set G) ⊆ B
        from fun _ h => mem_insert_of_mem h))) ?_
      intro inc
      obtain ⟨y,hy⟩ := ne
      let L := Subgroup.closure (B:Set G)
      have mx : x ∈ L := Subgroup.subset_closure (mem_insert_self _ _)
      have my : y ∈ L := Subgroup.subset_closure (mem_insert_of_mem hy)
      have inA := (inc (show x*y⁻¹ ∈ N ⊓ L from ⟨mem x hx y (st hy),L.mul_mem mx (L.inv_mem my)⟩)).2
      have u : y ∈ Subgroup.closure (A:Set G) := Subgroup.subset_closure hy
      exact out (by simpa using (Subgroup.closure (A:Set G)).mul_mem inA u)
    have bc : B.card = A.card+1 := card_insert_of_notMem nx
    have step : 2 * score N A ≤ score N B := twice lt
    have cb : B ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,st⟩),insert_nonempty _ _,?_⟩
      rw [bc,pow_succ,mul_comm]
      exact Nat.mul_le_mul_left 2 (count.trans step)
    have := best B cb
    omega
  have le := Subgroup.card_le_of_le (show (N ⊓ Subgroup.closure (A:Set G) : Subgroup G) ≤ N from inf_le_left)
  have cost : 2^A.card ≤ 2*Nat.card N := count.trans (Nat.mul_le_mul_left 2 le)
  have v : (2:ℝ)^A.card ≤ 2*Nat.card N := by exact_mod_cast cost
  have h := log_le_log (by positivity) v
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Nat.cast_pos.mpr Nat.card_pos).ne'] at h
  linarith

theorem monotone (sub : A ⊆ T) (top : Subgroup.closure (A:Set G) = ⊤) :
    ((SimpleGraph.mulCayley (T:Set G)).diam:ℝ) ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) := by
  have step : marking A ⊆ marking T := by
    unfold marking
    exact insert_subset_insert _ (union_subset_union sub (inv_subset_inv sub))
  apply diam_of_cover T (Nat.cast_nonneg _)
  intro x
  exact pow_subset_pow step (mark_unit T) le_rfl (at_diameter A top x)

theorem prescribed (N : Subgroup G) [N.Normal] (cyc : IsCyclic (G ⧸ N))
    (lb : 1 + log (Nat.card N:ℝ)/log 2 ≤ (n:ℝ)) (ub : n ≤ Nat.card N) :
    ∃ A : Finset G, Subgroup.closure (A:Set G) = ⊤ ∧ A.card = n ∧
      (Nat.card (G ⧸ N):ℝ) ≤ 2*((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)+1 := by
  obtain ⟨g,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  obtain ⟨T,th,mem,size,lower⟩ := Growth.CyclicFibre.lift (QuotientGroup.mk'_surjective N) gen
  rw [QuotientGroup.ker_mk'] at size
  have non := card_pos.mp (show 0 < T.card from size.symm ▸ Nat.card_pos (α:=N))
  have rel : ∀ x ∈ T, ∀ y ∈ T, x*y⁻¹ ∈ N := by
    intro x hx y hy
    rw [← QuotientGroup.ker_mk' N,MonoidHom.mem_ker,map_mul,map_inv,(mem x).mp hx,(mem y).mp hy,mul_inv_cancel]
  obtain ⟨U,sub,_,top,card⟩ := choose_small N rel non th
  have d := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr card
  have un : U.card ≤ n := Nat.cast_le.mp (by linarith only [d,lb] : (U.card:ℝ) ≤ n)
  obtain ⟨A,i,j,c⟩ := exists_subsuperset_card_eq sub un (ub.trans size.ge)
  have ag : Subgroup.closure (A:Set G) = ⊤ := top_unique (by rw [← top];exact Subgroup.closure_mono i)
  have h := monotone j ag
  exact ⟨A,ag,c,by linarith only [lower,h]⟩

end Growth.SmallFibre
end

/- A monotone dependence on the marking may have jumps.
   Taking its greatest one-sided Hölder minorant preserves the metric
   estimates for families closed under normal subgroups. -/
@[expose] public noncomputable section
namespace Growth.SmallFibre
open Real Growth.GeneratorLoss
open Growth.SubnormalBound (Family generator_ratio)
open Growth.KernelGrowth (Inherited)
open BGT.Gap.Power BGT.Gap.Power.Ratio Finset
open scoped Pointwise
universe u
variable {F : ℝ → ℝ} {P : Family.{u}} {α c h x y t s C K : ℝ}

def cost (s : ℝ) (F : ℝ → ℝ) (h t : ℝ) := F t + (max 0 (h-t))^s

def envelope (α : ℝ) (F : ℝ → ℝ) (h : ℝ) :=
  sInf (cost (1/α) F h '' Set.Ici 0)

theorem inf_le (one : ∀ t, 0 ≤ t → 1 ≤ F t) (tp : 0 ≤ t) :
    envelope α F h ≤ cost (1/α) F h t := by
  apply csInf_le _ (Set.mem_image_of_mem _ tp)
  refine ⟨1,?_⟩
  rintro _ ⟨z,zp,rfl⟩
  exact (one z zp).trans (le_add_of_nonneg_right (rpow_nonneg (le_max_left _ _) _))

theorem inf_lower (low : ∀ t, 0 ≤ t → x ≤ cost (1/α) F h t) :
    x ≤ envelope α F h := by
  refine le_csInf ⟨_,Set.mem_image_of_mem _ (show (0:ℝ) ∈ Set.Ici 0 from le_rfl)⟩ ?_
  rintro _ ⟨z,zp,rfl⟩
  exact low z zp

theorem minorant (one : ∀ t, 0 ≤ t → 1 ≤ F t) (ap : 0 < α) (tp : 0 ≤ t) :
    envelope α F t ≤ F t := by
  have v := inf_le (h:=t) (α:=α) one tp
  simpa only [cost,sub_self,max_self,Real.zero_rpow (by positivity : 1/α ≠ 0),add_zero] using v

theorem increments (a : 1 < α) (one : ∀ t, 0 ≤ t → 1 ≤ F t)
    (xp : 0 ≤ x) (le : y ≤ h + x) :
    envelope α F y ≤ envelope α F h + x^(1/α) := by
  have ap := zero_lt_one.trans a
  have sp : 0 ≤ 1/α := by positivity
  have su : 1/α ≤ 1 := (div_le_one ap).mpr a.le
  apply sub_le_iff_le_add.mp
  apply inf_lower
  intro t tp
  have z : 0 ≤ max 0 (h-t) := le_max_left _ _
  have b : max 0 (y-t) ≤ max 0 (h-t) + x :=
    max_le (add_nonneg z xp) (by linarith only [le,le_max_right (0:ℝ) (h-t)])
  have v := (rpow_le_rpow (le_max_left _ _) b sp).trans (Real.rpow_add_le_add_rpow z xp sp su)
  apply sub_le_iff_le_add.mpr
  refine (inf_le one tp).trans ?_
  unfold cost
  rw [add_assoc]
  exact add_le_add le_rfl v

theorem regular (a : 1 < α) (one : ∀ t, 0 ≤ t → 1 ≤ F t) :
    Regular α (envelope α F) := by
  refine ⟨?_,1,by norm_num,?_⟩
  · intro h _
    apply inf_lower
    exact fun t tp => (one t tp).trans (le_add_of_nonneg_right (rpow_nonneg (le_max_left _ _) _))
  intro t u v _ up _ le
  rw [one_mul]
  exact increments a one up le

def shift (F : ℝ → ℝ) (t : ℝ) := F (t + log 3)

theorem shifted (a : 1 < α) (mono : MonotoneOn F (Set.Ici 0))
    (h : TwoRadius P α F) : Diameter P α (shift F) := by
  classical
  have ap := zero_lt_one.trans a
  obtain ⟨C,cp,f⟩ := h
  refine ⟨C,cp,?_⟩
  intro G _ _ mem A top big
  let D : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have le : 1 ≤ D := by unfold D;linarith
  have g := f mem A top 1 D le_rfl le le_rfl
  rw [div_one] at g
  obtain ⟨p,_⟩ := gen_size A top big
  have ub : ((ball A 1).card:ℝ) ≤ (A.card:ℝ)*3 := by
    have x : (marking A).card ≤ A.card*3 := by
      unfold marking
      have l := Finset.card_insert_le (1:G) (A ∪ A⁻¹)
      have b := card_union_le A A⁻¹
      have v := card_inv_le (s:=A)
      have q := Nat.cast_pos.mp p
      omega
    have e : ball A 1 = marking A := by simp [ball]
    rw [e]
    exact_mod_cast x
  have b := log_le_log (ball_pos A 1) ub
  rw [Real.log_mul p.ne' (by norm_num : (3:ℝ) ≠ 0)] at b
  have q := log_card_nonneg (ball_pos A 1)
  have l := mono q (q.trans b) b
  have r := rpow_le_rpow (between_nonneg A le) (generator_ratio A top big)
    (by positivity : 0 ≤ 1/α)
  exact ((le_max_right _ _).trans g).trans (mul_le_mul_of_nonneg_left (add_le_add l r) cp.le)

theorem shifted_self (mono : MonotoneOn F (Set.Ici 0))
    (h : Diameter P α F) : Diameter P α (shift F) := by
  obtain ⟨C,cp,f⟩ := h
  refine ⟨C,cp,?_⟩
  intro G _ _ mem A top big
  have p := log_card_nonneg (gen_size A top big).1
  have b := le_add_of_nonneg_right (a:=log (A.card:ℝ)) (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  have r := mono p (p.trans b) b
  exact (f mem A top big).trans (mul_le_mul_of_nonneg_left (add_le_add r le_rfl) cp.le)

/-- One may use the entire fibre or a sufficiently large subset of it. -/
def Samples (P : Family.{u}) (α C : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ {G : Type u} [Group G] [Finite G], P G →
    ∀ N : Subgroup G, ∀ [N.Normal], IsCyclic (G ⧸ N) →
      ∀ n : ℕ, 0 < n → n ≤ Nat.card N →
        (n = Nat.card N ∨ 1 + log (Nat.card N:ℝ)/log 2 ≤ (n:ℝ)) →
        log (Nat.card (G ⧸ N):ℝ) ≤ C *
          (F (log (n:ℝ) + log 3) + (log (Nat.card N:ℝ)-log (n:ℝ))^(1/α))

theorem samples (a : 1 < α) (one : ∀ t, 0 ≤ t → 1 ≤ F t)
    (h : Diameter P α (shift F)) : ∃ C > (0:ℝ), Samples P α C F := by
  obtain ⟨C,cp,f⟩ := h
  have ap := zero_lt_one.trans a
  have sp : 0 ≤ 1/α := by positivity
  have su : 1/α < 1 := (div_lt_one ap).mpr a
  let L := log 5 + C
  have lp : 0 < log 5 := log_pos (by norm_num)
  have l : 0 < L := by unfold L; positivity
  refine ⟨2*L + (2*L)^(1/(1-1/α)),by positivity,?_⟩
  intro G _ _ mem N _ cyc n pos size lb
  obtain ⟨A,gen,card,low⟩ : ∃ A : Finset G, Subgroup.closure (A:Set G) = ⊤ ∧ A.card = n ∧
      (Nat.card (G ⧸ N):ℝ) ≤ 2*((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)+1 := by
    rcases lb with eq|lb
    · obtain ⟨g,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
      obtain ⟨T,th,_,num,lo⟩ := Growth.CyclicFibre.lift (QuotientGroup.mk'_surjective N) gen
      rw [QuotientGroup.ker_mk'] at num
      exact ⟨T,th,num.trans eq.symm,lo⟩
    exact prescribed N cyc lb size
  have hp : (0:ℝ) < Nat.card N := Nat.cast_pos.mpr Nat.card_pos
  have qp : (0:ℝ) < Nat.card (G ⧸ N) := Nat.cast_pos.mpr Nat.card_pos
  have np : (0:ℝ) < n := Nat.cast_pos.mpr pos
  have xp := log_card_nonneg qp
  have yp := sub_nonneg.mpr (log_le_log np (Nat.cast_le.mpr size))
  let x := log (Nat.card (G ⧸ N):ℝ)
  let z := log (Nat.card N:ℝ)-log (n:ℝ)
  let y := F (log (n:ℝ) + log 3) + z^(1/α)
  have yo : 1 ≤ y := (one _ (add_nonneg (log_card_nonneg np) (log_nonneg (by norm_num)))).trans
    (le_add_of_nonneg_right (rpow_nonneg yp _))
  have b : 1 ≤ y + x^(1/α) := yo.trans (le_add_of_nonneg_right (rpow_nonneg xp _))
  apply absorb_power su l xp yo
  have diam : 2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤ C*(y+x^(1/α)) := by
    intro big
    have cnt : (Nat.card G:ℝ) = (Nat.card (G ⧸ N):ℝ)*Nat.card N := by
      exact_mod_cast Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have e : log ((Nat.card G:ℝ)/A.card) = z+x := by
      unfold z x
      rw [cnt,card,Real.log_div (by positivity) np.ne',Real.log_mul qp.ne' hp.ne']
      ring
    have v := f mem A gen big
    rw [e,card,shift] at v
    unfold y
    rw [add_assoc]
    exact v.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_add_le_add_rpow yp xp sp su.le)) cp.le)
  unfold L
  rw [add_mul]
  have bp := zero_lt_one.trans_le b
  exact (log_lower qp low (by positivity) diam).trans
    (add_le_add (le_mul_of_one_le_right lp.le b) le_rfl)

/-- A fibre size that can be used when the requested log size is at least
    half that of the kernel. -/
theorem select_size {m : ℕ} (p : 0 < m) (big : 200 ≤ log (m:ℝ))
    (tbig : log (m:ℝ) ≤ 2*t) :
    ∃ n : ℕ, 0 < n ∧ n ≤ m ∧ 1 + log (m:ℝ)/log 2 ≤ (n:ℝ) ∧
      log (n:ℝ)+log 3 ≤ t ∧ log (m:ℝ)-log (n:ℝ) ≤ max 0 (log (m:ℝ)-t) + log 6 := by
  let v := min (log (m:ℝ)) t
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr p
  have lo : log (m:ℝ)/2 ≤ v := le_min (by linarith) (by linarith)
  have sp : 100 ≤ v := by linarith only [lo,big]
  have high : 12*log (m:ℝ) ≤ exp v := by
    have e := Real.add_one_le_exp (v/2)
    have eq : exp v = exp (v/2) * exp (v/2) := by rw [← exp_add];congr 1;ring
    have r : (v/2+1)*(v/2+1) ≤ exp (v/2)*exp (v/2) :=
      mul_self_le_mul_self (by linarith) e
    nlinarith only [lo,sp,eq,r]
  let n := ⌊exp v / 3⌋₊
  have le : (n:ℝ) ≤ exp v / 3 := Nat.floor_le (by positivity)
  have ge : exp v / 3 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have np : 0 < (n:ℝ) := by linarith
  have ub : exp v ≤ m := (le_log_iff_exp_le mp).mp (min_le_left _ _)
  refine ⟨n,Nat.cast_pos.mp np,Nat.cast_le.mp (by linarith : (n:ℝ) ≤ m),?_,?_,?_⟩
  · have lp : (1:ℝ)/2 ≤ log 2 := by
      linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have d := div_le_div_of_nonneg_left (show 0 ≤ log (m:ℝ) by linarith)
      (by norm_num : (0:ℝ) < 1/2) lp
    linarith
  · rw [← Real.log_mul np.ne' (by norm_num : (3:ℝ) ≠ 0)]
    exact ((log_le_iff_le_exp (by positivity)).mpr
      (show (n:ℝ)*3 ≤ exp v by linarith)).trans (min_le_right _ _)
  have b : v ≤ log (n:ℝ)+log 6 := by
    rw [← Real.log_mul np.ne' (by norm_num : (6:ℝ) ≠ 0)]
    exact (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  rcases le_total (log (m:ℝ)) t with h|h
  · rw [show v = log (m:ℝ) from min_eq_left h] at b
    linarith only [b,le_max_left (0:ℝ) (log (m:ℝ)-t)]
  rw [show v = t from min_eq_right h] at b
  linarith only [b,le_max_right (0:ℝ) (log (m:ℝ)-t)]

theorem fit {m : ℕ} (mp : 0 < m) (a : 1 < α)
    (one : ∀ t, 0 ≤ t → 1 ≤ F t) (mono : MonotoneOn F (Set.Ici 0))
    (kp : 0 < K) (bound : ∀ t, 0 ≤ t → F t ≤ K * (1 + t^(1/α)))
    (cp : 0 < C) (tp : 0 ≤ t)
    (h : ∀ n : ℕ, 0 < n → n ≤ m → (n = m ∨ 1 + log (m:ℝ)/log 2 ≤ (n:ℝ)) →
        x ≤ C * (F (log (n:ℝ) + log 3) + (log (m:ℝ)-log (n:ℝ))^(1/α))) :
    x ≤ C * (K*(1 + 205^(1/α)) + (1+(log 6)^(1/α))) * cost (1/α) F (log (m:ℝ)) t := by
  have ap := zero_lt_one.trans a
  have sp : 0 < 1/α := by positivity
  have su : 1/α ≤ 1 := (div_le_one ap).mpr a.le
  have lp : 0 ≤ log 3 := log_nonneg (by norm_num)
  have zp : 0 ≤ log 6 := log_nonneg (by norm_num)
  have yp := log_card_nonneg (Nat.cast_pos.mpr mp)
  let y := log (m:ℝ)
  let z := max 0 (y-t)
  let B := cost (1/α) F y t
  have np : 0 ≤ z := le_max_left _ _
  have lo : y-t ≤ z := le_max_right _ _
  have bo : 1 ≤ B := (one t tp).trans (le_add_of_nonneg_right (rpow_nonneg np _))
  have bp := zero_lt_one.trans_le bo
  have v : z^(1/α) ≤ B := le_add_of_nonneg_left (zero_le_one.trans (one t tp))
  change x ≤ C * (K*(1 + 205^(1/α)) + (1+(log 6)^(1/α))) * B
  rw [mul_assoc,add_mul]
  by_cases large : 200 ≤ y ∧ y ≤ 2*t
  · obtain ⟨n,p,l,lb,u,d⟩ := select_size mp large.1 large.2
    have g := h n p l (Or.inr lb)
    have nn := log_card_nonneg (Nat.cast_pos.mpr p)
    have le := mono (add_nonneg nn lp) tp u
    have q : 0 ≤ y - log (n:ℝ) :=
      sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr l))
    have pow := (rpow_le_rpow q d sp.le).trans (Real.rpow_add_le_add_rpow np zp sp.le su)
    refine g.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) cp.le)
    rw [add_mul,one_mul]
    have f : F (log (n:ℝ) + log 3) + (y-log (n:ℝ))^(1/α) ≤ B + (log 6)^(1/α) := by
      change _ ≤ F t + z^(1/α) + (log 6)^(1/α)
      rw [add_assoc]
      exact add_le_add le pow
    exact f.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) bo))
  have h0 := h m mp le_rfl (Or.inl rfl)
  rw [sub_self,zero_rpow sp.ne',add_zero] at h0
  have u : y + log 3 ≤ 205 * max 1 z := by
    have j := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    have k := le_max_left (1:ℝ) z
    have r := le_max_right (1:ℝ) z
    rcases lt_or_ge y 200 with sm|big
    · linarith only [sm,j,k]
    have gt : 2*t < y := lt_of_not_ge (fun le => large ⟨big,le⟩)
    linarith only [gt,j,k,r,lo]
  have m1 : (max 1 z)^(1/α) ≤ B := by
    rcases le_total 1 z with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h,one_rpow]
  have e := rpow_le_rpow (add_nonneg yp lp) u sp.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 205) (zero_le_one.trans (le_max_left _ _))] at e
  refine h0.trans (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg ?_ (by positivity)) cp.le)
  rw [mul_assoc,add_mul,one_mul]
  exact (bound _ (add_nonneg yp lp)).trans (mul_le_mul_of_nonneg_left (add_le_add bo
    (e.trans (mul_le_mul_of_nonneg_left m1 (by positivity)))) kp.le)

theorem required (a : 1 < α)
    (one : ∀ t, 0 ≤ t → 1 ≤ F t) (mono : MonotoneOn F (Set.Ici 0))
    (kp : 0 < K) (bound : ∀ t, 0 ≤ t → F t ≤ K * (1 + t^(1/α)))
    (h : Diameter P α (shift F)) : Control P (envelope α F) := by
  obtain ⟨C,cp,f⟩ := samples a one h
  let W := C * (K*(1 + 205^(1/α)) + (1+(log 6)^(1/α)))
  have zp : 0 < log 6 := log_pos (by norm_num)
  have wp : 0 < W := by unfold W; positivity
  refine ⟨W,wp,?_⟩
  intro G _ _ mem N _ cyc
  rw [mul_comm W,← div_le_iff₀ wp]
  apply inf_lower
  intro t tp
  rw [div_le_iff₀ wp,mul_comm _ W]
  exact fit Nat.card_pos a one mono kp bound cp tp (f mem N cyc)

theorem criterion (cl : Inherited P) (a : 1 < α)
    (est : Growth.LocalSections.Estimates.{u} α c)
    (one : ∀ t, 0 ≤ t → 1 ≤ F t) (mono : MonotoneOn F (Set.Ici 0))
    (kp : 0 < K) (bound : ∀ t, 0 ≤ t → F t ≤ K * (1 + t^(1/α))) :
    (TwoRadius P α F ↔ Control P (envelope α F)) ∧
    (Diameter P α F ↔ Control P (envelope α F)) := by
  have ap := zero_lt_one.trans a
  have need := required (P:=P) a one mono kp bound
  have reg := regular a one
  refine ⟨⟨fun h => need (shifted a mono h),?_⟩,⟨fun h => need (shifted_self mono h),?_⟩⟩
  · intro b
    obtain ⟨C,cp,f⟩ := two_radius cl est reg b
    refine ⟨C,cp,?_⟩
    intro G _ _ mem A top r R hr le endpt
    have e := minorant one ap (log_card_nonneg (ball_pos A r))
    exact (f mem A top r R hr le endpt).trans (mul_le_mul_of_nonneg_left (add_le_add e le_rfl) cp.le)
  intro b
  obtain ⟨C,cp,f⟩ := diameter ap reg (two_radius cl est reg b)
  refine ⟨C,cp,?_⟩
  intro G _ _ mem A top big
  have e := minorant one ap (log_card_nonneg (gen_size A top big).1)
  exact (f mem A top big).trans (mul_le_mul_of_nonneg_left (add_le_add e le_rfl) cp.le)

end Growth.SmallFibre
end
