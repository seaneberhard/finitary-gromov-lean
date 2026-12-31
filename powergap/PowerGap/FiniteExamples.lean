/- Affine groups and metabelian families with prescribed growth thresholds.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiniteQuotients
public import Mathlib.Data.Nat.Prime.Infinite
public import PowerGap.FiniteFamilies
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.CharP.Two
public import PowerGap.FiniteProfiles

/- The affine example over a finite field.
   The proof uses Mathlib's simplicity theorem for the projective special
   linear group. The proof of the elementary field condition follows
   LinearAlgebra.Projectivization.PSL.PSL2. -/
@[expose] public noncomputable section
namespace Growth.AffinePlane
open Growth.KernelGrowth Growth.SubnormalBound Matrix Multiplicative SemidirectProduct
open scoped MatrixGroups commutatorElement
universe u
variable {E : Type u} [Field E] {p m : ℕ} {α β d : ℝ}

abbrev V (E : Type u) := Fin 2 → E

def action (E : Type u) [Field E] : SL(2,E) →* MulAut (Multiplicative (V E)) :=
  (MulAutMultiplicative (V E)).symm.toMonoidHom.comp
    (DistribMulAction.toAddAut SL(2,E) (V E))

abbrev Aff (E : Type u) [Field E] := Multiplicative (V E) ⋊[action E] SL(2,E)

theorem finite_affine [Finite E] : Finite (Aff E) :=
  Finite.of_equiv (Multiplicative (V E) × SL(2,E)) SemidirectProduct.equivProd.symm

theorem matrix_with_column (x : V E) (ne : x ≠ 0) :
    ∃ g : SL(2,E), g • (Pi.single 0 1 : V E) = x := by
  have cop : IsCoprime (x 0) (x 1) := by
    by_cases a : x 0 = 0
    · have b : x 1 ≠ 0 := by
        intro e
        apply ne
        funext i
        fin_cases i
        · exact a
        exact e
      exact ⟨0,(x 1)⁻¹,by simp [b]⟩
    exact ⟨(x 0)⁻¹,0,by simp [a]⟩
  obtain ⟨g,h,k⟩ := cop.exists_SL2_col 0
  refine ⟨g,?_⟩
  rw [Matrix.SpecialLinearGroup.smul_def,Matrix.smul_eq_mulVec,Matrix.mulVec_single_one]
  funext i
  fin_cases i
  · exact h
  exact k

theorem linear_orbit (x y : Multiplicative (V E)) (nx : x ≠ 1) (ny : y ≠ 1) :
    ∃ g : SL(2,E), action E g x = y := by
  obtain ⟨a,ha⟩ := matrix_with_column (E:=E) x.toAdd (fun e => nx (congrArg ofAdd e))
  obtain ⟨b,hb⟩ := matrix_with_column (E:=E) y.toAdd (fun e => ny (congrArg ofAdd e))
  refine ⟨b*a⁻¹,?_⟩
  change ofAdd ((b*a⁻¹) • x.toAdd) = y
  rw [mul_smul,← ha,inv_smul_smul,hb,ofAdd_toAdd]

def proj (E : Type u) [Field E] : Aff E →* SL(2,E) := rightHom

theorem comm_kernel :
    ∀ x ∈ (proj E).ker, ∀ y ∈ (proj E).ker, x*y = y*x := by
  intro x hx y hy
  rw [proj,← SemidirectProduct.range_inl_eq_ker_rightHom] at hx hy
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [← map_mul,← map_mul,mul_comm u v]

theorem width_one : Width (proj E).ker 1 := by
  apply transitive
  intro x hx nx y hy ny
  rw [proj,← SemidirectProduct.range_inl_eq_ker_rightHom] at hx hy
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨g,h⟩ := linear_orbit u v (by rintro rfl;exact nx (map_one _))
    (by rintro rfl;exact ny (map_one _))
  refine ⟨inr g,?_⟩
  simpa only [h,map_inv] using (SemidirectProduct.inl_aut (φ:=action E) g u).symm

theorem projective_bound [Finite E] (large : 4 ≤ Nat.card E) : Bound PSL(2,E) 1 := by
  obtain ⟨x,hx⟩ : IsCyclic Eˣ := by infer_instance
  have cond : ∃ a : E, a ≠ 0 ∧ a^2 ≠ 1 := by
    refine ⟨x,Units.ne_zero x,fun h => ?_⟩
    grw [Nat.card_eq_card_units_add_one E,← orderOf_eq_card_of_forall_mem_zpowers hx,
      orderOf_le_of_pow_eq_one zero_lt_two (Units.ext <| by simpa using h)] at large
    omega
  have simple := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple large
  have : Group.IsPerfect PSL(2,E) := ⟨SL2Simple.PSL_commutator_eq_top cond⟩
  apply one_iff.mpr
  intro K s
  rcases s.eq_bot_or_top_of_isSimpleGroup simple with rfl|rfl <;> infer_instance

theorem center_bound : Bound (Subgroup.center SL(2,E)) 2 := by
  let e : Subgroup.center SL(2,E) ≃* rootsOfUnity (max (Fintype.card (Fin 2)) 1) E :=
    Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity
  intro K _ x _
  have x2 : x^2 = 1 := by
    apply e.injective
    rw [map_pow,map_one]
    apply Subtype.ext
    have h := (mem_rootsOfUnity _ _).mp (e x).property
    simpa using h
  exact ⟨2,by decide,le_rfl,by rw [x2];exact Subgroup.one_mem _⟩

theorem linear_bound [Finite E] (large : 4 ≤ Nat.card E) : Bound SL(2,E) 2 :=
  quotient_extension (center_bound (E:=E)) (projective_bound large)

theorem affine_test [Finite E] (large : 4 ≤ Nat.card E) (est : Estimates.{u} α d) :
    Test (Aff E) α d 14 :=
  Growth.KernelGrowth.transfer (f:=proj E) (L:=1) (m:=2) est (by decide)
    (linear_bound large) (rightHom_surjective (φ:=action E))
    (comm_kernel (E:=E)) (width_one (E:=E))

theorem affine_estimates [Finite E] (large : 4 ≤ Nat.card E) (est : Estimates.{u} α d)
    (ab : α ≤ β) : Ordinary (Aff E) α (adjusted β d 14) := by
  have := finite_affine (E:=E)
  exact test_ordinary est ab (by decide : 0 < 14) (affine_test large est)

theorem translation_order (E : Type u) [Field E] [CharP E p] (b : Bound (Aff E) m) : p ≤ m := by
  let K := (proj E).ker
  let i : Multiplicative (V E) →* Aff E := inl
  let v : V E := fun _ => 1
  have k : i (ofAdd v) ∈ K := MonoidHom.mem_ker.mpr (rightHom_inl _)
  obtain ⟨n,np,nm,h⟩ := b K (Subgroup.Normal.isSubnormal inferInstance) _ k
  have z : ⁅K,K⁆ ≤ ⊥ := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    rw [Subgroup.mem_bot,commutatorElement_def,comm_kernel x hx y hy,
      mul_assoc y x,mul_inv_cancel,mul_one,mul_inv_cancel]
  have e := Subgroup.mem_bot.mp (z h)
  rw [← map_pow,← ofAdd_nsmul] at e
  have inj : Function.Injective i := SemidirectProduct.inl_injective
  have a : n • v = 0 :=
    ofAdd.injective (inj (e.trans (map_one i).symm))
  have l : (n:E) = 0 := by simpa [v] using congrFun a 0
  exact (Nat.le_of_dvd np ((CharP.cast_eq_zero_iff E p n).mp l)).trans nm

theorem prime_example (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (est : Estimates.{0} α d) (ab : α ≤ β) :
    Ordinary (Aff (ZMod p)) α (adjusted β d 14) ∧ ∀ m, Bound (Aff (ZMod p)) m → p ≤ m := by
  have big : 4 ≤ Nat.card (ZMod p) := by rw [Nat.card_eq_fintype_card,ZMod.card];omega
  exact ⟨affine_estimates big est ab,fun _ => translation_order _⟩

universe v
variable {F : Type v} [Group F]

theorem all_quotients [Finite E] (big : 4 ≤ Nat.card E)
    (est : Estimates.{u} α d) (ab : α ≤ β)
    [Finite F] {f : Aff E →* F} (sf : Function.Surjective f) :
    Ordinary F α (adjusted β d 14) := by
  have := finite_affine (E:=E)
  exact test_ordinary est ab (by decide : 0 < 14) (quotient_test sf (affine_test big est))

def family : Family.{0} := fun G _ =>
  ∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧
    ∃ f : Aff (ZMod p) →* G, Function.Surjective f

theorem closed_quotient {G H : Type} [Group G] [Group H] (h : family G)
    (f : G →* H) (sf : Function.Surjective f) : family H := by
  obtain ⟨p,t,big,g,sg⟩ := h
  exact ⟨p,t,big,f.comp g,sf.comp sg⟩

theorem unbounded (m : ℕ) : ¬ UniformBound family m := by
  intro h
  obtain ⟨p,le,pr⟩ := Nat.exists_infinite_primes (m+5)
  have t : Fact p.Prime := ⟨pr⟩
  have := finite_affine (E:=ZMod p)
  have v : family (Aff (ZMod p)) := ⟨p,t,by omega,MonoidHom.id _,Function.surjective_id⟩
  have u : p ≤ m := translation_order _ (h v)
  omega

theorem full_range
    (input : ∀ β : ℝ, 0 < β → β < 4 →
       ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{0} α d) :
    FullRange family := by
  intro β pos up
  obtain ⟨d,dp,est⟩ := input β pos up
  refine ⟨adjusted β d 14,adjust_pos dp (by decide),?_⟩
  intro α ap ab G _ _ h
  obtain ⟨p,t,hp,f,sf⟩ := h
  have big : 4 ≤ Nat.card (ZMod p) := by rw [Nat.card_eq_fintype_card,ZMod.card];omega
  exact all_quotients big (est α ap ab) ab sf

end Growth.AffinePlane
end

/- A normally hereditary family containing affine groups with scalar action. -/
@[expose] public noncomputable section
namespace Growth.BinaryKernel
open Growth.KernelGrowth (Inherited)
open Growth.SubnormalBound (Family)
open Real Subgroup
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {V K N : Subgroup G}
    {C : ℝ} {F : ℝ → ℝ}

/-- All the commutators lie in an elementary abelian two-group V.
    Every nonidentity element of the quotient acts without a fixed point
    on the nonidentity elements of V. -/
structure Model (V : Subgroup G) : Prop where
  square : ∀ x ∈ V, x^2 = 1
  abelian : ∀ x ∈ V, ∀ y ∈ V, x*y=y*x
  quotient : ∀ x y : G, ⁅x,y⁆ ∈ V
  onto : ∀ x ∉ V, ∀ z ∈ V, ∃ y ∈ V, ⁅x,y⁆ = z

def family (C : ℝ) (F : ℝ → ℝ) : Family.{u} := fun G _ =>
  Finite G ∧ ∃ V : Subgroup G, Model V ∧
    log (Nat.card G:ℝ) ≤ log (Nat.card V:ℝ) + C*F (log (Nat.card V:ℝ))

theorem metabelian (h : family C F G) :
    ⁅commutator G,commutator G⁆ = ⊥ := by
  obtain ⟨_,V,b,_⟩ := h
  have inc : commutator G ≤ V := commutator_le.mpr (fun x _ y _ => b.quotient x y)
  apply bot_unique
  apply commutator_le.mpr
  intro x hx y hy
  rw [Subgroup.mem_bot,commutatorElement_def,b.abelian x (inc hx) y (inc hy)]
  group

theorem includes (b : Model V) (s : K.IsSubnormal) {x : G} (hx : x ∈ K)
    (out : x ∉ V) : V ≤ K := by
  induction s with
  | top => exact le_top
  | step H J le _ n ih =>
    have bnd : ⁅H,J⁆ ≤ H :=
      le_normalizer_iff_commutator_le_left.mp ((Subgroup.normal_subgroupOf_iff_le_normalizer le).mp n)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := b.onto x out z hz
    exact bnd (commutator_mem_commutator hx (ih (le hx) hy))

theorem restrict (b : Model V) (s : K.IsSubnormal) : Model (V.subgroupOf K) := by
  refine ⟨fun x hx => Subtype.ext (b.square x hx),fun x hx y hy =>
    Subtype.ext (b.abelian x hx y hy),fun x y => b.quotient x y,?_⟩
  intro x out z hz
  obtain ⟨y,hy,e⟩ := b.onto x out z hz
  exact ⟨⟨y,includes b s x.property out hy⟩,hy,Subtype.ext e⟩

theorem inherited (cp : 0 < C) (one : ∀ t : ℝ, 0 ≤ t → 1 ≤ F t) :
    Inherited (family.{u} C F) := by
  intro G _ _ h K s
  obtain ⟨_,V,b,e⟩ := h
  refine ⟨inferInstance,V.subgroupOf K,restrict b s,?_⟩
  by_cases le : K ≤ V
  · have eq : V.subgroupOf K = ⊤ := top_unique (fun x _ => le x.property)
    rw [eq,Nat.card_congr (Subgroup.topEquiv (G:=K)).toEquiv]
    exact le_add_of_nonneg_right (mul_nonneg cp.le (zero_le_one.trans
      (one _ (log_nonneg (by exact_mod_cast (Nat.card_pos (α:=K)))))))
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp (show ¬(K:Set G) ⊆ V from le)
  have inc := includes b s hx out
  have count : Nat.card (V.subgroupOf K) = Nat.card V :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inc).toEquiv
  rw [count]
  exact (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (Subgroup.card_le_card_group _))).trans e

theorem cyclic_small [Finite G] (exp : ∀ x : G, x^2 = 1)
    (N : Subgroup G) [N.Normal] (cyc : IsCyclic (G ⧸ N)) : Nat.card (G ⧸ N) ≤ 2 := by
  obtain ⟨g,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N g
  rw [← orderOf_eq_card_of_zpowers_eq_top gen]
  exact orderOf_le_of_pow_eq_one zero_lt_two (by rw [← map_pow,exp,map_one])

theorem cyclic_large (b : Model V) (out : ∃ x : G, x ∉ V)
    (N : Subgroup G) [N.Normal] (cyc : IsCyclic (G ⧸ N)) : V ≤ N := by
  have : IsMulCommutative (G ⧸ N) := IsCyclic.isMulCommutative
  have v : commutator G ≤ N := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp this
  obtain ⟨x,h⟩ := out
  intro z hz
  obtain ⟨y,_,rfl⟩ := b.onto x h z hz
  exact v (commutator_mem_commutator (mem_top x) (mem_top y))

theorem cyclic [Finite G] (cp : 0 < C) (one : ∀ t : ℝ, 0 ≤ t → 1 ≤ F t)
    (mono : MonotoneOn F (Set.Ici 0)) (h : family C F G)
    (N : Subgroup G) [N.Normal] (cyc : IsCyclic (G ⧸ N)) :
    log (Nat.card (G ⧸ N):ℝ) ≤ (C+1)*F (log (Nat.card N:ℝ)) := by
  obtain ⟨_,V,b,e⟩ := h
  have np : (0:ℝ) < Nat.card N := Nat.cast_pos.mpr Nat.card_pos
  have qp : (0:ℝ) < Nat.card (G ⧸ N) := Nat.cast_pos.mpr Nat.card_pos
  have nn : 0 ≤ log (Nat.card N:ℝ) := log_nonneg (by exact_mod_cast (Nat.card_pos (α:=N)))
  have p := one _ nn
  have fp := zero_lt_one.trans_le p
  rw [add_mul,one_mul]
  by_cases out : ∃ x : G, x ∉ V
  · have inc := cyclic_large b out N cyc
    have bound : log (Nat.card V:ℝ) ≤ log (Nat.card N:ℝ) :=
      log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (Subgroup.card_le_of_le inc))
    have vn : 0 ≤ log (Nat.card V:ℝ) := log_nonneg (by exact_mod_cast (Nat.card_pos (α:=V)))
    have t := mul_le_mul_of_nonneg_left (mono vn nn bound) cp.le
    have card : (Nat.card G:ℝ) = (Nat.card (G ⧸ N):ℝ)*Nat.card N := by
      exact_mod_cast Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [card,Real.log_mul qp.ne' np.ne'] at e
    linarith only [e,bound,t,fp]
  push Not at out
  have le : (Nat.card (G ⧸ N):ℝ) ≤ 2 := by exact_mod_cast (cyclic_small (fun x => b.square x (out x)) N cyc)
  have small := (log_le_log qp le).trans (log_le_sub_one_of_pos (by norm_num))
  exact le_add_of_nonneg_of_le (by positivity) (by linarith only [p,small])

end Growth.BinaryKernel
end

/- Sharp examples from scalar multiplication over fields of characteristic two. -/
@[expose] public noncomputable section
namespace Growth.BinaryKernel
open Real Multiplicative SemidirectProduct
open scoped commutatorElement
universe u
variable (E : Type u) [Field E] (k : ℕ)

abbrev Space := Fin k → E

def scalar : Eˣ →* MulAut (Multiplicative (Space E k)) :=
  (MulAutMultiplicative (Space E k)).symm.toMonoidHom.comp
    (DistribMulAction.toAddAut Eˣ (Space E k))

abbrev Affine := Multiplicative (Space E k) ⋊[scalar E k] Eˣ

def project : Affine E k →* Eˣ := rightHom

theorem finite_affine [Finite E] : Finite (Affine E k) :=
  Finite.of_equiv (Multiplicative (Space E k) × Eˣ) SemidirectProduct.equivProd.symm

omit [Field E] in
theorem vector_size : Nat.card (Multiplicative (Space E k)) = Nat.card E ^ k := by
  change Nat.card (Fin k → E) = _
  rw [Nat.card_fun,Nat.card_fin]

theorem kernel_size : Nat.card (project E k).ker = Nat.card E ^ k := by
  rw [project,← range_inl_eq_ker_rightHom]
  let i : Multiplicative (Space E k) →* Affine E k := inl
  exact (Nat.card_congr (Equiv.ofInjective i SemidirectProduct.inl_injective)).symm.trans (vector_size E k)

theorem group_size : Nat.card (Affine E k) = Nat.card E ^ k * Nat.card Eˣ := by
  rw [SemidirectProduct.card,vector_size]

theorem solve (a : Eˣ) (ne : a ≠ 1) (z : Multiplicative (Space E k)) :
    ∃ y : Multiplicative (Space E k), scalar E k a y = z*y := by
  have h : (a:E)-1 ≠ 0 := sub_ne_zero.mpr (fun e => ne (Units.ext e))
  let y : Space E k := fun i => z.toAdd i / ((a:E)-1)
  refine ⟨ofAdd y,?_⟩
  change ofAdd (a • y) = ofAdd (z.toAdd + y)
  apply congrArg ofAdd
  funext i
  change (a:E)*(z.toAdd i / ((a:E)-1)) = z.toAdd i + z.toAdd i / ((a:E)-1)
  have v := mul_div_cancel₀ (z.toAdd i) h
  rw [sub_mul,one_mul] at v
  exact sub_eq_iff_eq_add.mp v

theorem model [CharP E 2] : Model (project E k).ker := by
  constructor
  · intro x hx
    rw [project,← range_inl_eq_ker_rightHom] at hx
    obtain ⟨z,rfl⟩ := hx
    have p : z*z=1 := by
      change ofAdd (z.toAdd + z.toAdd) = ofAdd 0
      apply congrArg ofAdd
      funext i
      exact CharTwo.add_self_eq_zero _
    rw [sq,← map_mul,p,map_one]
  · intro x hx y hy
    rw [project,← range_inl_eq_ker_rightHom] at hx hy
    obtain ⟨z,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := hy
    rw [← map_mul,← map_mul,mul_comm z w]
  · intro x y
    apply MonoidHom.mem_ker.mpr
    rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
    rw [mul_comm ((project E k) x) ((project E k) y),mul_assoc _ _ ((project E k) x)⁻¹,
      mul_inv_cancel,mul_one,mul_inv_cancel]
  intro x out z hz
  have ne : x.right ≠ 1 := fun h => out (MonoidHom.mem_ker.mpr h)
  rw [project,← range_inl_eq_ker_rightHom] at hz
  obtain ⟨v,rfl⟩ := hz
  obtain ⟨w,s⟩ := solve E k x.right ne v
  refine ⟨inl w,MonoidHom.mem_ker.mpr (rightHom_inl _),?_⟩
  have eq : x*inl w = inl v*inl w*x := by
    rw [← map_mul]
    apply SemidirectProduct.ext
    · rw [mul_left,left_inl,mul_left,left_inl,right_inl,map_one,MulAut.one_apply,s,mul_comm]
    simp
  rw [commutatorElement_def,eq]
  group

theorem binary_sizes (d k : ℕ) (dp : 0 < d) :
    Nat.card (GaloisField 2 d) = 2^d ∧ Nat.card (GaloisField 2 d)ˣ + 1 = 2^d ∧
    Nat.card (project (GaloisField 2 d) k).ker = (2^d)^k ∧
    Nat.card (Affine (GaloisField 2 d) k) = (2^d)^k * Nat.card (GaloisField 2 d)ˣ := by
  have c := GaloisField.card 2 d dp.ne'
  exact ⟨c,(Nat.card_eq_card_units_add_one _).symm.trans c,by rw [kernel_size,c],by rw [group_size,c]⟩

end Growth.BinaryKernel
end

/- Realizing an arbitrary regular loss, up to a multiplicative constant.
   The construction uses only metabelian groups. -/
@[expose] public noncomputable section
namespace Growth.BinaryKernel
open Real Growth.GeneratorLoss Growth.KernelGrowth
open Growth.SubnormalBound (Family)
variable {F J : ℝ → ℝ} {P : Family.{0}} {α c : ℝ}

/-- The parameter t can be any nonnegative real number.
    The construction allows k = 0, avoiding a separate small-t regime. -/
theorem choices (a : 1 < α) (reg : Regular α F) :
    ∃ C > (0:ℝ), ∀ t : ℝ, 0 ≤ t → ∃ d k : ℕ, 0 < d ∧
      ∀ n : ℕ, 0 < n → n+1 = 2^d →
        log (((2^d)^k:ℕ):ℝ) ≤ t ∧
        log (n:ℝ) ≤ C * F (log (((2^d)^k:ℕ):ℝ)) ∧
        F t ≤ (2 / log 2)*(1 + log (n:ℝ)) := by
  obtain ⟨K,kp,inc⟩ := reg.bound
  have ap := zero_lt_one.trans a
  have sp : 0 < 1/α := by positivity
  have su : 1/α < 1 := (div_lt_one ap).mpr a
  refine ⟨2*K+(2*K)^(1/(1-1/α)),by positivity,?_⟩
  intro t tp
  have fo := reg.one tp
  have fp := zero_lt_one.trans_le fo
  let d := ⌊F t⌋₊
  have dp : 0 < d := Nat.floor_pos.mpr fo
  have lo : (d:ℝ) ≤ F t := Nat.floor_le fp.le
  have hi : F t < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have lp : 0 < log 2 := log_pos (by norm_num)
  have lu : log 2 ≤ 1 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  let s := (d:ℝ) * log 2
  have pos : 0 < s := mul_pos (Nat.cast_pos.mpr dp) lp
  have le : s ≤ F t := (mul_le_of_le_one_right (Nat.cast_nonneg _) lu).trans lo
  have cnt : (1:ℝ) ≤ d := by exact_mod_cast dp
  let k := ⌊t/s⌋₊
  have low : (k:ℝ) * s ≤ t := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg tp pos.le))
  have high : t < ((k:ℝ)+1)*s := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have hp : 0 ≤ (k:ℝ) * s := mul_nonneg (Nat.cast_nonneg _) pos.le
  have close : t - (k:ℝ)*s ≤ F t := by linarith only [high,le]
  have budget := inc hp (sub_nonneg.mpr low) tp (by linarith : t ≤ (k:ℝ)*s+(t-(k:ℝ)*s))
  have pow := rpow_le_rpow (sub_nonneg.mpr low) close sp.le
  have b := absorb_power su kp fp.le (reg.one hp)
    (budget.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl pow) kp.le))
  have count : log (((2^d)^k:ℕ):ℝ) = (k:ℝ)*s := by
    push_cast
    rw [Real.log_pow,Real.log_pow]
  refine ⟨d,k,dp,?_⟩
  intro n np sum
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have lower : (n:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast (show n ≤ 2^d by omega)
  have upper : (2:ℝ)^d ≤ 2*n := by exact_mod_cast (show 2^d ≤ 2*n by omega)
  have v := log_le_log p lower
  have w := log_le_log (by positivity : (0:ℝ) < 2^d) upper
  rw [Real.log_pow] at v
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) p.ne'] at w
  rw [count]
  refine ⟨low,v.trans (le.trans b),?_⟩
  have x := mul_le_mul_of_nonneg_right (show F t ≤ 2*d by linarith only [hi,cnt]) lp.le
  rw [div_mul_eq_mul_div,le_div_iff₀ lp]
  linarith only [x,w,lu]

def Realizes (P : Family.{0}) (F : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ∃ (G : Type) (_ : Group G) (_ : Finite G), P G ∧
      ∃ (N : Subgroup G) (_ : N.Normal), IsCyclic (G ⧸ N) ∧
        log (Nat.card N:ℝ) ≤ t ∧
        F t ≤ (2 / log 2)*(1 + log (Nat.card (G ⧸ N):ℝ))

theorem units_quotient (E : Type) [Field E] [Finite E] (k : ℕ) :
    IsCyclic (Affine E k ⧸ (project E k).ker) ∧
    Nat.card (Affine E k ⧸ (project E k).ker) = Nat.card Eˣ := by
  have surj : Function.Surjective (project E k) := SemidirectProduct.rightHom_surjective
  let e := QuotientGroup.quotientKerEquivOfSurjective (project E k) surj
  exact ⟨isCyclic_of_injective_ringHom ((Units.coeHom E).comp e.toMonoidHom)
      (Units.val_injective.comp e.injective),Nat.card_congr e.toEquiv⟩

theorem realize (a : 1 < α) (reg : Regular α F) :
    ∃ C > (0:ℝ), Realizes (family C F) F := by
  obtain ⟨C,p,f⟩ := choices a reg
  refine ⟨C,p,?_⟩
  intro t tp
  obtain ⟨d,k,dp,h⟩ := f t tp
  let E := GaloisField 2 d
  have : Finite (Affine E k) := finite_affine E k
  obtain ⟨_,eq,kn,gn⟩ := binary_sizes d k dp
  obtain ⟨lo,up,cost⟩ := h (Nat.card Eˣ) Nat.card_pos eq
  obtain ⟨cyc,num⟩ := units_quotient E k
  refine ⟨Affine E k,inferInstance,inferInstance,
     ⟨inferInstance,(project E k).ker,model E k,?_⟩,(project E k).ker,inferInstance,cyc,?_,?_⟩
  · rw [gn,kn,Nat.cast_mul,Real.log_mul (by positivity)
      (Nat.cast_pos.mpr (Nat.card_pos (α:=Eˣ))).ne']
    exact add_le_add le_rfl up
  · rwa [kn]
  rwa [num]

theorem comparison (r : Realizes P F) (one : ∀ t : ℝ, 0 ≤ t → 1 ≤ J t)
    (mono : MonotoneOn J (Set.Ici 0)) (h : Control P J) :
    ∃ L > (0:ℝ), ∀ t : ℝ, 0 ≤ t → F t ≤ L * J t := by
  obtain ⟨C,cp,f⟩ := h
  have lp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(2/log 2)*(1+C),by positivity,?_⟩
  intro t tp
  obtain ⟨G,g,fin,mem,N,n,cyc,lo,cost⟩ := r t tp
  have nn : 0 ≤ log (Nat.card N:ℝ) := log_nonneg (by exact_mod_cast (Nat.card_pos (α:=N)))
  have b := (f mem N cyc).trans (mul_le_mul_of_nonneg_left (mono nn tp lo) cp.le)
  rw [mul_assoc,add_mul,one_mul]
  exact cost.trans (mul_le_mul_of_nonneg_left (add_le_add (one t tp) b) (by positivity))

theorem optimal_family (a : 1 < α) (reg : Regular α F) (mono : MonotoneOn F (Set.Ici 0))
    (est : Growth.LocalSections.Estimates.{0} α c) :
    ∃ P : Family.{0}, Inherited P ∧
      (∀ {G : Type} [Group G], P G → Finite G ∧ ⁅commutator G,commutator G⁆ = ⊥) ∧
      Realizes P F ∧ Control P F ∧ TwoRadius P α F ∧ Diameter P α F ∧
      ∀ J : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 1 ≤ J t) → MonotoneOn J (Set.Ici 0) →
        Diameter P α J → ∃ L > (0:ℝ), ∀ t : ℝ, 0 ≤ t → F t ≤ L * J t := by
  obtain ⟨C,p,r⟩ := realize a reg
  have lo : ∀ t : ℝ, 0 ≤ t → 1 ≤ F t := fun _ tp => reg.one tp
  have cl : Inherited (family.{0} C F) := inherited p lo
  have b : Control (family.{0} C F) F := by
    refine ⟨C+1,by positivity,?_⟩
    intro G _ _ mem N _ cyc
    exact cyclic p lo mono mem N cyc
  have g := two_radius cl est reg b
  refine ⟨family C F,cl,fun h => ⟨h.1,metabelian h⟩,r,b,g,
    diameter est.exponent reg g,?_⟩
  intro J one mon h
  exact comparison r one mon (necessary a one h)

end Growth.BinaryKernel
end

/- Exact thresholds for absolute estimates. -/
@[expose] public noncomputable section
namespace Growth.BinaryKernel
open Real Growth.GeneratorLoss Growth.KernelGrowth Growth.AbsoluteFamily
open Growth.SubnormalBound (Family)
variable {α β c : ℝ} {P : Family.{0}}

def power (α t : ℝ) := (max 1 t)^(1/α)

theorem power_mono (p : 0 < α) : MonotoneOn (power α) (Set.Ici 0) :=
  fun _ _ _ _ le => rpow_le_rpow (zero_le_one.trans (le_max_left _ _))
    (max_le_max le_rfl le) (by positivity)

theorem power_regular (p : 0 < α) : Regular α (power α) := by
  have s : 0 ≤ 1/α := by positivity
  refine ⟨fun {t} _ => one_le_rpow (le_max_left 1 t) s,2^(1/α),by positivity,?_⟩
  intro t u v _ up _ le
  let m := max 1 t
  let z := max m u
  have a : 1 ≤ m := le_max_left _ _
  have mp := zero_lt_one.trans_le a
  have t1 : t ≤ m := le_max_right _ _
  have l : m ≤ z := le_max_left _ _
  have r : u ≤ z := le_max_right _ _
  have zp := mp.trans_le l
  have b : max 1 v ≤ 2*z := max_le (by linarith) (by linarith)
  have e := rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) b s
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) zp.le] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change z^(1/α) ≤ m^(1/α)+u^(1/α)
  unfold z
  rcases le_total m u with mu | um
  · rw [max_eq_right mu]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left um]
  exact le_add_of_nonneg_right (by positivity)

theorem incompatible (p : 0 < α) (lt : α < β) :
    ¬ ∃ L > (0:ℝ), ∀ t : ℝ, 0 ≤ t → power α t ≤ L * power β t := by
  rintro ⟨L,lp,f⟩
  let s := 1/α - 1/β
  have sp : 0 < s := sub_pos.mpr (one_div_lt_one_div_of_lt p lt)
  let t := (L+1)^(1/s)
  have tp : 1 ≤ t := one_le_rpow (by linarith : 1 ≤ L+1) (by positivity)
  have pos := zero_lt_one.trans_le tp
  have h := f t pos.le
  rw [power,power,max_eq_right tp] at h
  have b : t^s ≤ L := by
    rw [show s = 1/α - 1/β by rfl,rpow_sub pos]
    exact (div_le_iff₀ (by positivity : 0 < t^(1/β))).mpr h
  unfold t at b
  rw [← rpow_mul (by positivity : 0 ≤ L+1),one_div_mul_cancel sp.ne',rpow_one] at b
  linarith

theorem no_larger (r : Realizes P (power α)) (a : 1 < α) (lt : α < β) :
    ¬ DiameterAt P β ∧ ¬ GrowthAt P β := by
  have ap := zero_lt_one.trans a
  have bp := ap.trans lt
  have h : ¬ DiameterAt P β := by
    intro dia
    have b : Control P (power β) :=
      kernel_of_order (a.trans lt) (control_of_diameter bp dia)
    have reg := power_regular bp
    exact incompatible ap lt (comparison r (fun _ tp => reg.one tp) (power_mono bp) b)
  exact ⟨h,fun g => h (diameter_of_growth bp g)⟩

/-- The upper range of the failure statement has no restriction.
    Once the estimates hold at α, the construction rules them out at
    every larger exponent, including ones above the input range. -/
theorem threshold (a : 1 < α) (est : Growth.LocalSections.Estimates.{0} α c) :
    ∃ P : Family.{0}, Inherited P ∧
      (∀ {G : Type} [Group G], P G → Finite G ∧ ⁅commutator G,commutator G⁆ = ⊥) ∧
      GrowthAt P α ∧ DiameterAt P α ∧
      ∀ β : ℝ, α < β → ¬ DiameterAt P β ∧ ¬ GrowthAt P β := by
  obtain ⟨P,cl,met,r,ctrl,_⟩ :=
    optimal_family a (power_regular est.exponent) (power_mono est.exponent) est
  have growth := growth_of_kernel cl est ctrl
  exact ⟨P,cl,met,growth,diameter_of_growth est.exponent growth,fun _ lt => no_larger r a lt⟩

end Growth.BinaryKernel
end
