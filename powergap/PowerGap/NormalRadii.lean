/- Real radii, order bounds and diameter in arbitrary universes.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NormalPoint

/- A large element order in a short normal section for any group,
including infinite groups. -/
@[expose] public noncomputable section
namespace Growth.NormalScale
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio
open NormalTails Finset Real Subgroup
open scoped Pointwise commutatorElement

universe v
variable {G : Type v} [Group G] {m : ℕ} {α β c d q t u r R : ℝ}

def hull (x : G) := normalClosure ({x} : Set G)

/-- Every strictly smaller ball omits a group element. -/
def Reaches (A : Finset G) (R : ℝ) : Prop :=
  ∀ j : ℝ, 0 ≤ j → j < R → ∃ x : G, x ∉ ball A j

def Found (A : Finset G) (u v : ℝ) (m : ℕ) : Prop :=
  ∃ x ∈ ball A u, (∀ g ∈ ⁅hull x,hull x⁆, g ∈ ball A v) ∧
    ∀ j : ℕ, 0 < j → j ≤ m → x^j ∉ ⁅hull x,hull x⁆

/-- A one-radius estimate for an arbitrary generating set. -/
def Early (α d : ℝ) : Prop :=
  ∀ {G : Type} [Group G] {m : ℕ}, 0 < m →
    ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
      ∀ {q : ℝ}, 2 < q → Reaches A q → logRatio A q ≤ d*(height (q/m))^α →
        (m:ℝ)*√(q/m) < q ∧ Found A (√(q/m)) (m*√(q/m)) m

theorem early (hp : 0 < β) (cp : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧
      ∀ {α : ℝ}, 0 < α → α ≤ β → RelativeCertificate.{0} α c → Early α d := by
  obtain ⟨T,d,dp,dl,dc,good,short⟩ := threshold hp cp
  refine ⟨d,dp,dl,?_⟩
  intro α ap ab cert G _ m pos A top q big far cap
  have pm : 0 < (m:ℝ) := by exact_mod_cast pos
  have tp := div_pos (by linarith : 0 < q) pm
  have large : 1/4 ≤ logRatio A q := by
    by_contra! no
    obtain ⟨x,out⟩ := far 2 (by norm_num) big
    exact out (by simpa using square A top big.le no x)
  have high : T^2 ≤ q/m := le_of_not_gt fun sm => large.not_gt (cap.trans_lt (short ap ab tp sm))
  let u := √(q/m)
  have e : u^2 = q/m := Real.sq_sqrt tp.le
  have tu : T ≤ u := Real.le_sqrt_of_sq_le high
  obtain ⟨ready,hi⟩ := good _ tu
  have up : 1 < u := by linarith only [ready.large]
  have eq : (m:ℝ)*u^2 = q := by rw [e,mul_div_cancel₀ _ pm.ne']
  have cost : (m:ℝ)*u < q := (mul_lt_mul_of_pos_left (lt_self_pow₀ up (by decide : 1 < 2)) pm).trans_eq eq
  refine ⟨cost,?_⟩
  change Found A u (m*u) m
  unfold Found
  by_contra! no
  obtain ⟨x,hx⟩ := far _ (mul_nonneg pm.le (zero_le_one.trans up.le)) cost
  have small : 6*logRatio A q ≤ c*(log u)^α := by
    have h := scale ab dp dc ready
    rw [e] at h
    exact (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 6)).trans h
  exact hx (NormalTest.width pos cert ab ready hi eq.le A top small large no x)

/-- The word and the whole derived subgroup transport through a marked
group isomorphism. The common coefficient is independent of universes. -/
theorem lift_mark (h : Early α d) (pos : 0 < m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 < q) (far : Reaches A q) (cap : logRatio A q ≤ d*(height (q/m))^α) :
    (m:ℝ)*√(q/m) < q ∧ Found A (√(q/m)) (m*√(q/m)) m := by
  classical
  obtain ⟨F,g,e,T,s,genT,b⟩ := small_model A top
  have mark : marking T = T := by
    refine Finset.Subset.antisymm ?_ (mark_sub _)
    intro x hx
    rcases mem_insert.mp hx with rfl|u
    · exact s.unit
    rcases mem_union.mp u with a|a
    · exact a
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp a
    exact s.inv _ hy
  have balls (t : ℝ) : (ball T t).image e = ball A t := by
    rw [ball,mark,b]
    simp [ball]
  have reach : Reaches T q := by
    intro j hj hq
    obtain ⟨x,hx⟩ := far _ hj hq
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← balls] at hx
    exact ⟨y,fun z => hx (mem_image_of_mem e z)⟩
  have ratio : logRatio T q = logRatio A q := by
    rw [← model_ratio A e b q,logRatio,mark]
    simp [ball,mark,rel]
  obtain ⟨co,x,hx,der,ord⟩ := h pos T genT big reach (ratio.le.trans cap)
  have eq : (⁅hull x,hull x⁆).map e.toMonoidHom = ⁅hull (e x),hull (e x)⁆ := by
    rw [map_commutator,hull,map_normalClosure _ _
      (show Function.Surjective e.toMonoidHom from e.surjective),Set.image_singleton]
    rfl
  refine ⟨co,e x,?_,?_,?_⟩
  · rw [← balls]
    exact mem_image_of_mem e hx
  · intro y hy
    rw [← eq] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [← balls]
    exact mem_image_of_mem e (der _ hz)
  · intro p l k u
    rw [← eq,← map_pow] at u
    obtain ⟨z,hz,eq'⟩ := u
    exact ord p l k ((e.injective eq') ▸ hz)

theorem point (h : Early α d) (pos : 0 < m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (hR : 2*r < R) (far : Reaches A R)
    (cap : between A r R ≤ d*(height (R/r/m))^α) :
    r*(m*√(R/r/m)) < R ∧ Found A (r*√(R/r/m)) (r*(m*√(R/r/m))) m := by
  have p : 0 < r := zero_lt_one.trans_le hr
  have big := (lt_div_iff₀ p).mpr hR
  have width : Reaches (ball A r) (R/r) := by
    intro j hj jR
    have lt := (lt_div_iff₀ p).mp jR
    rw [mul_comm] at lt
    obtain ⟨x,hx⟩ := far _ (mul_nonneg p.le hj) lt
    exact ⟨x,fun y => hx (remark_ball A hr hj y)⟩
  obtain ⟨cst,x,hx,der,order⟩ := lift_mark h pos _ (gen_ball A top hr) big width
    ((remark_ratio A hr (by linarith)).trans cap)
  have lt := (lt_div_iff₀ p).mp cst
  rw [mul_comm] at lt
  exact ⟨lt,x,remark_ball A hr (Real.sqrt_nonneg _) hx,
    fun g hg => remark_ball A hr (by positivity) (der g hg),order⟩

end Growth.NormalScale
end

/- Relative growth and diameter via normal subgroups. The last
arithmetic steps are adapted from PowerGap.FiniteSubnormal. -/
@[expose] public noncomputable section
namespace Growth.NormalResults
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open NormalTails NormalScale
open scoped Pointwise commutatorElement
universe v
variable {G : Type v} [Group G] {m : ℕ} {α β c d R t r : ℝ}

/-- In a finite group, each normal abelianization has exponent at most m. -/
def Bound (G : Type v) [Group G] (m : ℕ) : Prop :=
  ∀ N : Subgroup G, N.Normal → ∀ x ∈ N,
    ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p ∈ ⁅N,N⁆

theorem byOrder : Bound G m ↔
    ∀ x : G, ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p ∈ ⁅hull x,hull x⁆ := by
  constructor
  · exact fun h x => h (hull x) (by unfold hull; infer_instance) x
      (Subgroup.subset_normalClosure (Set.mem_singleton x))
  intro h N n x hx
  have e : hull x ≤ N := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hx)
  obtain ⟨p,l,u,i⟩ := h x
  exact ⟨p,l,u,Subgroup.commutator_mono e e i⟩

theorem reaches (A : Finset G) (h : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    Reaches A R := by
  intro j p l
  by_contra! no
  exact l.not_ge (h.trans (diam_of_cover A p no))

theorem unbounded [Infinite G] (A : Finset G) (R : ℝ) : Reaches A R := by
  intro j _ _
  by_contra! no
  have i : Function.Injective (fun x : G => (⟨x,no x⟩ : ↥(ball A j))) :=
    fun _ _ e => congrArg Subtype.val e
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite G)) (Finite.of_injective _ i)

/-- Normal abelian sections with denominator in B. -/
def Local (B : Finset G) (m : ℕ) : Prop :=
  ∀ N : Subgroup G, N.Normal → (∀ x ∈ ⁅N,N⁆, x ∈ B) →
    ∀ x ∈ N, ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p ∈ ⁅N,N⁆

theorem localRelative (h : Early α d) (pos : 0 < m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (hR : 2*r < R) (far : Reaches A R)
    (b : Local (ball A R) m) :
    d*(height (R/r/m))^α < between A r R := by
  apply lt_of_not_ge
  intro cap
  obtain ⟨l,x,_,i,big⟩ := point h pos A top hr hR far cap
  obtain ⟨p,lo,hi,u⟩ := b (hull x) (by unfold hull; infer_instance)
    (fun _ g => ball_mono A l.le (i _ g)) x (Subgroup.subset_normalClosure (Set.mem_singleton x))
  exact big p lo hi u

theorem relative (h : Early α d) (pos : 0 < m) (b : Bound G m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (hR : 2*r < R)
    (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    d*(height (R/r/m))^α < between A r R :=
  localRelative h pos A top hr hR (reaches A endpt) (fun N n _ => b N n)

theorem localAbsolute (h : Early α d) (dl : d < 1/4)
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
  have hr := localRelative h pos A top (le_refl (1:ℝ)) (by linarith : 2*1 < R) (reaches A endpt) b
  rw [div_one,between] at hr
  have lb := ball_two top (le_refl (1:ℝ))
  apply hr.trans_le
  exact log_le_log (div_pos (ball_pos _ _) (ball_pos _ _))
    (div_le_self (ball_pos A R).le (by linarith))

theorem absolute (h : Early α d) (dl : d < 1/4)
    (pos : 0 < m) (b : Bound G m)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 1 ≤ R) (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    d*(height (R/m))^α < log ((ball A R).card:ℝ) :=
  localAbsolute h dl pos A top (fun N n _ => b N n) big endpt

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

theorem diameter [Finite G] (h : Early α d) (dp : 0 < d) (ap : 0 < α)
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

theorem diameter_generators [Finite G] (h : Early α d) (dp : 0 < d) (ap : 0 < α)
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

end Growth.NormalResults
end

/- Choosing the order parameter from the relative volume. -/
@[expose] public noncomputable section
namespace Growth.NormalInverse
open BGT.Gap.Power BGT.Gap.Power.Ratio
open NormalTails NormalScale Finset Real
open scoped Pointwise commutatorElement
universe v
variable {G : Type v} [Group G] {m : ℕ} {q r R z d α : ℝ}

theorem rounding (p : 0 < z) (l : z ≤ q) (e : m = ⌊q/z⌋₊) :
    0 < m ∧ z ≤ q/m ∧ q/m ≤ 2*z ∧ (m:ℝ)*√(q/m) ≤ q/√z := by
  have i : 1 ≤ q/z := (one_le_div p).mpr l
  have pos : 0 < m := e.symm ▸ (Nat.le_floor (by simpa using i) : 1 ≤ ⌊q/z⌋₊)
  have ml : 1 ≤ (m:ℝ) := by exact_mod_cast pos
  have mp := zero_lt_one.trans_le ml
  have f : (m:ℝ) ≤ q/z := by rw [e]; exact Nat.floor_le (zero_le_one.trans i)
  have g : q/z ≤ 2*(m:ℝ) := by
    have h : q/z < (m:ℝ)+1 := by rw [e]; exact Nat.lt_floor_add_one _
    linarith
  have t : z ≤ q/m := (le_div_iff₀ mp).mpr ((mul_comm _ _).trans_le ((le_div_iff₀ p).mp f))
  refine ⟨pos,t,(div_le_iff₀ mp).mpr ?_,(le_div_iff₀ (Real.sqrt_pos.mpr p)).mpr ?_⟩
  · exact ((div_le_iff₀ p).mp g).trans_eq (by ring)
  · calc
      (m:ℝ)*√(q/m)*√z ≤ (m:ℝ)*√(q/m)*√(q/m) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt t) (by positivity)
      _ = q := by rw [mul_assoc,← sq,Real.sq_sqrt (p.le.trans t),mul_div_cancel₀ _ mp.ne']

/-- For z large enough to pay for the observed relative volume, a single
element of length at most r sqrt(2z) has order greater than R/(rz) in
the abelianization of its normal closure. Its derived subgroup is
contained in the ball of radius R/sqrt(z). -/
theorem refineAt (h : Early α d) (dp : 0 < d) (ap : 0 < α)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) (hR : 2*r < R) (far : Reaches A R)
    (p : 1 ≤ z) (l : z ≤ R/r) (small : between A r R ≤ d*(log z)^α) :
    Found A (r*√(2*z)) (R/√z) ⌊R/r/z⌋₊ := by
  have rp := zero_lt_one.trans_le hr
  have zp := zero_lt_one.trans_le p
  let m := ⌊R/r/z⌋₊
  obtain ⟨pos,s,t,f⟩ := rounding zp l (rfl : m = ⌊R/r/z⌋₊)
  have u : log z ≤ height (R/r/m) := (Real.log_le_log zp s).trans (le_max_right _ _)
  have im := small.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Real.log_nonneg p) u ap.le) dp.le)
  obtain ⟨_,x,hx,der,order⟩ := point h pos A top hr hR far im
  have lim : r*(m*√(R/r/m)) ≤ R/√z := by
    refine (mul_le_mul_of_nonneg_left f rp.le).trans_eq ?_
    rw [← mul_div_assoc,mul_div_cancel₀ _ rp.ne']
  exact ⟨x,ball_mono A (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt t) rp.le) hx,
    fun _ hg => ball_mono A lim (der _ hg),order⟩

end Growth.NormalInverse
end
