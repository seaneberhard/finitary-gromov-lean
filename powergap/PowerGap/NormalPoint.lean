/- A single element in its normal abelianization witnesses failure of covering.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NormalSteps
public import PowerGap.RatioBetween
public import GrowthGap.RelativeImage

/- A single short element tests the abelianization of its normal closure.
No finiteness conditions on the ambient group. -/
@[expose] public noncomputable section
namespace Growth.NormalPoint
open BGT.Gap BGT.Walks NormalStep
open Finset Subgroup
open scoped Pointwise commutatorElement

variable {G F : Type} [Group G] [Group F] {A B : Finset G}
    {a b u w D m L : ℕ}

def hull (x : G) := normalClosure ({x} : Set G)

def test (A B : Finset G) (m : ℕ) : Prop :=
  ∀ x ∈ A, (∀ g ∈ ⁅hull x,hull x⁆, g ∈ B) →
    ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p ∈ ⁅hull x,hull x⁆

theorem ofLocal (e : NormalClimb.Local B m) : test A B m :=
  fun x _ i => e (hull x) (by unfold hull; infer_instance) i x
    (subset_normalClosure (Set.mem_singleton x))

theorem only (e : test A B m) (N : Subgroup G) [N.Normal]
    (small : ∀ y ∈ ⁅N,N⁆, y ∈ B) (x : G) (short : x ∈ A) (mem : x ∈ N) :
    ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ x^p ∈ ⁅N,N⁆ := by
  have h : hull x ≤ N := normalClosure_le_normal (Set.singleton_subset_iff.mpr mem)
  have i := commutator_mono h h
  obtain ⟨p,l,r,g⟩ := e x short (fun _ hx => small _ (i hx))
  exact ⟨p,l,r,i g⟩

variable [DecidableEq G] [DecidableEq F] {S : Finset G}

theorem reduce (q : G →* F) (sur : Function.Surjective q) (e : test (S^a) B m)
    (ker : ∀ x ∈ q.ker, x ∈ B) : NormalStage.restricted (S.image q) a m := by
  intro N n ab y hy ny
  have der : ⁅N.comap q,N.comap q⁆ ≤ q.ker := by
    rw [← MonoidHom.comap_bot]
    apply Subgroup.map_le_iff_le_comap.mp
    rw [map_commutator,map_comap_eq_self_of_surjective sur,ab]
  rw [← Finset.image_pow] at hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨p,l,r,g⟩ := only e (N.comap q) (fun _ hi => ker _ (der hi)) x hx ny
  exact ⟨p,l,r,by rw [← map_pow]; exact der g⟩

def uniform (a u w : ℕ) : Prop :=
  ∀ (F : Type) [Group F] [DecidableEq F], criterion F a u w

theorem increment (s : Alphabet S) (top : gen S = ⊤)
    (room : Room a b u w D m L) (fit : (L+4)*w+1 ≤ D)
    (bd : (S^(D+1)).card < 2^w*S.card) (input : uniform a u w)
    (per : test (S^((2*w+b)*(24*w^4))) (S^((L+4)*w)) m)
    (q : G →* F) (sur : Function.Surjective q)
    (prev : SeriesBlock.State S L q.ker) (ne : q.ker ≠ ⊤) :
    ∃ P : Subgroup G, P.Normal ∧ SeriesBlock.State S L P ∧ q.ker < P := by
  have live : (⊤ : Subgroup F) ≠ ⊥ := by
    intro e
    exact ne (top_unique fun x _ => mem_bot.mp (e ▸ Subgroup.mem_top (q x)))
  have genQ : gen (S.image q) = ⊤ := by
    rw [gen_image,top,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr sur]
  have r := SeriesBlock.finish s.unit prev (fit.trans (Nat.le_succ _)) bd
  apply NormalClimb.lift q sur s prev
  exact NormalStage.step (alpha_image q s) genQ live room (NormalClimb.image q s bd)
    (input _) (reduce q sur per r)

theorem cover (s : Alphabet S) (top : gen S = ⊤)
    (room : Room a b u w D m L) (fit : (L+4)*w+1 ≤ D)
    (bd : (S^(D+1)).card < 2^w*S.card) (input : uniform a u w)
    (per : test (S^((2*w+b)*(24*w^4))) (S^((L+4)*w)) m) :
    ∀ x : G, x ∈ S^((L+4)*w) := by
  classical
  apply NormalClimb.ascend s (fit.trans (Nat.le_succ _)) bd
  intro K n prev ne
  have e := increment s top room fit bd input per (QuotientGroup.mk' K)
    (QuotientGroup.mk'_surjective K)
  rw [QuotientGroup.ker_mk'] at e
  exact e prev ne

theorem obstruction (s : Alphabet S) (top : gen S = ⊤)
    (room : Room a b u w D m L) (fit : (L+4)*w+1 ≤ D)
    (bd : (S^(D+1)).card < 2^w*S.card) (input : uniform a u w)
    (far : ∃ x : G, x ∉ S^((L+4)*w)) :
    ∃ x ∈ S^((2*w+b)*(24*w^4)), (∀ g ∈ ⁅hull x,hull x⁆, g ∈ S^((L+4)*w)) ∧
      ∀ p : ℕ, 0 < p → p ≤ m → x^p ∉ ⁅hull x,hull x⁆ := by
  obtain ⟨y,h⟩ := far
  by_contra! denied
  exact h (cover s top room fit bd input denied y)

end Growth.NormalPoint
end

/- The arithmetic of the two tests and the quotient chain.
The outer radius is m u² and the normal kernel fits inside m u. -/
@[expose] public noncomputable section
namespace Growth.NormalRoom
open NormalStep

variable {a u w m D : ℕ}

def cost (m a : ℕ) := 340*m*a^6

theorem start (hi : 50 ≤ a) (n : w ≤ a) (big : 50*a^9 ≤ u) :
    (2*w+12*a)*(24*w^4) ≤ 336*a^5 ∧ 336*a^5 ≤ u ∧
    (a+4)*w+1 ≤ u ∧ 3*a ≤ u ∧ 22400*a^9+2 ≤ u^2 := by
  have p : 0 < a := by omega
  have j : a ≤ a^9 := Nat.le_self_pow (by decide) _
  have i : a^2 ≤ a^9 := Nat.pow_le_pow_right p (by decide)
  have z : 50*a^5 ≤ a^9 :=
    ((Nat.mul_le_mul_right (a^5) hi).trans_eq (by ring : a*a^5 = a^6)).trans
      (Nat.pow_le_pow_right p (by decide))
  have l : (a+4)*w ≤ 2*a^2 :=
    (Nat.mul_le_mul (by omega : a+4 ≤ 2*a) n).trans_eq (by ring)
  have k : 500*u ≤ u^2 := (Nat.mul_le_mul_right u (by omega : 500 ≤ u)).trans_eq (sq u).symm
  refine ⟨?_,by omega,by omega,by omega,by omega⟩
  exact (Nat.mul_le_mul (by omega : 2*w+12*a ≤ 14*a)
    (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left n 4))).trans_eq (by ring)

theorem finalStep (hi : 50 ≤ a) (n : w ≤ a) (pos : 0 < m) (big : 50*a^9 ≤ u) :
    (cost m a+4)*w+1 ≤ m*u := by
  have p : 0 < a := by omega
  have h : 50*a^7 ≤ a^9 :=
    ((Nat.mul_le_mul_right (a^7) hi).trans_eq (by ring : a*a^7 = a^8)).trans
      (Nat.pow_le_pow_right p (by decide))
  have z : a ≤ a^7 := Nat.le_self_pow (by decide) _
  have s : (cost m a+4)*w+1 ≤ m*(340*a^7+4*a+1) := by
    have m4 : 4 ≤ 4*m := Nat.le_mul_of_pos_right _ pos
    refine (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add (le_refl (340*m*a^6)) m4) n)
      (show 1 ≤ m from pos)).trans_eq ?_
    ring
  exact s.trans (Nat.mul_le_mul_left m (by omega))

theorem budget (hi : 50 ≤ a) (p : 0 < w) (n : w ≤ a) (pos : 0 < m)
    (big : 50*a^9 ≤ u) (volume : m*u^2 ≤ D+1) :
    Room a (12*a) u w D m (cost m a) ∧ (cost m a+4)*w+1 ≤ D := by
  obtain ⟨c,_,q,r,h⟩ := start hi n big
  have f := finalStep hi n pos big
  have usq : u^2 ≤ D+1 := (Nat.le_mul_of_pos_left _ pos).trans volume
  have ap : 0 < a := by omega
  have scale : 2*(m*u) ≤ D+1 := by
    have y : 2*u ≤ u^2 := (Nat.mul_le_mul_right u (by omega : 2 ≤ u)).trans_eq (sq u).symm
    exact (show 2*(m*u) = m*(2*u) by ring).trans_le ((Nat.mul_le_mul_left m y).trans volume)
  have g : cost m a + 4 ≤ (cost m a+4)*w := Nat.le_mul_of_pos_right _ p
  refine ⟨⟨by omega,p,by omega,?_,?_,?_,q,?_,?_,by omega⟩,by omega⟩
  · have z : (2*w+12*a)*w ≤ 14*a^2 :=
      (Nat.mul_le_mul (by omega : 2*w+12*a ≤ 14*a) n).trans_eq (by ring)
    have e : a ≤ a^9 := Nat.le_self_pow (by decide) _
    have i : a^2 ≤ a^9 := Nat.pow_le_pow_right ap (by decide)
    omega
  · have z : (2*w+12*a)*(1600*w^8) ≤ 22400*a^9 :=
      (Nat.mul_le_mul (by omega : 2*w+12*a ≤ 14*a)
        (Nat.mul_le_mul_left 1600 (Nat.pow_le_pow_left n 8))).trans_eq (by ring)
    omega
  · have l : a ≤ a^9 := Nat.le_self_pow (by decide) _
    have e := Nat.mul_le_mul_right u (by omega : 2*(2*w+a) ≤ u)
    rw [mul_assoc,← sq] at e
    omega
  · have ex : 0 < a^5*m := by positivity
    have v : 4 ≤ 4*(a^5*m) := Nat.le_mul_of_pos_right _ ex
    refine (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_right m c) v) n).trans_eq ?_
    unfold cost
    ring
  · have al : a^3 ≤ a^6 := Nat.pow_le_pow_right ap (by decide)
    have e : 6*a^3 ≤ cost m a :=
      (Nat.mul_le_mul (by omega : 6 ≤ 340*m) al)
    refine le_trans ?_ e
    exact (Nat.mul_le_mul (by omega : 2*w+a ≤ 3*a)
      (Nat.mul_le_mul (by omega : a+4 ≤ 2*a) n)).trans_eq (by ring)

end Growth.NormalRoom
end

/- A short obstruction in a normal closure at two integer scales. -/
@[expose] public noncomputable section
namespace Growth.NormalChoose
open BGT.Gap BGT.Walks NormalPoint NormalRoom
open Finset Subgroup
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    {a w u m Q : ℕ}

/-- The element and the full derived subgroup of its normal closure
have length at most u and m u, respectively. -/
theorem cover (s : Alphabet S) (top : gen S = ⊤)
    (hi : 50 ≤ a) (p : 0 < w) (n : w ≤ a) (pos : 0 < m)
    (big : 50*a^9 ≤ u) (volume : m*u^2 ≤ Q)
    (bd : (S^Q).card < 2^w*S.card) (input : uniform a u w)
    (per : test (S^u) (S^(m*u)) m) : ∀ x : G, x ∈ S^(m*u) := by
  cases Q with
  | zero =>
    have ap : 0 < a := by omega
    have up : 0 < u := lt_of_lt_of_le (by positivity) big
    exact ((by positivity : 0 < m*u^2).not_ge volume).elim
  | succ D =>
    obtain ⟨r,f⟩ := budget hi p n pos big volume
    obtain ⟨l,h,_⟩ := NormalRoom.start hi n big
    have i := Nat.le_of_succ_le (finalStep hi n pos big)
    have low : test (S^((2*w+12*a)*(24*w^4))) (S^((NormalRoom.cost m a+4)*w)) m :=
      fun x hx small => per x (s.pad hx (l.trans h)) (fun _ hg => s.pad (small _ hg) i)
    exact fun x => s.pad (NormalPoint.cover s top r f bd input low x) i

theorem witness (s : Alphabet S) (top : gen S = ⊤)
    (hi : 50 ≤ a) (p : 0 < w) (n : w ≤ a) (pos : 0 < m)
    (big : 50*a^9 ≤ u) (volume : m*u^2 ≤ Q)
    (bd : (S^Q).card < 2^w*S.card) (input : uniform a u w)
    (far : ∃ x : G, x ∉ S^(m*u)) :
    ∃ x ∈ S^u, (∀ g ∈ ⁅hull x,hull x⁆, g ∈ S^(m*u)) ∧
      ∀ j : ℕ, 0 < j → j ≤ m → x^j ∉ ⁅hull x,hull x⁆ := by
  obtain ⟨y,h⟩ := far
  by_contra! denied
  exact h (cover s top hi p n pos big volume bd input denied y)

end Growth.NormalChoose
end

/- Applying a relative certificate to an arbitrary alphabet, without
assuming it generates the ambient group. -/
@[expose] public noncomputable section
namespace Growth.NormalCert
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Walks
open Finset Real
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    {w : ℕ} {α c u : ℝ}

theorem project {F : Type} [Group F] {Y : Finset F}
    (s : Alphabet S) (q : F →* G) (im : Y.image q = S) :
    (marking Y).image q = S ∧ ∀ r : ℝ, (ball Y r).image q = S^⌊r⌋₊ := by
  classical
  have h : (marking Y).image q = S := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have k (z) (hz : z ∈ Y) : q z ∈ S := by
        have m := mem_image_of_mem q hz
        rwa [im] at m
      unfold marking at hy
      rcases mem_insert.mp hy with rfl|v
      · rw [map_one]
        exact s.unit
      rcases mem_union.mp v with l|l
      · exact k _ l
      obtain ⟨v,hv,rfl⟩ := mem_inv.mp l
      rw [map_inv]
      exact s.inv _ (k _ hv)
    exact im.ge.trans (Finset.image_mono q (mark_sub Y))
  refine ⟨h,?_⟩
  intro r
  rw [ball,Finset.image_pow,h]

theorem model (s : Alphabet S) :
    ∃ Y : Finset (gen S), Subgroup.closure (Y : Set (gen S)) = ⊤ ∧
      (marking Y).image (gen S).subtype = S ∧
      ∀ r : ℝ, (ball Y r).image (gen S).subtype = S^⌊r⌋₊ := by
  classical
  let q := (gen S).subtype
  let f : ↥S → ↥(gen S) := fun x => ⟨x.val,letter x.property⟩
  let Y := S.attach.image f
  have im : Y.image q = S := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact z.property
    · intro x hx
      exact mem_image.mpr ⟨f ⟨x,hx⟩,mem_image_of_mem _ (mem_attach _ _),rfl⟩
  have top : gen Y = ⊤ := by
    apply top_unique
    apply (Subgroup.map_le_map_iff_of_injective (gen S).subtype_injective).mp
    rw [← gen_image,Subgroup.map_top,Subgroup.range_subtype,im]
  obtain ⟨h,g⟩ := project s q im
  exact ⟨Y,top,h,g⟩

theorem series (s : Alphabet S) (cert : RelativeCertificate.{0} α c) (hu : 1024 ≤ u)
    (cap : rel S u ≤ c*(log u)^α) : SeriesAt (S^⌊tenth u⌋₊) (gen S) := by
  obtain ⟨Y,top,h,b⟩ := model s
  have e : logRatio Y u = rel S u := by
    have i : (marking Y).card = S.card := (card_image_of_injective _ (gen S).subtype_injective).symm.trans
      (congrArg Finset.card h)
    have j : (ball Y u).card = (S^⌊u⌋₊).card := (card_image_of_injective _ (gen S).subtype_injective).symm.trans
      (congrArg Finset.card (b u))
    rw [logRatio,rel,i,j]
  have r := ((cert.small Y top (by linarith : 2 ≤ u) (e.le.trans cap)).short hu).map (gen S).subtype
  rw [Subgroup.map_top,Subgroup.range_subtype,b] at r
  exact r

theorem logs (s : Alphabet S) (cap : (S^⌊u⌋₊).card < 2^w*S.card) : rel S u ≤ (w:ℝ) := by
  have pos : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,s.unit⟩)
  have z : 0 < ((S^⌊u⌋₊).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem_pow s.unit⟩)
  have l : ((S^⌊u⌋₊).card:ℝ) / S.card ≤ 2^w :=
    (div_le_iff₀ pos).mpr (by exact_mod_cast cap.le)
  refine (log_le_log (div_pos z pos) l).trans ?_
  rw [Real.log_pow]
  have i := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)

theorem applyCert (cert : RelativeCertificate.{0} α c) (hu : 1024 ≤ u)
    (cap : (w:ℝ) ≤ c*(log u)^α) (G : Type) [Group G] [DecidableEq G] :
    NormalStep.criterion G ⌊tenth u⌋₊ ⌊u⌋₊ w :=
  fun _ s h => series s cert hu ((logs s h).trans cap)

end Growth.NormalCert
end

/- Uniform thresholds for the obstruction argument. The square and
counting lemmas are the versions from PowerGap.FiniteSubnormal. -/
@[expose] public noncomputable section
namespace Growth.NormalTails
open Finset Filter Real BGT.Gap.Power BGT.Gap.Power.Ratio
open scoped Pointwise
variable {G : Type} [Group G] {α β c d t q u T : ℝ}

def height (t : ℝ) := max 1 (log t)

theorem count_ratio (A : Finset G) (q : ℝ) :
    (ball A q).card < 2^(⌊2*logRatio A q⌋₊+1)*(marking A).card := by
  have p : 0 < ((marking A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit A⟩)
  have a := count_cap (logRatio A q)
  rw [logRatio,exp_log (div_pos (ball_pos A q) p)] at a
  exact_mod_cast (div_lt_iff₀ p).mp a

theorem square (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 ≤ q) (cap : logRatio A q < 1/4) : ∀ x : G, x ∈ ball A (2:ℕ) := by
  classical
  obtain ⟨F,inst,e,S,s,g,b⟩ := small_model A top
  have h := small_cover s big ((model_ratio A e b q).le.trans_lt cap)
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [← b]
  exact mem_image_of_mem e (h y (by rw [g];trivial))


theorem threshold (hp : 0 < β) (cp : 0 < c) :
    ∃ T d : ℝ, 0 < d ∧ d < 1/4 ∧ d ≤ c/(6*2^β) ∧
      (∀ u ≥ T, Ready β c u ∧ 50 ≤ ⌊tenth u⌋₊) ∧
      ∀ {α q : ℝ}, 0 < α → α ≤ β → 0 < q → q < T^2 → d*(height q)^α < 1/4 := by
  have large : ∀ᶠ u : ℝ in atTop, 50 ≤ ⌊tenth u⌋₊ := by
    filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually
      (eventually_ge_atTop 50)] with u hu
    exact Nat.le_floor (by simpa [tenth] using hu)
  obtain ⟨T,good⟩ := eventually_atTop.mp ((eventually_ready (c := c) hp).and large)
  have p : 1 ≤ height (T^2) := le_max_left _ _
  have lp : 0 < height (T^2) := zero_lt_one.trans_le p
  let d := min (c/(6*2^β)) (1/(8*(height (T^2))^β))
  have pos : 0 < d := by unfold d; positivity
  have small : d*(height (T^2))^β ≤ 1/8 := by
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (height (T^2))^β)).trans
    have h : 0 < (height (T^2))^β := by positivity
    exact le_of_eq (by field_simp)
  have a := le_mul_of_one_le_right pos.le (one_le_rpow p hp.le)
  refine ⟨T,d,pos,by linarith,min_le_left _ _,good,?_⟩
  intro α t ap ab tp tt
  have b : height t ≤ height (T^2) := max_le (le_max_left _ _)
    ((log_le_log tp tt.le).trans (le_max_right _ _))
  have e : 0 ≤ height t := zero_le_one.trans (le_max_left _ _)
  have l := (rpow_le_rpow e b ap.le).trans (rpow_le_rpow_of_exponent_le p ab)
  exact (mul_le_mul_of_nonneg_left l pos.le).trans_lt (by linarith only [small])

theorem scale (ab : α ≤ β) (dp : 0 < d) (dc : d ≤ c/(6*2^β))
    (ready : Ready β c u) : 6*(d*(height (u^2))^α) ≤ c*(log u)^α := by
  have a := ready.logR
  have la : 0 < log u := zero_lt_one.trans_le a
  have e : height (u^2) = 2*log u := by
    rw [height,Real.log_pow,Nat.cast_ofNat,max_eq_right (by linarith : 1 ≤ 2*log u)]
  rw [e,Real.mul_rpow (by norm_num) (by linarith : 0 ≤ log u)]
  have k : (2:ℝ)^α ≤ 2^β := rpow_le_rpow_of_exponent_le (by norm_num) ab
  have i := (le_div_iff₀ (by positivity : 0 < (6:ℝ)*2^β)).mp dc
  have j := mul_le_mul_of_nonneg_left k dp.le
  rw [← mul_assoc d,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [i,j]) (by positivity)

end Growth.NormalTails
end

/- From the relative short-series theorem to a test at the geometric
mean of the two radii. No global finiteness assumption. -/
@[expose] public noncomputable section

namespace Growth.NormalTest
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Walks
open NormalPoint NormalTails Finset Real
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {m : ℕ} {α β c d q t u r R : ℝ}

/-- The integral scales produced by the two relative volume estimates. -/
theorem ints (h : Ready β c u) (ab : α ≤ β) (cp : 0 < c)
    (small : 6*t ≤ c*(log u)^α) (large : 1/4 ≤ t) :
    ((⌊2*t⌋₊+1:ℕ) : ℝ) ≤ c*(log u)^α ∧ ⌊2*t⌋₊+1 ≤ ⌊tenth u⌋₊ := by
  have b : ((⌊2*t⌋₊+1:ℕ):ℝ) ≤ c*(log u)^α := by
    push_cast
    linarith only [small,large,Nat.floor_le (by linarith : 0 ≤ 2*t)]
  have s := b.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h.logR ab) cp.le)
  refine ⟨b,Nat.le_floor ?_⟩
  have v := Nat.cast_nonneg (α:=ℝ) (⌊2*t⌋₊+1:ℕ)
  linarith only [h.room,s,v]

theorem width (pos : 0 < m) (cert : RelativeCertificate.{0} α c)
    (ab : α ≤ β) (h : Ready β c u) (hi : 50 ≤ ⌊tenth u⌋₊)
    (vol : (m:ℝ)*u^2 ≤ q)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (small : 6*logRatio A q ≤ c*(log u)^α) (large : 1/4 ≤ logRatio A q)
    (per : test (ball A u) (ball A (m*u)) m) :
    ∀ x : G, x ∈ ball A (m*u) := by
  classical
  obtain ⟨cap,n⟩ := ints h ab cert.positive small large
  have up : 0 ≤ u := by linarith only [h.large]
  have hard : m*⌊u⌋₊^2 ≤ ⌊q⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le up) 2) (Nat.cast_nonneg _)).trans vol
  have room : m*⌊u⌋₊ ≤ ⌊(m:ℝ)*u⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le up) (Nat.cast_nonneg _)
  have s : Alphabet (marking A) := ⟨mark_unit A,mark_inv A⟩
  have e : test ((marking A)^⌊u⌋₊) ((marking A)^(m*⌊u⌋₊)) m :=
    fun x hx f => per x hx (fun y hy => s.pad (f y hy) room)
  have top' : gen (marking A) = ⊤ := mark_gen A top
  have k := NormalChoose.cover s top' hi (Nat.succ_pos ⌊2*logRatio A q⌋₊) n pos h.fit hard
    (count_ratio A q) (NormalCert.applyCert cert h.large cap) e
  exact fun x => s.pad (k x) room

end Growth.NormalTest
end
