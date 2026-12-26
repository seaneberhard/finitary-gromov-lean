/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctCountingBlock
public import PowerGap.SuccinctJetRoom
public import PowerGap.SuccinctJetSeparation
public import PowerGap.SuccinctPlaneCommon
public import PowerGap.SuccinctPowerCorrelation
public import PowerGap.SuccinctScreenExistence
public import PowerGap.SuccinctSmallInitial
public import PowerGap.SuccinctSphericalCode
public import PowerGap.SuccinctSymLaw

/-! The same packing code accepts any cutoff and depth in the displayed ranges. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}
variable [Nontrivial E] {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H Q N t m k M : ℕ} {a ε θ u : ℝ} {D : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem Screen.card {i j l r : ℕ} (big : 6000001 ≤ t)
    (w : Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K) (b : Early D J ε θ) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (S : Finset I) (f : I → Rot E) (safe : EarlyFamily D J H Q S f) (thin : ThinFamily S f J)
    (v : I → F) (unit : ∀ i ∈ S, ‖v i‖ = 1)
    (dim : finrank ℝ E ≤ t^3000001) (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (room : 2+r ≤ j) (cap : j ≤ l) (hi : l ≤ 3000001) (angle : l < j+(i+i))
    (deg : orderDegree N t Q m ≤ finrank ℝ E*t^r)
    (decay : a^N ≤ invPower t (i+1)^(finrank ℝ E*t^j))
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |⟪v x,v y⟫| ≤ invPower t (i+2) ∨
      Resonance J Q ((f x)⁻¹*f y)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have tp : 0 < t := by omega
  have dp : 0 < finrank ℝ E := finrank_pos
  have small := filter_small big dp dim size deg room cap angle
  have h := w.rank s b en tiny (fun x : S => f x) (fun x y => safe x x.property y y.property)
    (fun x y e => thin x x.property y y.property (fun l => e (Subtype.ext l)))
    (fun x => v x) (fun x => unit x x.property) le_rfl (by positivity) decay
    (fun x y e => (pair x x.property y y.property (fun l => e (Subtype.ext l))).imp_left
      (fun g => (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans
        (invPower_gain big (by omega) (by norm_num)))) small
  rw [Fintype.card_coe] at h
  exact h.trans (filter_price big dp dim size deg room cap hi)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Order-two resonance filtering in a lower-dimensional projection, with a polynomial smaller than the singular minor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000
variable {t e d j i f : ℕ}

open BGT.Gap.Power.Rotations.Succinct.Sketch.Spectrum
variable [Nontrivial E] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem screen_arithmetic_CheapScreen {e : ℕ} (lo : 2114045 ≤ e) :
    4 ≤ (e - (Rotations.Succinct.splitAt e + 10)) / 2 := by
  unfold Rotations.Succinct.splitAt
  split <;> omega

theorem SafeFamily.cheap_count (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (thin : ThinFamily S R J)
    (smin : 1 ≤ i) (smax : i ≤ 3000001)
    (cap : j+5 ≤ 465200+1650410) (room : 1650432 ≤ j)
    (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (lo : j ≤ l) (hi : l ≤ 3000001) (angle : l < j+(i-1+(i-1)))
    (v : I → F) (unit : ∀ x ∈ S, ‖v x‖ = 1)
    (close : ∀ x ∈ S, ∀ y ∈ S,
      |⟪v x,v y⟫| ≤ |tau (op ((R x)⁻¹*R y))| + 8*invPower t (i+2)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (by decide : 0 < 2)
    (le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide : 461301 ≠ 0) _))
    (by decide : 3 ≤ 1650410) (by decide)
    (screen_arithmetic_CheapScreen scale.lo) (by decide : 3 < 465200)
    (by decide : 465200 < 465201)
  have safe : EarlyFamily D J (arcLength t) 2 S R := by
    intro x hx y hy
    have u := p x hx y hy
    exact ⟨u.central,fun k hk => u.powers k (hk.trans (Nat.mul_le_mul_right _ (openingPowers_two big)))⟩
  have deg := degree_price big (show 2 ≤ t^1 by rw [pow_one]; omega) (finrank ℝ E) 1650410
  have decay : (tower t 465200)⁻¹^(finrank ℝ E*t^1650410) ≤
      invPower t (i-1+1)^(finrank ℝ E*t^j) := by
    refine le_trans ?_ (resonance_decay_at big (scale.large big) cap (by omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := i-1) (j := j) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) S R safe thin v unit scale.max size
    (by omega : 2+(1650410+1+19) ≤ j) lo hi angle deg decay ?_
  intro x hx y hy ne
  have m := EarlyOrbit.mem (safe x hx y hy) (by decide) (arcLength_pos t)
  rcases le_or_gt (bias J (((R x)⁻¹*R y)^2)) (1/100) with a|a
  · have u := b.low m (thin x hx y hy ne) a
    have y₀ := (Complex.abs_re_le_norm (ctau J (op ((R x)⁻¹*R y)))).trans u
    rw [show i-1+2=i+1 by omega]
    exact Or.inl ((close x hx y hy).trans ((add_le_add y₀ le_rfl).trans (gap_room big i)))
  exact Or.inr ⟨2,mem_Icc.mpr ⟨by decide,le_rfl⟩,a⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Record the compression on a common subspace. Both sides of every difference can be estimated since the centered letters include all relative elements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] [Finite I]

theorem CoreGuard.charge (p : CoreGuard D J H m S R) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε η ((2:ℝ)^q)⁻¹ H m r)
    (le : 10*((2:ℝ)^q)⁻¹ ≤ δ)
    (base : ∀ i ∈ S, ∀ j ∈ S, 1/100 < bias J ((R i)⁻¹*R j) ∧ NearOn ((R i)⁻¹*R j) 1 (r+r) (3*η)) :
    price S R δ ≤ 2^((q+3)*((160*r)*(160*r))) := by
  rcases eq_empty_or_nonempty S with e|⟨j,hj⟩
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  obtain ⟨C,inside,all⟩ := p
  have sub : relatives S R ⊆ C := by
    intro X x
    obtain ⟨⟨i,h⟩,u,rfl⟩ := mem_image.mp x
    exact inside i (mem_product.mp u).1 h (mem_product.mp u).2
  have a : ∀ V ∈ relatives S R, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    intro X x
    obtain ⟨⟨i,h⟩,u,rfl⟩ := mem_image.mp x
    exact base i (mem_product.mp u).1 h (mem_product.mp u).2
  obtain ⟨A,P,g,w,f⟩ := (all.subset sub).common s b z a
  let Z := fun i => (R j)⁻¹*R i
  have y (i : I) (hi : i ∈ S) : Z i ∈ relatives S R :=
    mem_image.mpr ⟨(j,i),mem_product.mpr ⟨hj,hi⟩,rfl⟩
  have y' (i : I) (hi : i ∈ S) : (Z i)⁻¹ ∈ relatives S R := by
    simp only [Z,mul_inv_rev,inv_inv]
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  obtain ⟨u,num,col⟩ := realization S (fun i => compression P (Z i)) ((2:ℝ)^q)⁻¹
  refine cells.bound ⟨u,num.trans ((compression_cost P S Z q).trans ?_),?_⟩
  · gcongr
  intro i hi k hk ne eq
  have g := (core_compression w (f _ (y i hi)) (f _ (y k hk))
    (f _ (y' i hi)) (f _ (y' k hk)) (col i hi k hk ne eq)).trans le
  unfold Z at g
  rwa [map_mul op,map_mul op,← mul_sub,op_left] at g

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A trace cluster is covered with a single phase record and a square-dimensional record. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] [Finite I]

omit [FiniteDimensional ℝ E] [Nontrivial E] [Finite I] in
theorem CoreGuard.subset {T : Finset I} (p : CoreGuard D J H m S R) (g : T ⊆ S) :
    CoreGuard D J H m T R := by
  obtain ⟨C,h,b⟩ := p
  exact ⟨C,fun _ x _ y => h _ (g x) _ (g y),b⟩

theorem CoreGuard.phase (p : CoreGuard D J H m S R) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε ((2:ℝ)^l)⁻¹ ((2:ℝ)^q)⁻¹ H m r) (le : 10*((2:ℝ)^q)⁻¹ ≤ δ)
    (high : ∀ i ∈ S, EarlyOrbit D J H 1 (V⁻¹*R i) ∧ 1/100 < bias J (V⁻¹*R i)) :
    price S R δ ≤ 2^((l+3)*2+(q+3)*((160*r)*(160*r))) := by
  rcases eq_empty_or_nonempty S with e|ne
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  let Y := fun i => V⁻¹*R i
  have ex (i : I) : ∃ u : ℂ, i ∈ S → ‖u‖ = 1 ∧
      NearOn (Y i) (scaleMatrix J u) r ((2:ℝ)^l)⁻¹ := by
    by_cases h : i ∈ S
    · obtain ⟨u,w⟩ := NearOn.arc s (high i h).1 b z.powers z.nn z.tiny z.few z.scale z.room
        (high i h).2
      exact ⟨u,fun _ => w⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose u y using ex
  have fee := unit_family_cost S u (fun i hi => (y i hi).1.le) l
  rw [Complex.finrank_real_complex] at fee
  obtain ⟨T,h,_,c,f⟩ := select_data ne z.scale fee (fun i => op (R i)) δ
  rw [pow_add]
  refine c.trans (Nat.mul_le_mul_left _ ((p.subset h).charge s b z le ?_))
  have low (i) (hi : i ∈ T) : 1-bias J (Y i) ≤ ε^2 :=
    b.upper _ ((high i (h hi)).1.mem (by decide) z.powers) (high i (h hi)).2
  intro i hi j hj
  rw [show (R i)⁻¹ * R j = (Y i)⁻¹ * Y j by unfold Y; group]
  refine ⟨bias_step s z.nn z.tiny (by rw [bias_reverse s]; exact low i hi) (low j hj),?_⟩
  exact (y i (h hi)).2.translate (y j (h hj)).2 s (f i hi j hj)

theorem CoreGuard.cluster (p : CoreGuard D J H m S R) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε ((2:ℝ)^l)⁻¹ ((2:ℝ)^q)⁻¹ H m r) (le : 10*((2:ℝ)^q)⁻¹ ≤ δ)
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ n) :
    price S R δ ≤ n * 2^((l+3)*2+(q+3)*((160*r)*(160*r))) := by
  obtain ⟨C,inside,access⟩ := p
  rcases eq_empty_or_nonempty S with e|ne
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  let score := fun i j => bias J ((R i)⁻¹*R j)
  have sym (i j) : score i j = score j i := by
    rw [show score i j = bias J ((R i)⁻¹*R j) from rfl,← bias_reverse s,
      mul_inv_rev,inv_inv]
  have self (i) (_ : i ∈ S) : 1/50 ≤ score i i := by
    simp only [score,inv_mul_cancel,bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
    norm_num
  have bound (T : Finset I) (t : T ⊆ S)
      (g : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → score i j < 1/50) : T.card ≤ n :=
    cap T t fun i hi j hj e =>
      b.small ((access.one z.steps (inside i (t hi) j (t hj))).mem (by decide) z.powers) z.nn z.tiny (g i hi j hj e)
  obtain ⟨T,h,j,hj,c,u⟩ := score_cluster S ne (fun i => op (R i)) δ score (1/50)
    sym self bound
  have p : CoreGuard D J H m S R := ⟨C,inside,access⟩
  refine c.trans (Nat.mul_le_mul_left _ ((p.subset h).phase (V := R j) s b z le ?_))
  intro i hi
  exact ⟨access.one z.steps (inside j hj i (h hi)),
    (by norm_num : (1:ℝ)/100 < 1/50).trans_le (u i hi)⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The length and tolerance inequalities for obtaining a common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t d : ℕ}

def coreH (t : ℕ) : ℕ := 2^(t^60)
def coreM (t : ℕ) : ℕ := 2^(t^45)

theorem coreH_cast (t : ℕ) : (coreH t:ℝ) = tower t 60 := by
  rw [coreH,tower,Nat.cast_pow,Nat.cast_ofNat]

theorem coreM_cast (t : ℕ) : (coreM t:ℝ) = tower t 45 := by
  rw [coreM,tower,Nat.cast_pow,Nat.cast_ofNat]

theorem core_room (big : 6000001 ≤ t) :
    8/(coreH t:ℝ) ≤ ((tower t 50)⁻¹)^2 := by
  rw [coreH_cast,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) 2),
    one_mul]
  exact (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
    (tower_raise big (by decide : 50 < 51) (by omega)) (sq_nonneg _) (tower_pos _ _).le).trans
    (radix_product big (by decide) (by decide))

theorem core_walk (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) * (5*(coreM t:ℝ)*(tower t 50)⁻¹)^2 ≤ 1 := by
  rw [coreM_cast,← div_eq_mul_inv,div_pow,← mul_div_assoc,
    div_le_iff₀ (pow_pos (tower_pos _ _) _),one_mul]
  have a : 5*tower t 45 ≤ tower t 46 :=
    (mul_le_mul_of_nonneg_right ((by norm_num : (5:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (tower_pos t 45).le).trans (radix_product big (by decide) (by decide))
  refine le_trans ?_ (le_self_pow₀ (tower_one t 50) (by decide : 2 ≠ 0))
  exact (mul_le_mul (strong_dim big dim 3 (by decide))
    ((pow_le_pow_left₀ (by have := tower_pos t 45; positivity) a 2).trans
      (tower_raise big (by decide : 46 < 47) (by omega))) (sq_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide))

theorem core_many (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    4*(d:ℝ) < (coreM t:ℝ)*((tower t 40)⁻¹)^2 := by
  rw [coreM_cast,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
  have a : 4*(d:ℝ) < tower t 4 := by
    have h := (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (strong_dim big dim 3 (by decide)) (Nat.cast_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide : 3 < 4) (by decide))
    linarith only [h,tower_pos t 4]
  exact (mul_lt_mul_of_pos_right a (pow_pos (tower_pos _ _) _)).trans_le
    ((mul_le_mul_of_nonneg_left (tower_raise big (by decide : 40 < 41) (by omega))
      (tower_pos t 4).le).trans (radix_product big (by decide) (by decide)))

theorem core_limit (big : 6000001 ≤ t) :
    10*(tower t 40)⁻¹ ≤ (tower t 39)⁻¹ :=
  tower_fraction big (by decide : 3 < 40) (by decide)
    ((by norm_num : (10:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Charging the common square record and the phase choice in a trace cluster. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t e d j : ℕ}

theorem common_cost (e : ℕ) (big : 6000001 ≤ t) :
    (t^50+3)*2 + (t^40+3)*((160*t^((Rotations.Succinct.splitAt e)+25))*(160*t^((Rotations.Succinct.splitAt e)+25))) ≤ t^(2*(Rotations.Succinct.splitAt e)+200) := by
  have tp : 0 < t := by omega
  have h (n : ℕ) : t^n+3 ≤ t^(n+1) := by
    rw [pow_succ']
    have g := Nat.mul_le_mul_right (t^n) (show 4 ≤ t by omega)
    have v := pow_pos tp n
    omega
  have u : 160*t^((Rotations.Succinct.splitAt e)+25) ≤ t^(((Rotations.Succinct.splitAt e)+25)+1) := by
    rw [pow_succ' t ((Rotations.Succinct.splitAt e)+25)]
    exact Nat.mul_le_mul_right _ (by omega)
  refine (Nat.add_le_add (Nat.mul_le_mul (h 50) (show 2 ≤ t^1 by simpa using (show 2 ≤ t by omega)))
    (Nat.mul_le_mul (h 40) (Nat.mul_le_mul u u))).trans ?_
  simp only [← pow_add]
  exact power_add (by omega) (by omega) (by omega)

theorem common_total (big : 6000001 ≤ t) (lo : t^e ≤ d) (room : (2*(Rotations.Succinct.splitAt e)+200) ≤ e+(j+4)) :
    2^(d*t^(j+4))*2^((t^50+3)*2+(t^40+3)*((160*t^((Rotations.Succinct.splitAt e)+25))*(160*t^((Rotations.Succinct.splitAt e)+25)))) ≤
      2^(d*t^(j+5)) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := (common_cost e big).trans ((Nat.pow_le_pow_right (by omega : 0 < t) room).trans
    ((pow_add t e (j+4)).le.trans (Nat.mul_le_mul_right _ lo)))
  rw [show j+5 = j+4+1 by omega,pow_succ' t (j+4),mul_left_comm d t]
  exact (Nat.add_le_add le_rfl h).trans ((two_mul _).symm.le.trans
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)))

theorem core_lengths (big : 6000001 ≤ t) {a b : ℕ} (lt : 62 ≤ b) :
    coreM t * (1*(2*coreH t)) ≤ (a+1)*(2*(2^(t^b))) := by
  have h : coreM t * coreH t ≤ 2^(t^b) := by
    rw [coreM,coreH,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (power_add (by omega) (by omega) (by omega))
  rw [one_mul,mul_left_comm]
  exact (Nat.mul_le_mul_left 2 h).trans (Nat.le_mul_of_pos_left _ (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Charge the square of the chosen rank on a common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000
variable {t e d j i f : ℕ}

variable [Nontrivial E] [DecidableEq (Rot E)]

abbrev Common (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E)
    (S : Finset I) (R : I → Rot E) := CoreGuard D J (coreH t) (coreM t) S R

omit [Nontrivial E] [DecidableEq (Rot E)] in
theorem common_budget (big : 6000001 ≤ t) (g : ArcScale t e (finrank ℝ E)) :
    CoreBudget E (arcThreshold t e) (tower t 50)⁻¹ (tower t 40)⁻¹
      (coreH t) (coreM t) (t^((Rotations.Succinct.splitAt e)+25)) := by
  have v := pow_pos (by omega : 0 < t) ((Rotations.Succinct.splitAt e)+25)
  have x : 4 * t^((Rotations.Succinct.splitAt e)+25) < finrank ℝ E := by
    have l := g.lo
    exact (Nat.mul_lt_mul_of_pos_right (by omega : 4 < t) v).trans_le
      ((pow_succ' t ((Rotations.Succinct.splitAt e)+25)).symm.le.trans ((Nat.pow_le_pow_right (by omega)
        (show ((Rotations.Succinct.splitAt e)+25)+1 ≤ e by unfold Rotations.Succinct.splitAt; split <;> omega)).trans g.lower))
  exact ⟨pow_pos (by decide) _,pow_pos (by decide) _,(arcThreshold_pos big e).le,
    arcThreshold_small big g.lo,arcThreshold_few_at (by omega) big g.lo g.upto,
    inv_nonneg.mpr (tower_pos _ _).le,core_room big,x,
    (core_walk big g.max).trans (by exact_mod_cast v),inv_nonneg.mpr (tower_pos _ _).le,
    core_many big g.max⟩

theorem Common.thin [Finite I] (p : Common t D J S R) (big : 6000001 ≤ t)
    (g : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : Early D J (arcThreshold t e) θ) (le : (tower t 39)⁻¹ ≤ δ)
    (room : (2*(Rotations.Succinct.splitAt e)+200) ≤ e+(j+4))
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ 2^(finrank ℝ E*t^(j+4))) :
    price S R δ ≤ 2^(finrank ℝ E*t^(j+5)) :=
  (CoreGuard.cluster p s b (l := t^50) (q := t^40) (common_budget big g)
    ((core_limit big).trans le) cap).trans (common_total big g.lower room)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! If no restart is available, the ambient block is already large. This improves the subsequent comparison of scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {δ ε : ℝ} {L l k t e j m n i a z : ℕ}
  {I : Type} {S : Finset I} {R : I → Rot E} {D : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem gap_initial_width (big : 6000001 ≤ t) : (tower t 4)⁻¹ ≤ (weak big).ρ 0 := by
  change (tower t 4)⁻¹ ≤ widthAt (t^300000) 3 0
  refine (inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big big _ (by decide))).trans ?_
  norm_num [widthAt]

variable [Nontrivial E] [Finite I]

theorem SafeFamily.gap_rank [DecidableEq (Rot E)] (p : SafeFamily t D J S R)
    (guard : Common t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (fit : i+2 ≤ 311557)
    (many : 2^(finrank ℝ E*t^2114036) < price S R ((weak big).ρ 0)) :
    2114029+(i+i) ≤ e+1 := by
  by_contra! h
  apply many.not_ge
  have lo := scale.lo
  refine Common.thin guard (j := 2114031) big scale s b
    ((inv_anti₀ (tower_pos _ _) (tower_mono big (by decide : 4 ≤ 39))).trans
      (gap_initial_width big)) (by unfold Rotations.Succinct.splitAt; split <;> omega) ?_
  intro T sub thin
  have size : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^(min (e+1) 3000001) := by
    rw [finrank_tensorProduct]
    apply Nat.mul_le_mul_left
    rcases min_choice (e+1) 3000001 with h|h
    · rw [h]; exact scale.upto
    rw [h]; exact scale.max
  have g : SafeFamily t D J T R := fun _ x _ y => p _ (sub x) _ (sub y)
  apply g.cheap_count (i := i) big scale s b thin (by omega) (by omega)
    (by decide) (by decide) size (by omega) (by omega) (by omega)
    (fun x => point (R x)) (fun _ _ => point_unit _)
  intro x _ y _
  rw [point,point,frame_pair]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (invPower_pos big _).le)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Approximate agreement of conjugates puts the image vectors in a small common range. A square test removes pairs with large real inner product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {δ ε : ℝ} {L l k t e j m n i a z : ℕ}
  {I : Type} {S : Finset I} {R : I → Rot E} {D : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem orbit_projected_rank (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E))
    (top : e < 2535660) (fit : i+2 ≤ 311557) (rank : 2*i ≤ min 309576 (max 2016 (min e 3000001-2535660+16))) (h : SparseAd t e W H) :
    finrank ℝ H ≤ finrank ℝ E*t^(2113349-i) := by
  have room := projected_level big top scale.lower fit rank
  refine h.2.1.trans ?_
  calc
    _ ≤ t*t^(2*e+2-(powerLength t (finrank ℝ E))) := Nat.mul_le_mul_right _ (by omega)
    _ = t^(2*e+2-(powerLength t (finrank ℝ E))+1) := (pow_succ' t _).symm
    _ ≤ t^(e+(2113349-i)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ scale.lower

variable [Nontrivial E]

theorem SafeFamily.projected (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (thin : ThinFamily S R J)
    (fit : i+2 ≤ 311557) (lo : 1650432 ≤ j) (hi : j ≤ 2113449)
    (pos : 1 ≤ i) (angle : max j (2113349-i) < j+(i-1+(i-1))) {Y : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)}
    (cut : ‖Y*Hᗮ.starProjection‖ ≤ 1/2) (rank : finrank ℝ H ≤ finrank ℝ E*t^(2113349-i))
    (moved : ∀ x ∈ S, ‖Y (point (R x))-point (R x)‖ ≤ invPower t (i+2)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  obtain ⟨Q,r,v,unit,u⟩ := fixed_images (v := fun x => point (R x)) cut
    (fun _ _ => point_unit _) (gap_tiny big i) moved
  refine p.cheap_count big scale s b thin pos (by omega) (by omega) (by omega)
    (r.trans (rank.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < t) (le_max_right j (2113349-i))))))
    (le_max_left j (2113349-i)) (by omega)
    angle v unit ?_
  intro x hx y hy
  have a := u x hx y hy
  rw [point,point,frame_pair] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! One enlarged ball suffices for all the original pairs, conjugating pairs and subsequent restart candidates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

def gapSpan (t q n : ℕ) :=
  2 * orbitLength t q n * (openingPowers t * (2*arcLength t))

theorem gap_wide (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ n) :
    2*orbitLength t q j ≤ gapSpan t q n := by
  refine (Nat.mul_le_mul_left 2 (length_mono t q step)).trans (Nat.le_mul_of_pos_right _ ?_)
  exact Nat.mul_pos (by unfold openingPowers; exact pow_pos (by omega) _)
    (Nat.mul_pos (by decide) (arcLength_pos t))

theorem Ready.gap_safe (p : Ready big i h s₀ R J K)
    (w : V ∈ (relatives s₀ R)^m) (le : m ≤ 2*orbitLength t q n) :
    SafePair t ((relatives s₀ R)^gapSpan t q n) J V := by
  refine ⟨word_central p.left w,?_⟩
  intro n high
  have x : V^n ∈ ((relatives s₀ R)^m)^n := pow_mem_pow w
  rw [← pow_mul] at x
  exact pow_subset_pow_right (Ready.has_one p) (Nat.mul_le_mul le high) x

theorem Ready.gap_relatives (p : Ready big i h s₀ R J K) (q : ℕ) :
    SafeFamily t ((relatives s₀ R)^gapSpan t q n) J s₀ R := by
  intro X hx Y hy
  have a : (R X)⁻¹ * R Y ∈ (relatives s₀ R)^1 := by
    rw [pow_one]
    exact mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  exact Ready.gap_safe p a (by rw [Nat.one_le_iff_ne_zero]; unfold orbitLength; positivity)

theorem Ready.gap_orbit (p : Ready big i h s₀ R J K) (step : j ≤ n)
    (u : U ∈ (relatives s₀ R)^orbitLength t q j)
    (v : V ∈ (relatives s₀ R)^orbitLength t q j) :
    SafePair t ((relatives s₀ R)^gapSpan t q n) J (U⁻¹*V) := by
  have z := mul_mem_mul (word_inv (relatives_inv _ _) u) v
  rw [← pow_add] at z
  apply Ready.gap_safe p z
  rw [← two_mul]
  exact Nat.mul_le_mul_left _ (length_mono t q step)

theorem gap_wide_twelve (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ n) :
    12*orbitLength t q j ≤ gapSpan t q n := by
  have a : 6 ≤ openingPowers t :=
    le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide : 461203 ≠ 0) _)
  have b := a.trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 2) (arcLength_pos t)))
  rw [show 12*orbitLength t q j = 2*orbitLength t q j*6 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q step)) b

theorem gap_base (big : 6000001 ≤ t) (q : ℕ) : q+1 ≤ gapSpan t q n := by
  have x : q+1 ≤ orbitLength t q 0 := by simpa using orbit_poly big q 0 0 (by decide)
  have r := gap_wide_twelve big q (Nat.zero_le n)
  omega

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Both the individual powers used in the minor and the products used in the common-subspace argument fit in the same ball. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000
variable {t e d j i f : ℕ}

variable {h N L : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] [Finite I]
  {s : Finset I} {F : Type} {T : Finset F} {Z : F → Rot E}

theorem Ready.common (p : Ready big i h s R J K)
    (short : ∀ x ∈ T, ∀ y ∈ T, (Z x)⁻¹*Z y ∈ (relatives s R)^L)
    (fits : L*(openingPowers t*(2*arcLength t)) ≤ N) :
    Common t ((relatives s R)^N) J T Z := by
  refine ⟨(relatives s R)^L,short,?_⟩
  intro k hk W w
  rw [← pow_mul] at w
  refine ⟨word_central p.left w,?_⟩
  intro n hn
  have x : W^n ∈ ((relatives s R)^(L*k))^n := pow_mem_pow w
  rw [← pow_mul] at x
  refine pow_subset_pow_right (Ready.has_one p) (le_trans ?_ fits) x
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have v := core_lengths (a := openingPowers t-1) big (by decide : 62 ≤ 465201)
  rw [Nat.sub_add_cancel (show 1 ≤ openingPowers t from le_trans (by decide : 1 ≤ 2)
    (openingPowers_two big))] at v
  exact (Nat.mul_le_mul hk hn).trans v

theorem Ready.common_family (p : Ready big i h s R J K)
    (fits : L*(openingPowers t*(2*arcLength t)) ≤ N) (lp : 0 < L) :
    Common t ((relatives s R)^N) J s R := by
  refine Ready.common p ?_ fits
  intro x hx y hy
  apply pow_subset_pow_right (Ready.has_one p) lp
  rw [pow_one]
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem Ready.common_orbit (p : Ready big i h s R J K) (U : Rot E)
    (fits : (2*L)*(openingPowers t*(2*arcLength t)) ≤ N)
    (inside : C ⊆ (relatives s R)^L) :
    Common t ((relatives s R)^N) J (univ : Finset C) (fun X : C => U⁻¹ * (X:Rot E)) := by
  refine Ready.common p ?_ fits
  intro X _ Y _
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  have z := mul_mem_mul (word_inv (relatives_inv s R) (inside X.property)) (inside Y.property)
  rwa [two_mul,pow_add]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The excess block dimension finances the more accurate comparison of the two word balls. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

def gapCharge (i : ℕ) := 2113549-(i+i+i)

theorem Ready.gap_rank (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 311557)
    (b : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J) :
    2114029+(l+l) ≤ e+1 := by
  let := Ready.nontrivial p
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  refine SafeFamily.gap_rank (Ready.gap_relatives p q)
    (Ready.common_family p (L := 2*orbitLength t q n) le_rfl
      (by unfold orbitLength; positivity)) big arc p.units b fit ?_
  refine lt_of_lt_of_le ?_ p.bits
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by omega) (by decide)) finrank_pos)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! At a high-dimensional scalar block the conjugacy mesh estimate uses the shorter-parameter inductive hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {i h q t e : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a₀ b₀ Z : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem Ready.high_gap (p : Ready big i h s₀ R J K)
    (fund : LocalPayment t (e-h₁) (h₁+4-l) (e+J₁-l))
    (s : Summand.Parameters t e l (finrank ℝ E) (Rotations.Succinct.splitAt e+25) K₁ h₁ J₁ p₁ z₁)
    (span : Rotations.Succinct.splitAt e+2*l+220 ≤ e)
    (jw : j ≤ n) (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (y : W ∈ (relatives s₀ R)^orbitLength t q j)
    (light : PairAllowance (t^K₁) W p₁)
    (mesh : Mesh J ((relatives s₀ R)^orbitLength t q j) a₀)
    (msh : Mesh J (a₀.image (turn W)) b₀) :
    a₀.card ≤ 2^(finrank ℝ E*t^(z₁))*b₀.card := by
  let := Ready.nontrivial p
  let A := (relatives s₀ R)^orbitLength t q j
  have u : 1 ∈ A := one_mem_pow (Ready.has_one p)
  have v : A⁻¹ = A := by unfold A; rw [← inv_pow,relatives_inv]
  have left : ∀ k, ∀ V ∈ (A^2)^k, Commute J (op V) := by
    intro k V x
    unfold A at x
    rw [← pow_mul,← pow_mul] at x
    exact word_central p.left x
  have w : (A^2)^Summand.horizon t ⊆ (relatives s₀ R)^gapSpan t q n := by
    unfold A
    rw [← pow_mul,← pow_mul,← mul_assoc,mul_comm (orbitLength t q j)]
    apply pow_subset_pow_right (Ready.has_one p)
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q jw))
    have z : 1 ≤ openingPowers t := by have := openingPowers_two big;omega
    exact (Summand.horizon_le big).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_left _ z))
  exact s.count (by omega) span (divisorBase_log.trans p.scale) primeCutoff_large
    fund
    u v left p.units (none.subset w) y light mesh msh

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
