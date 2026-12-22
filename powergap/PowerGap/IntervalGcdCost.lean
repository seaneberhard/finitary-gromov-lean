/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PowerGap.IntervalCircleDeficit
public import PowerGap.IntervalCoreCover
public import PowerGap.IntervalCountingBlock
public import PowerGap.IntervalFixedRange
public import PowerGap.IntervalJetRoom
public import PowerGap.IntervalJetSeparation
public import PowerGap.IntervalSmallInitial
public import PowerGap.IntervalSphericalCode
public import PowerGap.IntervalTermLabels
public import PowerGap.IntervalWordTest
public import PowerGap.PilotPrelude

/-! A trace cluster is covered with a single phase record and a square-dimensional record. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The length and tolerance inequalities for obtaining a common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Charging the common square record and the phase choice in a trace cluster. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t e d j : ℕ}

theorem common_cost (e : ℕ) (big : 6000001 ≤ t) :
    (t^50+3)*2 + (t^40+3)*((160*t^((Rotations.Interval.splitAt e)+25))*(160*t^((Rotations.Interval.splitAt e)+25))) ≤ t^(2*(Rotations.Interval.splitAt e)+200) := by
  have tp : 0 < t := by omega
  have h (n : ℕ) : t^n+3 ≤ t^(n+1) := by
    rw [pow_succ']
    have g := Nat.mul_le_mul_right (t^n) (show 4 ≤ t by omega)
    have v := pow_pos tp n
    omega
  have u : 160*t^((Rotations.Interval.splitAt e)+25) ≤ t^(((Rotations.Interval.splitAt e)+25)+1) := by
    rw [pow_succ' t ((Rotations.Interval.splitAt e)+25)]
    exact Nat.mul_le_mul_right _ (by omega)
  refine (Nat.add_le_add (Nat.mul_le_mul (h 50) (show 2 ≤ t^1 by simpa using (show 2 ≤ t by omega)))
    (Nat.mul_le_mul (h 40) (Nat.mul_le_mul u u))).trans ?_
  simp only [← pow_add]
  exact power_add (by omega) (by omega) (by omega)

theorem common_total (big : 6000001 ≤ t) (lo : t^e ≤ d) (room : (2*(Rotations.Interval.splitAt e)+200) ≤ e+(j+4)) :
    2^(d*t^(j+4))*2^((t^50+3)*2+(t^40+3)*((160*t^((Rotations.Interval.splitAt e)+25))*(160*t^((Rotations.Interval.splitAt e)+25)))) ≤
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Charge the square of the chosen rank on a common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
      (coreH t) (coreM t) (t^((Rotations.Interval.splitAt e)+25)) := by
  have v := pow_pos (by omega : 0 < t) ((Rotations.Interval.splitAt e)+25)
  have x : 4 * t^((Rotations.Interval.splitAt e)+25) < finrank ℝ E := by
    have l := g.lo
    exact (Nat.mul_lt_mul_of_pos_right (by omega : 4 < t) v).trans_le
      ((pow_succ' t ((Rotations.Interval.splitAt e)+25)).symm.le.trans ((Nat.pow_le_pow_right (by omega)
        (show ((Rotations.Interval.splitAt e)+25)+1 ≤ e by unfold Rotations.Interval.splitAt; split <;> omega)).trans g.lower))
  exact ⟨pow_pos (by decide) _,pow_pos (by decide) _,(arcThreshold_pos big e).le,
    arcThreshold_small big g.lo,arcThreshold_few_at (by omega) big g.lo g.upto,
    inv_nonneg.mpr (tower_pos _ _).le,core_room big,x,
    (core_walk big g.max).trans (by exact_mod_cast v),inv_nonneg.mpr (tower_pos _ _).le,
    core_many big g.max⟩

theorem Common.thin [Finite I] (p : Common t D J S R) (big : 6000001 ≤ t)
    (g : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : Early D J (arcThreshold t e) θ) (le : (tower t 39)⁻¹ ≤ δ)
    (room : (2*(Rotations.Interval.splitAt e)+200) ≤ e+(j+4))
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ 2^(finrank ℝ E*t^(j+4))) :
    price S R δ ≤ 2^(finrank ℝ E*t^(j+5)) :=
  (CoreGuard.cluster p s b (l := t^50) (q := t^40) (common_budget big g)
    ((core_limit big).trans le) cap).trans (common_total big g.lower room)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! If no restart is available, the ambient block is already large. This improves the subsequent comparison of scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
    (many : 2^(finrank ℝ E*t^2579986) < price S R ((weak big).ρ 0)) :
    2579979+(i+i) ≤ e+1 := by
  by_contra! h
  apply many.not_ge
  have lo := scale.lo
  refine Common.thin guard (j := 2579981) big scale s b
    ((inv_anti₀ (tower_pos _ _) (tower_mono big (by decide : 4 ≤ 39))).trans
      (gap_initial_width big)) (by unfold Rotations.Interval.splitAt; split <;> omega) ?_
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Approximate agreement of conjugates puts the image vectors in a small common range. A square test removes pairs with large real inner product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
    (top : e < 2686000) (fit : i+2 ≤ 311557) (rank : 2*i ≤ max 2016 (2*((min e 3000001-2686000)/3)+16)) (h : SparseAd t e W H) :
    finrank ℝ H ≤ finrank ℝ E*t^(2579299-i) := by
  have room := projected_level big top scale.lower fit rank
  refine h.2.1.trans ?_
  calc
    _ ≤ t*t^(2*e+2-(powerLength t (finrank ℝ E))) := Nat.mul_le_mul_right _ (by omega)
    _ = t^(2*e+2-(powerLength t (finrank ℝ E))+1) := (pow_succ' t _).symm
    _ ≤ t^(e+(2579299-i)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ scale.lower

variable [Nontrivial E]

theorem SafeFamily.projected (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (thin : ThinFamily S R J)
    (fit : i+2 ≤ 311557) (lo : 2263222 ≤ j) (hi : j ≤ 2579399)
    (pos : 1 ≤ i) (angle : max j (2579299-i) < j+(i-1+(i-1))) {Y : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)}
    (cut : ‖Y*Hᗮ.starProjection‖ ≤ 1/2) (rank : finrank ℝ H ≤ finrank ℝ E*t^(2579299-i))
    (moved : ∀ x ∈ S, ‖Y (point (R x))-point (R x)‖ ≤ invPower t (i+2)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  obtain ⟨Q,r,v,unit,u⟩ := fixed_images (v := fun x => point (R x)) cut
    (fun _ _ => point_unit _) (gap_tiny big i) moved
  refine p.cheap_count big scale s b thin pos (by omega) (by omega) (by omega)
    (r.trans (rank.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < t) (le_max_right j (2579299-i))))))
    (le_max_left j (2579299-i)) (by omega)
    angle v unit ?_
  intro x hx y hy
  have a := u x hx y hy
  rw [point,point,frame_pair] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! One enlarged ball suffices for all the original pairs, conjugating pairs and subsequent restart candidates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
    le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide : 314363 ≠ 0) _)
  have b := a.trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 2) (arcLength_pos t)))
  rw [show 12*orbitLength t q j = 2*orbitLength t q j*6 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q step)) b

theorem gap_base (big : 6000001 ≤ t) (q : ℕ) : q+1 ≤ gapSpan t q n := by
  have x : q+1 ≤ orbitLength t q 0 := by simpa using orbit_poly big q 0 0 (by decide)
  have r := gap_wide_twelve big q (Nat.zero_le n)
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Both the individual powers used in the minor and the products used in the common-subspace argument fit in the same ball. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
  have v := core_lengths (a := openingPowers t-1) big (by decide : 62 ≤ 318361)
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The excess block dimension finances the more accurate comparison of the two word balls. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def gapCharge (i : ℕ) := 2579499-(i+i+i)

theorem Ready.gap_rank (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 311557)
    (b : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J) :
    2579979+(l+l) ≤ e+1 := by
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
end BGT.Gap.Power.Rotations.Interval
end

/-! At a high-dimensional scalar block the conjugacy mesh estimate uses the shorter-parameter inductive hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
    (s : Summand.Parameters t e l (finrank ℝ E) (Rotations.Interval.splitAt e+25) K₁ h₁ J₁ p₁ z₁)
    (span : Rotations.Interval.splitAt e+2*l+220 ≤ e)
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Payment for restricted summands at the first and subsequent orbit windows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 50000000
set_option maxHeartbeats 1500000

variable {t d e i v : ℕ}

theorem window_split (lo : 2579995 ≤ e) :
    2*Rotations.Interval.splitAt e ≤ e + 2577004 := by
  rw [splitAt_eq]
  omega

theorem window_length {K : ℕ} (hi : e ≤ 3000001) (lo : 2686000 ≤ e)
    (len : K = 2*min 159000 (max 1700 ((e-2577199)/2))) :
    e ≤ K+2682101 ∧ K+2577199 ≤ e := by
  omega

theorem early_payment {χ : ℕ} (pilot : PilotScale t) (rapid : RapidScale t) (big : 6000001 ≤ t)
    (scale : BlockScale t d e) (cap : d ≤ t^3000001)
    (lo : openIndex e+2 ≤ v) (hi : v ≤ 210016) (sharp : 2*v+2579999 ≤ e+34)
    (floor : openIndex e ≤ χ) (_enough : min (v-2) 330000 ≤ χ) (capχ : χ ≤ v) :
    LocalPayment t (e-(min (2*v) 314300-350)) (min (2*v) 314300-350+4-openIndex e)
      (e+(2579499+openIndex e+χ-2*v)-openIndex e) ∧
    Summand.Parameters t e (openIndex e) d (Rotations.Interval.splitAt e+25) (min (2*v) 314300)
      (min (2*v) 314300-350) (2579499+openIndex e+χ-2*v) (t^316) (χ+2579599-2*v) := by
  have top := scale.hi
  have first : 1000 ≤ openIndex e := by unfold openIndex; omega
  have last : openIndex e ≤ 311550 := by unfold openIndex; omega
  have edge : e ≤ 2686003 + 3*openIndex e ∨ 311500 = openIndex e := by unfold openIndex; omega
  have up := scale.upto
  constructor
  · by_cases short : e-(min (2*v) 314300-350) ≤ 2750000
    · apply pilot_payment pilot big <;> omega
    · apply rapid_payment rapid big <;> omega
  refine ⟨big,by omega,scale.lower,up,cap,by omega,by omega,?_,by omega,?_,by omega,?_⟩
  · have sp := window_split scale.lo
    omega
  · refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 384 ≤ t) up)) ?_
    rw [← pow_succ',← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · omega

theorem ordinary_payment (pilot : PilotScale t)
    (big : 6000001 ≤ t) (scale : BlockScale t d e) (cap : d ≤ t^3000001)
    (high : 2686000 ≤ e) (lo : 20 ≤ i) (last : i ≤ 311557)
    (edge : 2*i ≤ max 2016 (2*((e-2686000)/3)+30)) :
    LocalPayment t (e-(powerLength t d-150)) (powerLength t d-150+4-i)
      (e+(2579489-2*i)-i) ∧
    Summand.Parameters t e i d (Rotations.Interval.splitAt e+25) (powerLength t d)
      (powerLength t d-150) (2579489-2*i) 1 (gapCharge i) := by
  have top := scale.hi
  have up := scale.upto
  have len : powerLength t d = 2*min 159000 (max 1700 ((e-2577199)/2)) := by
    rw [powerLength, scale.log_eq]
  generalize powerLength t d = K at len ⊢
  obtain ⟨kmin,kmax⟩ := window_length top high len
  have ec : 3*i+2682900 ≤ e := by omega
  have km : K ≤ 318000 := by omega
  have reserve : i+1000 ≤ K := by omega
  clear edge len
  constructor
  · apply pilot_payment pilot big <;> omega
  refine ⟨big,by omega,scale.lower,up,cap,lo,last,?_,by omega,?_,by omega,?_⟩
  · have sp := window_split scale.lo
    omega
  · rw [mul_one]
    refine lt_of_le_of_lt (Nat.mul_le_mul (by omega : 384 ≤ t) up) ?_
    rw [← pow_succ',← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · unfold gapCharge; omega

theorem window_edge (scale : BlockScale t d e) (wide : 2581900 ≤ e)
    (edge : 2*i ≤ max 2016 (2*((e-2686000)/3)+30)) :
    Rotations.Interval.splitAt e + 2*i+220 ≤ e := by
  have top := scale.hi
  have base := scale.lo
  rw [splitAt_eq]
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An explicit power bound for each local factor in the divisor count. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

private theorem pow_step {x y u p : ℕ} (pos : 0 < u)
    (step : (u+1)^14 ≤ u^14*p) (lo : u ≤ x) (n : x^14 ≤ y) :
    (x+1)^14 ≤ y*p := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < u^14)
  calc
    _ = (u*(x+1))^14 := (mul_pow _ _ _).symm
    _ ≤ ((u+1)*x)^14 := Nat.pow_le_pow_left (by rw [mul_add,add_mul]; omega) _
    _ = (u+1)^14*x^14 := mul_pow _ _ _
    _ ≤ u^14*p*y := Nat.mul_le_mul step n
    _ = _ := by rw [mul_assoc,mul_comm p]

private theorem low_factor {p : ℕ} (hp : 2 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ 2^70*p^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    by_cases h : v+2 ≤ 32
    · exact (Nat.pow_le_pow_left h 14).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    rw [pow_succ p,← mul_assoc]
    exact pow_step (u := 32) (by decide)
      (le_trans (by decide : 33^14 ≤ (32:ℕ)^14*2) (Nat.mul_le_mul_left _ hp))
      (by omega) ih

private theorem mid_factor {p : ℕ} (hp : 512 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ 2^5*p^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rcases v with _|v
    · rw [pow_one]
      exact (le_refl ((2:ℕ)^14)).trans (Nat.mul_le_mul_left (2^5) hp)
    rw [pow_succ p,← mul_assoc]
    exact pow_step (u := 2) (by decide)
      (le_trans (by decide : 3^14 ≤ (2:ℕ)^14*512) (Nat.mul_le_mul_left _ hp))
      (by omega) ih

private theorem high_factor {p : ℕ} (hp : 16384 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ p^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ p]
    exact pow_step (u := 1) (by decide) (by simpa using hp) (by omega) ih

theorem divisor_factor {p : ℕ} (hp : 2 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ ((if p < 512 then 2^70 else 1) *
     (if p < 16384 then 2^5 else 1))*p^v := by
  split
  · split
    · exact (low_factor hp v).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide)))
    · omega
  · split
    · rw [one_mul]
      exact mid_factor (by omega) v
    · rw [one_mul,one_mul]
      exact high_factor (by omega) v

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Charging every common divisor to the multiples of that divisor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

theorem gcd_charge {q j r : ℕ} (hq : 0 < q) (hr : 0 < r) (div : q ∣ j*r) :
    q ≤ q.gcd j*r := by
  have h : q ∣ Nat.gcd (q*r) (j*r) := Nat.dvd_gcd (dvd_mul_right _ _) div
  rw [Nat.gcd_mul_right] at h
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left j hq) hr) h

theorem gcd_total {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ∑ j ∈ range M, q.gcd (j+1) ≤ q.divisors.card*M := by
  calc
    _ ≤ ∑ j ∈ range M, ∑ r ∈ q.divisors, if r ∣ j+1 then r else 0 := by
      refine sum_le_sum (fun j _ => ?_)
      have d := Nat.gcd_dvd_right q (j+1)
      have a : q.gcd (j+1) ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩
      exact (ite_eq_left d : (if q.gcd (j+1) ∣ j+1 then q.gcd (j+1) else 0) = _).symm.le.trans
        (single_le_sum (f := fun r => if r ∣ j+1 then r else 0) (fun _ _ => Nat.zero_le _) a)
    _ ≤ ∑ _ ∈ q.divisors, M := by
      rw [sum_comm]
      refine sum_le_sum fun r _ => ?_
      rw [← sum_filter,sum_const, Nat.card_multiples,smul_eq_mul,mul_comm]
      apply Nat.mul_div_le
    _ = _ := by rw [sum_const,smul_eq_mul]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval
end
