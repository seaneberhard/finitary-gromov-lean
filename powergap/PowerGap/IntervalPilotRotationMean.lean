/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotBalancedAdjoint
public import PowerGap.IntervalPilotBiasedWord
public import PowerGap.IntervalPilotCheapScreen
public import PowerGap.IntervalPilotCoreCluster
public import PowerGap.IntervalPilotMixedEntry
public import PowerGap.IntervalPilotPartOrbit
public import PowerGap.PilotPrelude

/-! The length and tolerance inequalities for obtaining a common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000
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

theorem core_walk (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    (d:ℝ) * (5*(coreM t:ℝ)*(tower t 50)⁻¹)^2 ≤ 1 := by
  rw [coreM_cast,← div_eq_mul_inv,div_pow,← mul_div_assoc,
    div_le_iff₀ (pow_pos (tower_pos _ _) _),one_mul]
  have a : 5*tower t 45 ≤ tower t 46 :=
    (mul_le_mul_of_nonneg_right ((by norm_num : (5:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (tower_pos t 45).le).trans (radix_product big (by decide) (by decide))
  refine le_trans ?_ (le_self_pow₀ (tower_one t 50) (by decide : 2 ≠ 0))
  exact (mul_le_mul (projected_dim big dim 3 (by decide))
    ((pow_le_pow_left₀ (by have := tower_pos t 45; positivity) a 2).trans
      (tower_raise big (by decide : 46 < 47) (by omega))) (sq_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide))

theorem core_many (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    4*(d:ℝ) < (coreM t:ℝ)*((tower t 40)⁻¹)^2 := by
  rw [coreM_cast,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
  have a : 4*(d:ℝ) < tower t 4 := by
    have h := (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (projected_dim big dim 3 (by decide)) (Nat.cast_nonneg _) (tower_pos _ _).le).trans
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Charging the common square record and the phase choice in a trace cluster. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t e d j : ℕ}

theorem common_cost (e : ℕ) (big : 6000001 ≤ t) :
    (t^50+3)*2 + (t^40+3)*((160*t^((Rotations.Interval.Pilot.splitAt e)+25))*(160*t^((Rotations.Interval.Pilot.splitAt e)+25))) ≤ t^(2*(Rotations.Interval.Pilot.splitAt e)+200) := by
  have tp : 0 < t := by omega
  have h (n : ℕ) : t^n+3 ≤ t^(n+1) := by
    rw [pow_succ']
    have g := Nat.mul_le_mul_right (t^n) (show 4 ≤ t by omega)
    have v := pow_pos tp n
    omega
  have u : 160*t^((Rotations.Interval.Pilot.splitAt e)+25) ≤ t^(((Rotations.Interval.Pilot.splitAt e)+25)+1) := by
    rw [pow_succ' t ((Rotations.Interval.Pilot.splitAt e)+25)]
    exact Nat.mul_le_mul_right _ (by omega)
  refine (Nat.add_le_add (Nat.mul_le_mul (h 50) (show 2 ≤ t^1 by simpa using (show 2 ≤ t by omega)))
    (Nat.mul_le_mul (h 40) (Nat.mul_le_mul u u))).trans ?_
  simp only [← pow_add]
  exact power_add (by omega) (by omega) (by omega)

theorem common_total (big : 6000001 ≤ t) (lo : t^e ≤ d) (room : (2*(Rotations.Interval.Pilot.splitAt e)+200) ≤ e+(j+4)) :
    2^(d*t^(j+4))*2^((t^50+3)*2+(t^40+3)*((160*t^((Rotations.Interval.Pilot.splitAt e)+25))*(160*t^((Rotations.Interval.Pilot.splitAt e)+25)))) ≤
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Charge the square of the chosen rank on a common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000
variable {t e d j i f : ℕ}

variable [Nontrivial E] [DecidableEq (Rot E)]

abbrev Common (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E)
    (S : Finset I) (R : I → Rot E) := CoreGuard D J (coreH t) (coreM t) S R

omit [Nontrivial E] [DecidableEq (Rot E)] in
theorem common_budget (big : 6000001 ≤ t) (g : ArcScale t e (finrank ℝ E)) :
    CoreBudget E (arcThreshold t e) (tower t 50)⁻¹ (tower t 40)⁻¹
      (coreH t) (coreM t) (t^((Rotations.Interval.Pilot.splitAt e)+25)) := by
  have v := pow_pos (by omega : 0 < t) ((Rotations.Interval.Pilot.splitAt e)+25)
  have x : 4 * t^((Rotations.Interval.Pilot.splitAt e)+25) < finrank ℝ E := by
    have l := g.lo
    exact (Nat.mul_lt_mul_of_pos_right (by omega : 4 < t) v).trans_le
      ((pow_succ' t ((Rotations.Interval.Pilot.splitAt e)+25)).symm.le.trans ((Nat.pow_le_pow_right (by omega)
        (show ((Rotations.Interval.Pilot.splitAt e)+25)+1 ≤ e by unfold Rotations.Interval.Pilot.splitAt; split <;> omega)).trans g.lower))
  exact ⟨pow_pos (by decide) _,pow_pos (by decide) _,(arcThreshold_pos big e).le,
    arcThreshold_small big g.lo,arcThreshold_few_at (by omega) big g.lo g.upto,
    inv_nonneg.mpr (tower_pos _ _).le,core_room big,x,
    (core_walk big g.max).trans (by exact_mod_cast v),inv_nonneg.mpr (tower_pos _ _).le,
    core_many big g.max⟩

theorem Common.thin [Finite I] (p : Common t D J S R) (big : 6000001 ≤ t)
    (g : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : Early D J (arcThreshold t e) θ) (le : (tower t 39)⁻¹ ≤ δ)
    (room : (2*(Rotations.Interval.Pilot.splitAt e)+200) ≤ e+(j+4))
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ 2^(finrank ℝ E*t^(j+4))) :
    price S R δ ≤ 2^(finrank ℝ E*t^(j+5)) :=
  (CoreGuard.cluster p s b (l := t^50) (q := t^40) (common_budget big g)
    ((core_limit big).trans le) cap).trans (common_total big g.lower room)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A large separated family yields a relative word with a nonnegligible trace and simultaneous cancellation for a whole initial interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 1500000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}
variable [Nontrivial E]

open TensorProduct BGT.Gap.Power.Rotations.Interval.Pilot.Sketch.Spectrum

def openingAngle (e : ℕ) := min 6314 ((e+30-287399)/2)

theorem opening_angle_bound (e : ℕ) :
    min (e+1) 300001 < 287381+(openingAngle e+openingAngle e) := by
  unfold openingAngle
  have u := Nat.min_le_right (e+1) 300001
  have l := Nat.min_le_left (e+1) 300001
  rcases le_total 6314 ((e+30-287399)/2) with h|h
  · rw [min_eq_left h]
    exact lt_of_le_of_lt u (by decide)
  · rw [min_eq_right h]
    exact lt_of_le_of_lt l (by omega)

theorem SafeFamily.opening [DecidableEq (Rot E)] (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (guard : Common t D J S R) (b : NoStart t e D J) (le : startRadius t ≤ δ)
    (high : 289378 ≤ e) (many : 2^(finrank ℝ E*t^287386) < price S R δ) :
    ∃ V ∈ relatives S R, invPower t (openingAngle e+2) ≤ |tau (op V)| ∧ RawOpening t J V := by
  by_contra! bad
  apply many.not_ge
  apply guard.thin (j := 287381) big scale s b le (by unfold Rotations.Interval.Pilot.splitAt; split <;> omega)
  intro T sub thin
  have size : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^(min (e+1) 300001) := by
    rw [finrank_tensorProduct]
    apply Nat.mul_le_mul_left
    rcases le_total (e+1) 300001 with h|h
    · rw [min_eq_left h]
      exact scale.upto
    · rw [min_eq_right h]
      exact scale.max
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (lt_of_lt_of_le
    (by decide : 0 < 2) (openingPowers_two big))
    (show openingPowers t ≤ t^13061 from Nat.pow_le_pow_right (by omega) (by decide))
    (by decide : 3 ≤ 270000) (by decide)
    (show 4 ≤ (e-((Rotations.Interval.Pilot.splitAt e)+10))/2 by have l := scale.lo; unfold Rotations.Interval.Pilot.splitAt; split <;> omega) (by decide : 3 < 20160)
    (by decide : 20160 < 20161)
  have safe : SafeFamily t D J T R := fun x hx y hy => p x (sub hx) y (sub hy)
  have deg := degree_price big (show openingPowers t ≤ t^12963 from le_rfl) (finrank ℝ E) 270000
  have decay : (tower t 20160)⁻¹^(finrank ℝ E*t^270000) ≤
      invPower t (openingAngle e+1)^(finrank ℝ E*t^287381) := by
    refine le_trans ?_ (resonance_decay_at (a := 270000) big (scale.large big) (by decide) (by unfold openingAngle; omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := openingAngle e) (j := 287381) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) T R safe thin (fun x => point (R x))
    (fun x _ => point_unit _) scale.max size
    (by decide : 2+(270000+12963+19) ≤ 287381) (by omega) (by omega)
    (opening_angle_bound e)
    deg decay ?_
  intro x hx y hy ne
  rw [point,point,frame_pair]
  by_cases low : |tau (op ((R x)⁻¹*R y))| ≤ invPower t (openingAngle e+2)
  · exact Or.inl low
  have present : (R x)⁻¹ * R y ∈ relatives S R :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨sub hx,sub hy⟩,rfl⟩
  have large : openingTrace t ≤ |tau (op ((R x)⁻¹*R y))| :=
    (invPower_mono big (by unfold openingAngle; omega : openingAngle e+2 ≤ 6316)).trans
      (not_le.mp low).le
  exact Or.inr ((SafePair.start_or_high (p x (sub hx) y (sub hy)) big b large).resolve_left
    (bad _ present (not_le.mp low).le))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! If no restart is available, the ambient block is already large. This improves the subsequent comparison of scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

theorem gap_initial_width (big : 6000001 ≤ t) : (tower t 4)⁻¹ ≤ (weak big).ρ 0 := by
  change (tower t 4)⁻¹ ≤ widthAt (t^300000) 3 0
  refine (inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big big _ (by decide))).trans ?_
  norm_num [widthAt]

variable [Nontrivial E] [Finite I]

theorem SafeFamily.gap_rank [DecidableEq (Rot E)] (p : SafeFamily t D J S R)
    (guard : Common t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (fit : i+2 ≤ 4490)
    (many : 2^(finrank ℝ E*t^287386) < price S R ((weak big).ρ 0)) :
    287379+(i+i) ≤ e+1 := by
  by_contra! h
  apply many.not_ge
  have lo := scale.lo
  refine Common.thin guard (j := 287381) big scale s b
    ((inv_anti₀ (tower_pos _ _) (tower_mono big (by decide : 4 ≤ 39))).trans
      (gap_initial_width big)) (by unfold Rotations.Interval.Pilot.splitAt; split <;> omega) ?_
  intro T sub thin
  have size : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^(min (e+1) 300001) := by
    rw [finrank_tensorProduct]
    apply Nat.mul_le_mul_left
    rcases min_choice (e+1) 300001 with h|h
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Approximate agreement of conjugates puts the image vectors in a small common range. A square test removes pairs with large real inner product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

theorem orbit_projected_rank (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E))
    (top : e < 300002) (fit : i+2 ≤ 4490) (rank : 287399+3*i ≤ max 290429 (e+900)) (h : SparseAd t e W H) :
    finrank ℝ H ≤ finrank ℝ E*t^(286699-i) := by
  have room := projected_level big top scale.lower fit rank
  refine h.2.1.trans ?_
  calc
    _ ≤ t*t^(2*e+2-(powerLength t (finrank ℝ E))) := Nat.mul_le_mul_right _ (by omega)
    _ = t^(2*e+2-(powerLength t (finrank ℝ E))+1) := (pow_succ' t _).symm
    _ ≤ t^(e+(286699-i)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ scale.lower

variable [Nontrivial E]

theorem SafeFamily.projected (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (thin : ThinFamily S R J)
    (fit : i+2 ≤ 4490) (lo : 270022 ≤ j) (hi : j ≤ 286799)
    (pos : 1 ≤ i) (angle : max j (286699-i) < j+(i-1+(i-1))) {Y : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)}
    (cut : ‖Y*Hᗮ.starProjection‖ ≤ 1/2) (rank : finrank ℝ H ≤ finrank ℝ E*t^(286699-i))
    (moved : ∀ x ∈ S, ‖Y (point (R x))-point (R x)‖ ≤ invPower t (i+2)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  obtain ⟨Q,r,v,unit,u⟩ := fixed_images (v := fun x => point (R x)) cut
    (fun _ _ => point_unit _) (gap_tiny big i) moved
  refine p.cheap_count big scale s b thin pos (by omega) (by omega) (by omega)
    (r.trans (rank.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < t) (le_max_right j (286699-i))))))
    (le_max_left j (286699-i)) (by omega)
    angle v unit ?_
  intro x hx y hy
  have a := u x hx y hy
  rw [point,point,frame_pair] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One enlarged ball suffices for all the original pairs, conjugating pairs and subsequent restart candidates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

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
    le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide : 12963 ≠ 0) _)
  have b := a.trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 2) (arcLength_pos t)))
  rw [show 12*orbitLength t q j = 2*orbitLength t q j*6 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q step)) b

theorem gap_base (big : 6000001 ≤ t) (q : ℕ) : q+1 ≤ gapSpan t q n := by
  have x : q+1 ≤ orbitLength t q 0 := by simpa using orbit_poly big q 0 0 (by decide)
  have r := gap_wide_twelve big q (Nat.zero_le n)
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Both the individual powers used in the minor and the products used in the common-subspace argument fit in the same ball. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000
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
  have v := core_lengths (a := openingPowers t-1) big (by decide : 62 ≤ 20161)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The excess block dimension finances the more accurate comparison of the two word balls. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

def gapCharge (i : ℕ) := 286899-(i+i+i)

theorem Ready.gap_rank (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 4490)
    (b : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J) :
    287379+(l+l) ≤ e+1 := by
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A common word ball for the original family and for the conjugators in every early fibre. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

def openingSpan (t q : ℕ) :=
  2 * orbitLength t q (t^14102) * (openingPowers t * (2*arcLength t))

theorem Ready.gap_initial (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) : 289378 ≤ e := by
  have := openIndex_range e
  have h := Ready.gap_rank (l := openIndex e) (n := t^14102) (q := q) scale p (by omega) none
  omega

theorem opening_wide (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ t^14102) :
    2*orbitLength t q j ≤ openingSpan t q := by
  refine (Nat.mul_le_mul_left 2 (length_mono t q step)).trans (Nat.le_mul_of_pos_right _ ?_)
  exact Nat.mul_pos (by unfold openingPowers; exact pow_pos (by omega) _)
    (Nat.mul_pos (by decide) (arcLength_pos t))

theorem Ready.opening_safe (p : Ready big i h s₀ R J K)
    (w : V ∈ (relatives s₀ R)^m) (le : m ≤ 2*orbitLength t q (t^14102)) :
    SafePair t ((relatives s₀ R)^openingSpan t q) J V := by
  refine ⟨word_central p.left w,?_⟩
  intro n high
  have x : V^n ∈ ((relatives s₀ R)^m)^n := pow_mem_pow w
  rw [← pow_mul] at x
  exact pow_subset_pow_right (Ready.has_one p) (Nat.mul_le_mul le high) x

theorem Ready.safe_relatives (p : Ready big i h s₀ R J K) (q : ℕ) :
    SafeFamily t ((relatives s₀ R)^openingSpan t q) J s₀ R := by
  intro X hx Y hy
  have a : (R X)⁻¹ * R Y ∈ (relatives s₀ R)^1 := by
    rw [pow_one]
    exact mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  exact Ready.opening_safe p a (by rw [Nat.one_le_iff_ne_zero]; unfold orbitLength; positivity)

theorem Ready.safe_orbit (p : Ready big i h s₀ R J K) (step : j ≤ t^14102)
    (u : U ∈ (relatives s₀ R)^orbitLength t q j)
    (v : V ∈ (relatives s₀ R)^orbitLength t q j) :
    SafePair t ((relatives s₀ R)^openingSpan t q) J (U⁻¹*V) := by
  have z := mul_mem_mul (word_inv (relatives_inv _ _) u) v
  rw [← pow_add] at z
  apply Ready.opening_safe p z
  rw [← two_mul]
  exact Nat.mul_le_mul_left _ (length_mono t q step)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! First-interval entropy plateau, before passing to later and finer resolutions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem opening_width (big : 6000001 ≤ t) : startRadius t ≤ (weak big).ρ 0 := by
  change (tower t 39)⁻¹ ≤ widthAt (t^300000) 3 0
  refine (inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big big _ (by decide))).trans ?_
  norm_num [widthAt]

theorem Ready.opening_word (p : Ready big i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ relatives s₀ R, invPower t (openingAngle e+2) ≤ |tau (op W)| ∧ RawOpening t J W := by
  let := Ready.nontrivial p
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  apply SafeFamily.opening (Ready.safe_relatives p q) big arc p.units
    (Ready.common_family p (L := 2*orbitLength t q (t^14102)) le_rfl
      (by unfold orbitLength; positivity)) none (opening_width big)
    (Ready.gap_initial scale p none)
  refine lt_of_lt_of_le ?_ p.bits
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by omega) (by decide)) finrank_pos)

theorem Ready.balanced_start (p : Ready big i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q 0, ∃ v, openIndex e+2 ≤ v ∧ 2*v+287399 ≤ e+34 ∧ OpeningWord t v J W := by
  let := Ready.nontrivial p
  have high := Ready.gap_initial scale p none
  obtain ⟨U,hu,sharp,u⟩ := Ready.opening_word p scale none
  have room := opening_wide big q (by omega : 0 ≤ t^14102)
  have mem (j : ℕ) (l : j ≤ testedLength t) : U^j ∈ (relatives s₀ R)^openingSpan t q := by
    have b := l.trans (tested_fit big q 0)
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (pow_mem_pow hu)
  have idx := openIndex_range e
  obtain ⟨k,km,v,cap,lo,g⟩ := weighted_word (by omega : 1002 ≤ openIndex e+2)
    big p.scale p.units none (arcThreshold_pos big e).le
    (arcThreshold_small big (le_trans (by decide) scale.lo)) mem
    (by unfold openingAngle openIndex openDim; omega : openIndex e+2 ≤ openingAngle e+2) (by unfold openingAngle; omega) sharp u.2
  exact ⟨U^k,pow_subset_pow_right (Ready.has_one p) (km.trans (tested_fit big q 0))
    (pow_mem_pow hu),v,lo,(by unfold openingAngle at cap; omega),g⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Squared normalized Hilbert–Schmidt norm of the mean of a finite family of orthogonal transformations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1200000

def rotMean (a : Finset (Rot E)) := (a.card : ℝ)⁻¹ • ∑ X ∈ a, op X

def meanScore (a : Finset (Rot E)) := ‖frame (rotMean a)‖^2

omit [FiniteDimensional ℝ E] in
theorem small_rotMean (h : a.Nonempty) : ‖rotMean a‖ ≤ 1 := by
  rw [rotMean,norm_smul,Real.norm_of_nonneg (by positivity)]
  have l := sum_le_sum (s := a) fun i _ => norm_op i
  rw [sum_const,nsmul_eq_mul,mul_one] at l
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans l) (by positivity)).trans_eq
    (inv_mul_cancel₀ (by exact_mod_cast h.card_pos.ne'))

theorem meanScore_nonneg (a : Finset (Rot E)) : 0 ≤ meanScore a := sq_nonneg _

theorem meanScore_le (h : a.Nonempty) : meanScore a ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((frame_small _).trans (small_rotMean h)) 2).trans_eq (one_pow _)

omit [FiniteDimensional ℝ E] in
theorem mean_trace (a : Finset (Rot E)) : (𝔼 X ∈ a, tau (op X)) = tau (rotMean a) := by
  rw [rotMean,map_smul,map_sum,smul_eq_mul,expect_eq_sum_div_card,div_eq_inv_mul]

omit [FiniteDimensional ℝ E] in
theorem mean_linear (a : Finset (Rot E)) (M T : E →L[ℝ] E) :
    (𝔼 X ∈ a, tau (M * op X * T)) = tau (M * rotMean a * T) := by
  rw [rotMean,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,map_smul,map_sum,
    smul_eq_mul,expect_eq_sum_div_card,div_eq_inv_mul]

theorem mean_adjoint (a : Finset (Rot E)) (M T : E →L[ℝ] E) :
    (𝔼 X ∈ a, tau (M * op X⁻¹ * T)) = tau (M * adjoint (rotMean a) * T) := by
  simp only [rotMean,map_smul,map_sum,adj_op_inv]
  rw [mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,map_smul,map_sum,
    smul_eq_mul,expect_eq_sum_div_card,div_eq_inv_mul]

theorem mean_dot (a : Finset (Rot E)) (M : E →L[ℝ] E) :
    (𝔼 X ∈ a, ⟪point X,frame M⟫) = ⟪frame (rotMean a),frame M⟫ := by
  simpa only [point,frame_inner,adj_op_inv,one_mul] using mean_adjoint a 1 M

theorem mean_id (a : Finset (Rot E)) :
    (𝔼 X ∈ a, ⟪point X,frame (rotMean a)⟫) = meanScore a := by
  rw [mean_dot,meanScore]
  exact real_inner_self_eq_norm_sq (frame (rotMean a))

theorem mean_initial [Nontrivial E] (h : a.Nonempty) (p : 0 ≤ ε)
    (s : ∀ X ∈ a, ε ≤ tau (op X)) : ε^2 ≤ meanScore a := by
  have q := le_expect h s
  rw [mean_trace] at q
  have j := inner_estimate (frame (rotMean a)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  exact pow_le_pow_left₀ p (q.trans ((le_abs_self _).trans j)) _

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
