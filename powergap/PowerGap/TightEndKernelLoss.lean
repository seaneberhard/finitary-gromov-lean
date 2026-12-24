/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndCircleDeficit
public import PowerGap.TightEndCountingBlock
public import PowerGap.TightEndFourthTrace
public import PowerGap.TightEndGapImages
public import PowerGap.TightEndJetRoom
public import PowerGap.TightEndJetSeparation
public import PowerGap.TightEndKernelFlip
public import PowerGap.TightEndNearScalar
public import PowerGap.TightEndPlaneCommon
public import PowerGap.TightEndScoreRoom
public import PowerGap.TightEndScreenRank
public import PowerGap.TightEndSparseProjection
public import PowerGap.TightEndSphericalCode
public import PowerGap.TightEndSquareCount

/-! Choose a power with an interval of small scalar traces and a stronger bound for the mean squared real trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical



open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V W : Rot E} {J K : E →L[ℝ] E} {t e v j n k m L : ℕ}
variable [Nontrivial E]

open BGT.Gap.Power.Rotations.TightEnd.Sketch.Spectrum
set_option exponentiation.threshold 25000000

def balancedLength (t v : ℕ) := t^(min (2*v) 489300)

theorem balancedLength_pos (big : 6000001 ≤ t) (v : ℕ) : 0 < balancedLength t v :=
  pow_pos (by omega) _

structure OpeningWord (t v : ℕ) (J : E →L[ℝ] E) (W : Rot E) : Prop where
  lo : 1002 ≤ v
  hi : v ≤ 452516
  trace : invPower t v ≤ |tau (op W)|
  powers : ∀ j, 0 < j → j ≤ balancedLength t v → bias J (W^j) ≤ invPower t 1002
  squares : ∑ j ∈ range (balancedLength t v), tau (op (W^(j+1)))^2 ≤ (t:ℝ)^315

def testedLength (t : ℕ) := (t^489362)^489362 * (t^489362*t^489362)

theorem tested_fit (big : 6000001 ≤ t) (q j : ℕ) :
    testedLength t ≤ orbitLength t q j := by
  rw [testedLength,← pow_mul,← pow_add,← pow_add]
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos q)).trans
    (orbit_poly big q j _ (by decide))

variable {D : Finset (Rot E)} {ε : ℝ}

theorem high_difference {idx : ℕ} (s : ScalarList J K) (a : Early D J ε (invPower t idx))
    (np : 0 ≤ ε) (tiny : ε ≤ 1/100) (ij : j < n)
    (m : W^n ∈ D) (v : W^j ∈ D)
    (x : 1/100 < bias J (W^n)) (y : 1/100 < bias J (W^j)) :
    1/100 < bias J (W^(n-j)) := by
  have w : 1-bias J ((W^j)⁻¹) ≤ ε^2 := by
    rw [bias_reverse s]
    exact a.upper _ v y
  have h := bias_step s np tiny (a.upper _ m x) w
  rwa [show W^n*(W^j)⁻¹ = W^(n-j) by
    rw [mul_inv_eq_iff_eq_mul,← pow_add,Nat.sub_add_cancel ij.le]] at h

theorem weighted_word {idx : ℕ} (ul : 1002 ≤ idx) (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (s : ScalarList J K)
    (a : Early D J ε (invPower t idx)) (np : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (mem : ∀ j ≤ testedLength t, W^j ∈ D)
    {B : ℕ} (blo : idx ≤ B) (bhi : B ≤ 452516)
    (trace : invPower t B ≤ |tau (op W)|)
    (clear : ∀ j, 0 < j → j ≤ t^489362 → bias J (W^j) ≤ invPower t 1002) :
    ∃ k ≤ testedLength t, ∃ v, v ≤ B ∧ idx ≤ v ∧ OpeningWord t v J (W^k) := by
  let M := t^489361
  let A := fun i : ℕ => 1/100 < bias J (W^i)
  let f := fun i : ℕ => |tau (op (W^i))|
  have mp : 0 < M := pow_pos (by omega) _
  have pos : 0 < M*M := Nat.mul_pos mp mp
  have bound : M ≤ t^489362 := Nat.pow_le_pow_right (by omega) (by decide)
  have size : M^489362*(M*M) ≤ testedLength t :=
    Nat.mul_le_mul (Nat.pow_le_pow_left bound _) (Nat.mul_le_mul bound bound)
  have word (k i : ℕ) (h : k ≤ M^489362) (u : i ≤ M*M) : W^(k*i) ∈ D :=
    mem _ ((Nat.mul_le_mul h u).trans size)
  have order (k : ℕ) (kp : 0 < k) (h : k ≤ M^489362) (i : ℕ) (u : i ≤ M*M)
      (j : ℕ) (l : j < i) (x : A (k*i)) (y : A (k*j)) : A (k*(i-j)) := by
    rw [Nat.mul_sub]
    exact high_difference s a np tiny (Nat.mul_lt_mul_of_pos_left l kp)
      (word k i h u) (word k j h (by omega)) x y
  have low (k : ℕ) (_ : 0 < k) (h : k ≤ M^489362*(M*M)) (x : ¬ A k) (y : ¬ A (k*2)) :
      f k ≤ ((t:ℝ)^idx)⁻¹ := by
    have b : bias J ((W^k)^2) ≤ 1/100 := by rw [← pow_mul]; exact le_of_not_gt y
    have g := a.low (mem k (h.trans size)) (le_of_not_gt x) b
    rw [← Nat.cast_pow]
    exact (Complex.abs_re_le_norm (ctau J (op (W^k)))).trans g
  have start : ((t:ℝ)^B)⁻¹ ≤ f 1 := by
    simp only [f,pow_one,← Nat.cast_pow]
    exact trace
  have first (j : ℕ) (jp : 0 < j) (le : j ≤ M) : ¬ A j :=
    not_lt_of_ge ((clear j jp (le.trans bound)).trans ((invPower_tiny big (by decide : 1 ≤ 1002)).trans
      (by norm_num)))
  obtain ⟨k,_,km,v,vl,vh,tr,r,c⟩ := clipped_trace (L:=489300) (A := A) (W := f)
    big scale (by omega : 0 < idx) blo
    ((Nat.mul_lt_mul_of_pos_right (by omega : 2 < t) (pow_pos (by omega) 489300)).trans_le
      ((pow_succ' t 489300).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))))
    (le_refl M) (fun _ => ⟨abs_nonneg _,(tau_bound _).trans (norm_op _)⟩)
    start first order (fun k kp km => low k kp (km.trans (Nat.le_mul_of_pos_right _ pos)))
  refine ⟨k,(km.trans (Nat.le_mul_of_pos_right _ pos)).trans size,v,vh,vl,ul.trans vl,vh.trans bhi,?_,?_,?_⟩
  · rwa [invPower,power,Nat.cast_pow]
  · intro j jp le
    change j ≤ t^(min (2*v) 489300) at le
    change 2*t^(min (2*v) 489300) < localOrder A M k at r
    have u := local_bound A M k
    have b := local_clear jp (by omega : j < localOrder A M k)
    have d := local_clear (by omega : 0 < j*2) (by omega : j*2 < localOrder A M k)
    rw [← pow_mul]
    refine le_trans ?_ (invPower_mono big ul)
    apply a.low (word k j km ((show j ≤ M by omega).trans (Nat.le_mul_of_pos_left _ mp))) (le_of_not_gt b)
    rw [← pow_mul,mul_assoc]
    exact le_of_not_gt d
  · simpa only [balancedLength,f,sq_abs,pow_mul] using c


end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A large separated family yields a relative word with a nonnegligible trace and simultaneous cancellation for a whole initial interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

set_option exponentiation.threshold 25000000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}
variable [Nontrivial E]

open TensorProduct BGT.Gap.Power.Rotations.TightEnd.Sketch.Spectrum

def openingAngle (e : ℕ) := min 452514 ((e+30-2094999)/2)

theorem screen_arithmetic_OpeningFamily {e : ℕ} (lo : 2094995 ≤ e) :
    4 ≤ (e - (Rotations.TightEnd.splitAt e + 10)) / 2 := by
  unfold Rotations.TightEnd.splitAt
  split <;> omega

theorem opening_angle_bound (e : ℕ) :
    min (e+1) 3000001 < 2094981+(openingAngle e+openingAngle e) := by
  unfold openingAngle
  have u := Nat.min_le_right (e+1) 3000001
  have l := Nat.min_le_left (e+1) 3000001
  rcases le_total 452514 ((e+30-2094999)/2) with h|h
  · rw [min_eq_left h]
    exact lt_of_le_of_lt u (by decide)
  · rw [min_eq_right h]
    exact lt_of_le_of_lt l (by omega)

theorem SafeFamily.opening [DecidableEq (Rot E)] (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (guard : Common t D J S R) (b : NoStart t e D J) (le : startRadius t ≤ δ)
    (high : 2096978 ≤ e) (many : 2^(finrank ℝ E*t^2094986) < price S R δ) :
    ∃ V ∈ relatives S R, invPower t (openingAngle e+2) ≤ |tau (op V)| ∧ RawOpening t J V := by
  by_contra! bad
  apply many.not_ge
  apply guard.thin (j := 2094981) big scale s b le (by unfold Rotations.TightEnd.splitAt; split <;> omega)
  intro T sub thin
  have size : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^(min (e+1) 3000001) := by
    rw [finrank_tensorProduct]
    apply Nat.mul_le_mul_left
    rcases le_total (e+1) 3000001 with h|h
    · rw [min_eq_left h]
      exact scale.upto
    · rw [min_eq_right h]
      exact scale.max
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (lt_of_lt_of_le
    (by decide : 0 < 2) (openingPowers_two big))
    (show openingPowers t ≤ t^489461 from Nat.pow_le_pow_right (by omega) (by decide))
    (by decide : 3 ≤ 1603200) (by decide)
    (screen_arithmetic_OpeningFamily scale.lo) (by decide : 3 < 493360)
    (by decide : 493360 < 493361)
  have safe : SafeFamily t D J T R := fun x hx y hy => p x (sub hx) y (sub hy)
  have deg := degree_price big (show openingPowers t ≤ t^489363 from le_rfl) (finrank ℝ E) 1603200
  have decay : (tower t 493360)⁻¹^(finrank ℝ E*t^1603200) ≤
      invPower t (openingAngle e+1)^(finrank ℝ E*t^2094981) := by
    refine le_trans ?_ (resonance_decay_at (a := 1603200) big (scale.large big) (by decide) (by unfold openingAngle; omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := openingAngle e) (j := 2094981) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) T R safe thin (fun x => point (R x))
    (fun x _ => point_unit _) scale.max size
    (by decide : 2+(1603200+489363+19) ≤ 2094981) (by omega) (by omega)
    (opening_angle_bound e)
    deg decay ?_
  intro x hx y hy ne
  rw [point,point,frame_pair]
  by_cases low : |tau (op ((R x)⁻¹*R y))| ≤ invPower t (openingAngle e+2)
  · exact Or.inl low
  have present : (R x)⁻¹ * R y ∈ relatives S R :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨sub hx,sub hy⟩,rfl⟩
  have large : openingTrace t ≤ |tau (op ((R x)⁻¹*R y))| :=
    (invPower_mono big (by unfold openingAngle; omega : openingAngle e+2 ≤ 452516)).trans
      (not_le.mp low).le
  exact Or.inr ((SafePair.start_or_high (p x (sub hx) y (sub hy)) big b large).resolve_left
    (bad _ present (not_le.mp low).le))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A common word ball for the original family and for the conjugators in every early fibre. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

def openingSpan (t q : ℕ) :=
  2 * orbitLength t q (t^490502) * (openingPowers t * (2*arcLength t))

theorem Ready.gap_initial (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) : 2096978 ≤ e := by
  have := openIndex_range e
  have h := Ready.gap_rank (l := openIndex e) (n := t^490502) (q := q) scale p (by omega) none
  omega

theorem opening_wide (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ t^490502) :
    2*orbitLength t q j ≤ openingSpan t q := by
  refine (Nat.mul_le_mul_left 2 (length_mono t q step)).trans (Nat.le_mul_of_pos_right _ ?_)
  exact Nat.mul_pos (by unfold openingPowers; exact pow_pos (by omega) _)
    (Nat.mul_pos (by decide) (arcLength_pos t))

theorem Ready.opening_safe (p : Ready big i h s₀ R J K)
    (w : V ∈ (relatives s₀ R)^m) (le : m ≤ 2*orbitLength t q (t^490502)) :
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

theorem Ready.safe_orbit (p : Ready big i h s₀ R J K) (step : j ≤ t^490502)
    (u : U ∈ (relatives s₀ R)^orbitLength t q j)
    (v : V ∈ (relatives s₀ R)^orbitLength t q j) :
    SafePair t ((relatives s₀ R)^openingSpan t q) J (U⁻¹*V) := by
  have z := mul_mem_mul (word_inv (relatives_inv _ _) u) v
  rw [← pow_add] at z
  apply Ready.opening_safe p z
  rw [← two_mul]
  exact Nat.mul_le_mul_left _ (length_mono t q step)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! First-interval entropy plateau, before passing to later and finer resolutions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
    (Ready.common_family p (L := 2*orbitLength t q (t^490502)) le_rfl
      (by unfold orbitLength; positivity)) none (opening_width big)
    (Ready.gap_initial scale p none)
  refine lt_of_lt_of_le ?_ p.bits
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by omega) (by decide)) finrank_pos)

theorem Ready.balanced_start (p : Ready big i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q 0, ∃ v, openIndex e+2 ≤ v ∧ 2*v+2094999 ≤ e+34 ∧ OpeningWord t v J W := by
  let := Ready.nontrivial p
  have high := Ready.gap_initial scale p none
  obtain ⟨U,hu,sharp,u⟩ := Ready.opening_word p scale none
  have room := opening_wide big q (by omega : 0 ≤ t^490502)
  have mem (j : ℕ) (l : j ≤ testedLength t) : U^j ∈ (relatives s₀ R)^openingSpan t q := by
    have b := l.trans (tested_fit big q 0)
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (pow_mem_pow hu)
  have idx := openIndex_range e
  obtain ⟨k,km,v,cap,lo,g⟩ := weighted_word (by omega : 1002 ≤ openIndex e+2)
    big p.scale p.units none (arcThreshold_pos big e).le
    (arcThreshold_small big (le_trans (by decide) scale.lo)) mem
    (by unfold openingAngle openIndex; omega : openIndex e+2 ≤ openingAngle e+2) (by unfold openingAngle; omega) sharp u.2
  exact ⟨U^k,pow_subset_pow_right (Ready.has_one p) (km.trans (tested_fit big q 0))
    (pow_mem_pow hu),v,lo,(by unfold openingAngle at cap; omega),g⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A large score against a fixed net supplies a new starting word. The diameter alternative is impossible because each short translate would have a distinct image in the net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem new_start {ℓ : ℕ} (fit : ℓ+8 < 311577) (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^2094809)
    (hi : invPower t (ℓ+3) ≤ meanScore a) :
    HigherStart t ℓ J ((relatives S R)^(6*orbitLength t q j)) := by
  let := Ready.nontrivial p
  by_contra bad
  have mem (U : Rot E) (u : U ∈ a) (V : Rot E) (v : V ∈ a) :
      U⁻¹*V ∈ (relatives S R)^(6*orbitLength t q j) := by
    rw [show 6*orbitLength t q j=3*orbitLength t q j+3*orbitLength t q j by omega,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) (o.words (sub u))) (o.words (sub v))
  obtain ⟨f,sf,fn,large,diam⟩ := concentrated_rows fit big p.rank p.units ne hi
    (one_mem_pow (Ready.has_one p)) mem (fun _ v => word_central p.left v) bad
  obtain ⟨s,ss,ap,more⟩ := Sampling.stair_letters p d j
  have gap : 4*fixedFine t ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 6000001).trans (power_big big 3000001 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big (t^32))).trans (invPower_mono big (by decide))
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count (A := id) ap (o.apart.restrict (sf.trans sub))
      diam (last_room big (t^32)) gap ?_
    intro y hy X hx
    apply o.net.covers
    refine pow_subset_pow_right (Ready.has_one p)
      (show orbitLength t q j+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add]
    exact mul_mem_mul (ss hy) (o.words (sub (sf hx)))
  have z := (cost.trans price).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_add] at z
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fn.card_pos).not_ge z

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The first ascent pays for the graph argument as well. The second ascent starts again from its own net, so the bit costs from the two runs do not multiply. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem charge_budget (big : 6000001 ≤ t) {d w i z u : ℕ} (dp : 0 < d)
    (large : 4 ≤ i) (slack : z+(i+1) < u)
    (small : n ≤ rounds t w) (fit : (w+42)*8000 ≤ z*7999) :
    charges t (2*(d*t^i)) n+20*d ≤ d*t^u := by
  have p : 0 < t := by omega
  have k : 2*(d*t^i)+t^4 ≤ d*t^(i+1) := by
    have y := (Nat.pow_le_pow_right p large).trans
      (Nat.le_mul_of_pos_left _ dp)
    rw [pow_succ' t i,mul_left_comm d t]
    exact le_trans (by omega : 2*(d*t^i)+t^4 ≤ 3*(d*t^i))
      (Nat.mul_le_mul_right _ (by omega))
  have m := (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans (rounds_length big fit)
  have c : charges t (2*(d*t^i)) n ≤ d*t^(z+(i+1)) := by
    refine (Nat.le_add_right _ (t^4)).trans ?_
    rw [charges_id]
    refine (Nat.mul_le_mul m k).trans ?_
    rw [mul_left_comm,← pow_add]
  have e : 20*d ≤ d*t^1 := by rw [pow_one,mul_comm 20]; exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.add_le_add c e).trans ((Nat.left_distrib d _ _).symm.le.trans
    (Nat.mul_le_mul_left _ (power_add (by omega) slack (by omega))))

theorem orbit_budget (big : 6000001 ≤ t) {d w : ℕ} (base : t^2094996 ≤ d)
    (small : n ≤ rounds t w) (fit : (w+42)*8000 ≤ 1200*7999) :
    charges t (2*(d*t^2092999)) n+20*d ≤ d*t^2094809 :=
  charge_budget big ((pow_pos (by omega : 0 < t) _).trans_le base) (by decide) (by decide) small fit

theorem restart_cost (big : 6000001 ≤ t) {d w : ℕ} (base : t^2094996 ≤ d)
    (small : n ≤ rounds t w) (fit : (w+42)*8000 ≤ 1200*7999) :
    charges t (2*(d*t^2092999)) n+1 ≤ d*t^2094809 := by
  have p : 0 < d := (pow_pos (by omega : 0 < t) _).trans_le base
  exact (Nat.add_le_add_left (by omega : 1 ≤ 20*d) _).trans (orbit_budget big base small fit)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A nonterminal ascent only has to reach the threshold for the next trace exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem odds_threshold (big : 6000001 ≤ t) {x : ℝ} {w ℓ s : ℕ}
    (fit : s ≤ w+(ℓ+2))
    (gain : ((15999/8000)^rounds t w*invPower t s)*(1-x) ≤ x) :
    invPower t (ℓ+3) ≤ x := by
  have r : invPower t (ℓ+2) ≤ (15999/8000)^rounds t w*invPower t s := by
    refine le_trans ?_ (mul_le_mul (rounds_growth t w).le (invPower_mono big fit)
      (invPower_pos big _).le (by positivity))
    rw [invPower,invPower,← power_mul t w (ℓ+2),mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]
  by_contra! z
  have k : x < 1/2 := z.trans_le ((invPower_tiny big (by omega)).trans (by norm_num))
  have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-x by linarith only [k])
    (invPower_pos big (ℓ+2)).le
  have b := (mul_le_mul_of_nonneg_right r (show 0 ≤ 1-x by linarith only [k])).trans gain
  linarith only [a,b,z,invPower_gain big (by omega : ℓ+2 < ℓ+3) (by norm_num : (2:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The first ascent uses the common signed trace of all conjugates and a smaller number of steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

theorem opening_fee {v : ℕ} (top : v ≤ 452516) (e : ℕ) (_sharp : 2*v+2094999 ≤ e+34) :
    (openGain e v+42)*8000 ≤ (openGain e v+191)*7999 := by unfold openGain openIndex; omega

theorem opening_budget (big : 6000001 ≤ t) {d v : ℕ} (base : t^2094996 ≤ d)
    (low : openIndex e+2 ≤ v) (top : v ≤ 452516) (sharp : 2*v+2094999 ≤ e+34) (small : n ≤ rounds t (openGain e v)) :
    charges t (2*(d*t^(openPrice e v))) n+20*d ≤ d*t^2094799 := by
  have dp := (pow_pos (by omega : 0 < t) _).trans_le base
  have := openIndex_range e
  exact charge_budget big dp (by unfold openPrice; omega)
    (by unfold openPrice openGain; omega) small (opening_fee top e sharp)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A common reserve for the conjugated powers and all the words used to round products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

def arcReach (t L : ℕ) := L*(t^3000006)

theorem arc_slack (big : 6000001 ≤ t) :
    t^3000006 * (coreM t * coreH t) ≤ arcLength t := by
  have v := polynomial_le_tower big (by decide : 3000006 ≤ 10000000) 4 (by decide)
  unfold tower at v
  have z : t^3000006 ≤ 2^(t^4) := by exact_mod_cast v
  refine (Nat.mul_le_mul_right _ z).trans ?_
  rw [coreM,coreH,arcLength,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := power_add (by omega : 2 ≤ t) (by decide : 45 < 61) (by decide : 60 < 61)
  exact (Nat.add_le_add_left h _).trans (power_add (by omega) (by decide) (by decide))

variable [Finite I] [DecidableEq (Rot E)]

theorem Ready.arc_access (p : Ready big i h S R J K) (q : ℕ) (step : j ≤ n) :
    CoreAccess ((relatives S R)^gapSpan t q n) J (coreH t) (coreM t)
      ((relatives S R)^arcReach t (orbitLength t q j)) := by
  intro k hk W w
  rw [← pow_mul] at w
  refine ⟨word_central p.left w,?_⟩
  intro u hu
  have f := pow_mem_pow (n := u) w
  rw [← pow_mul] at f
  refine pow_subset_pow_right (Ready.has_one p) ?_ f
  unfold arcReach gapSpan
  have f₁ : k*u ≤ coreM t*(2*coreH t) := Nat.mul_le_mul hk (by simpa using hu)
  have f₂ : t^3000006*(k*u) ≤ 2*arcLength t := by
    refine (Nat.mul_le_mul_left _ f₁).trans ?_
    rw [mul_left_comm (coreM t),mul_left_comm (t^3000006)]
    exact Nat.mul_le_mul_left _ (arc_slack big)
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul ((length_mono t q step).trans (Nat.le_mul_of_pos_left _ (by decide)))
    (f₂.trans (Nat.le_mul_of_pos_left _ (by have := openingPowers_two big;omega)))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A single short-word ball includes all the translated comparisons, also for powers of the orbit seed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] in
theorem arc_include (big : 6000001 ≤ t) (one : 1 ∈ D) (le : n ≤ L*t^3000004)
    (p : U ∈ D^n) : U ∈ D^arcReach t L :=
  pow_subset_pow_right one (le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by omega : 0 < t) (by decide : 3000004 ≤ 3000006)))) p

omit [FiniteDimensional ℝ E] in
theorem arc_diff (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D) (le : n ≤ 32*L)
    (p : U ∈ D^n) (v : V ∈ D^n) : U⁻¹*V ∈ D^arcReach t L := by
  have a := mul_mem_mul (word_inv sym p) v
  rw [← pow_add] at a
  have u : 64 ≤ t^3000004 := le_trans (by omega : 64 ≤ t) (Nat.le_self_pow (by decide) _)
  exact arc_include big one (le_trans (by omega : n+n ≤ 64*L)
    ((mul_comm _ _).le.trans (Nat.mul_le_mul_left _ u))) a

omit [FiniteDimensional ℝ E] in
theorem arc_twist (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (p : U ∈ D^n) (v : V ∈ D^n) (w : W ∈ D^m)
    (ln : n ≤ 32*L) (lm : m ≤ L*t^3000002) :
    W⁻¹*(U⁻¹*V)*W ∈ D^arcReach t L := by
  have a := mul_mem_mul (mul_mem_mul (word_inv sym w) (mul_mem_mul (word_inv sym p) v)) w
  rw [← pow_add,← pow_add,← pow_add] at a
  have h : 64 ≤ t^3000002 := le_trans (by omega : 64 ≤ t) (Nat.le_self_pow (by decide) _)
  have u := Nat.mul_le_mul_left L h
  have s := Nat.mul_le_mul_left L (power_add (by omega : 2 ≤ t)
    (by decide : 3000002 < 3000003) (by decide : 3000002 < 3000003))
  have r := Nat.mul_le_mul_left L (power_add (by omega : 2 ≤ t)
    (by decide : 3000002 < 3000004) (by decide : 3000003 < 3000004))
  rw [mul_add] at s r
  exact arc_include big one (by omega) a

omit [FiniteDimensional ℝ E] in
theorem arc_power_twist (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (p : U ∈ D^L) (v : V ∈ D^L) (w : W ∈ D^L) (lt : j < t^3000001) :
    ((turn W U)^j)⁻¹ * ((turn W U)⁻¹ * turn W V) * (turn W U)^j ∈ D^arcReach t L := by
  have r := turn_word sym w p
  have a := pow_mem_pow (n := j) r
  rw [← pow_mul] at a
  refine arc_twist big one sym r (turn_word sym w v) a (by omega) ?_
  rw [show (L+L+L)*j = L*(3*j) by ring,pow_succ' t 3000001]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) lt.le)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A near-identity contraction absorbs at most a fixed part of the mean square on the good subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

omit [FiniteDimensional ℝ E] in
theorem unit_half_change (f : ‖A‖ ≤ 1) : ‖(1/2:ℝ) • (1-A)‖ ≤ 1 := by
  have e : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun x => by simp)
  have h := (norm_sub_le (1 : E →L[ℝ] E) A).trans (add_le_add e f)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [h]

theorem frame_half_change (A : E →L[ℝ] E) :
    ‖frame ((1/2:ℝ) • (1-A))‖^2 = ‖frame (A-1)‖^2/4 := by
  rw [frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_of_nonneg (by norm_num),
    mul_pow,frame_sub,frame_sub,norm_sub_rev]
  ring

variable [Nontrivial E]
theorem kernel_loss (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 493810)⁻¹ ≤ 1/32) (hx : x ∈ (forbidden J K Q)ᗮ) :
    ‖x‖^2 ≤ 4 * law.mean (fun U => ‖A (U⁻¹ x)‖^2) := by
  let B := (1/2:ℝ) • (1-A)
  have b : 2*‖frame B‖^2 + dR E*(tower t 493810)⁻¹ ≤ 1/16 := by
    unfold B
    rw [frame_half_change]
    linarith only [cost,fee]
  have q := (ray_input big h s dim (unit_half_change f) hx).trans
    (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  have u (U : Rot E) : ‖x‖^2 ≤ 2*‖A (U⁻¹ x)‖^2 + 8*‖B (U⁻¹ x)‖^2 := by
    let z := U⁻¹ x
    have v : A z + (2:ℝ) • B z = z := by
      simp only [B,smul_apply,sub_apply,smul_smul]
      norm_num
    have k := norm_add_le (A z) ((2:ℝ) • B z)
    rw [v,norm_smul,Real.norm_of_nonneg (by norm_num),show ‖z‖ = ‖x‖ from U⁻¹.norm_map _] at k
    change _ ≤ 2*‖A z‖^2 + 8*‖B z‖^2
    linarith only [pow_le_pow_left₀ (norm_nonneg _) k 2,sq_nonneg (‖A z‖-2*‖B z‖)]
  have v : law.mean (fun _ => ‖x‖^2) ≤
      law.mean (fun U => 2*‖A (U⁻¹ x)‖^2 + 8*‖B (U⁻¹ x)‖^2) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (u _) (law.pos _ hi)
  rw [Law.mean_const,Law.mean_add,expect_scale,expect_scale] at v
  unfold B at v
  linarith only [q,v]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
