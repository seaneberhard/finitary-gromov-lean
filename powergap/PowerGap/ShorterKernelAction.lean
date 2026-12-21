/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Labels
public import PowerGap.PilotPrelude
public import PowerGap.ShorterArcLabels
public import PowerGap.ShorterBalancedTrace
public import PowerGap.ShorterGapSpan
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterKernelFlip
public import PowerGap.ShorterRealPhase
public import PowerGap.ShorterSquareCount
public import PowerGap.ShorterSummandBudget
public import PowerGap.ShorterThinImages

/-! A large separated family yields a relative word with a nonnegligible trace and simultaneous cancellation for a whole initial interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

open TensorProduct BGT.Gap.Power.Rotations.Shorter.Sketch.Spectrum

def openingAngle (e : ℕ) := min 345014 ((e+30-2309999)/2)

theorem screen_arithmetic_OpeningFamily {e : ℕ} (lo : 2309995 ≤ e) :
    4 ≤ (e - (Rotations.Shorter.splitAt e + 10)) / 2 := by
  unfold Rotations.Shorter.splitAt
  split <;> omega

theorem opening_angle_bound (e : ℕ) :
    min (e+1) 3000001 < 2309981+(openingAngle e+openingAngle e) := by
  unfold openingAngle
  have u := Nat.min_le_right (e+1) 3000001
  have l := Nat.min_le_left (e+1) 3000001
  rcases le_total 345014 ((e+30-2309999)/2) with h|h
  · rw [min_eq_left h]
    exact lt_of_le_of_lt u (by decide)
  · rw [min_eq_right h]
    exact lt_of_le_of_lt l (by omega)

theorem SafeFamily.opening [DecidableEq (Rot E)] (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (guard : Common t D J S R) (b : NoStart t e D J) (le : startRadius t ≤ δ)
    (high : 2311978 ≤ e) (many : 2^(finrank ℝ E*t^2309986) < price S R δ) :
    ∃ V ∈ relatives S R, invPower t (openingAngle e+2) ≤ |tau (op V)| ∧ RawOpening t J V := by
  by_contra! bad
  apply many.not_ge
  apply guard.thin (j := 2309981) big scale s b le (by unfold Rotations.Shorter.splitAt; split <;> omega)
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
    (show openingPowers t ≤ t^691461 from Nat.pow_le_pow_right (by omega) (by decide))
    (by decide : 3 ≤ 1617200) (by decide)
    (screen_arithmetic_OpeningFamily scale.lo) (by decide : 3 < 695360)
    (by decide : 695360 < 695361)
  have safe : SafeFamily t D J T R := fun x hx y hy => p x (sub hx) y (sub hy)
  have deg := degree_price big (show openingPowers t ≤ t^691363 from le_rfl) (finrank ℝ E) 1617200
  have decay : (tower t 695360)⁻¹^(finrank ℝ E*t^1617200) ≤
      invPower t (openingAngle e+1)^(finrank ℝ E*t^2309981) := by
    refine le_trans ?_ (resonance_decay_at (a := 1617200) big (scale.large big) (by decide) (by unfold openingAngle; omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := openingAngle e) (j := 2309981) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) T R safe thin (fun x => point (R x))
    (fun x _ => point_unit _) scale.max size
    (by decide : 2+(1617200+691363+19) ≤ 2309981) (by omega) (by omega)
    (opening_angle_bound e)
    deg decay ?_
  intro x hx y hy ne
  rw [point,point,frame_pair]
  by_cases low : |tau (op ((R x)⁻¹*R y))| ≤ invPower t (openingAngle e+2)
  · exact Or.inl low
  have present : (R x)⁻¹ * R y ∈ relatives S R :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨sub hx,sub hy⟩,rfl⟩
  have large : openingTrace t ≤ |tau (op ((R x)⁻¹*R y))| :=
    (invPower_mono big (by unfold openingAngle; omega : openingAngle e+2 ≤ 345016)).trans
      (not_le.mp low).le
  exact Or.inr ((SafePair.start_or_high (p x (sub hx) y (sub hy)) big b large).resolve_left
    (bad _ present (not_le.mp low).le))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A common word ball for the original family and for the conjugators in every early fibre. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
  2 * orbitLength t q (t^692502) * (openingPowers t * (2*arcLength t))

theorem Ready.gap_initial (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) : 2311978 ≤ e := by
  have := openIndex_range e
  have h := Ready.gap_rank (l := openIndex e) (n := t^692502) (q := q) scale p (by omega) none
  omega

theorem opening_wide (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ t^692502) :
    2*orbitLength t q j ≤ openingSpan t q := by
  refine (Nat.mul_le_mul_left 2 (length_mono t q step)).trans (Nat.le_mul_of_pos_right _ ?_)
  exact Nat.mul_pos (by unfold openingPowers; exact pow_pos (by omega) _)
    (Nat.mul_pos (by decide) (arcLength_pos t))

theorem Ready.opening_safe (p : Ready big i h s₀ R J K)
    (w : V ∈ (relatives s₀ R)^m) (le : m ≤ 2*orbitLength t q (t^692502)) :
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

theorem Ready.safe_orbit (p : Ready big i h s₀ R J K) (step : j ≤ t^692502)
    (u : U ∈ (relatives s₀ R)^orbitLength t q j)
    (v : V ∈ (relatives s₀ R)^orbitLength t q j) :
    SafePair t ((relatives s₀ R)^openingSpan t q) J (U⁻¹*V) := by
  have z := mul_mem_mul (word_inv (relatives_inv _ _) u) v
  rw [← pow_add] at z
  apply Ready.opening_safe p z
  rw [← two_mul]
  exact Nat.mul_le_mul_left _ (length_mono t q step)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! First-interval entropy plateau, before passing to later and finer resolutions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    (Ready.common_family p (L := 2*orbitLength t q (t^692502)) le_rfl
      (by unfold orbitLength; positivity)) none (opening_width big)
    (Ready.gap_initial scale p none)
  refine lt_of_lt_of_le ?_ p.bits
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by omega) (by decide)) finrank_pos)

theorem Ready.balanced_start (p : Ready big i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q 0, ∃ v, openIndex e+2 ≤ v ∧ 2*v+2309999 ≤ e+34 ∧ OpeningWord t v J W := by
  let := Ready.nontrivial p
  have high := Ready.gap_initial scale p none
  obtain ⟨U,hu,sharp,u⟩ := Ready.opening_word p scale none
  have room := opening_wide big q (by omega : 0 ≤ t^692502)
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A large score against a fixed net supplies a new starting word. The diameter alternative is impossible because each short translate would have a distinct image in the net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^2309809)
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! The first ascent pays for the graph argument as well. The second ascent starts again from its own net, so the bit costs from the two runs do not multiply. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

theorem orbit_budget (big : 6000001 ≤ t) {d w : ℕ} (base : t^2309996 ≤ d)
    (small : n ≤ rounds t w) (fit : (w+42)*8000 ≤ 1200*7999) :
    charges t (2*(d*t^2307999)) n+20*d ≤ d*t^2309809 :=
  charge_budget big ((pow_pos (by omega : 0 < t) _).trans_le base) (by decide) (by decide) small fit

theorem restart_cost (big : 6000001 ≤ t) {d w : ℕ} (base : t^2309996 ≤ d)
    (small : n ≤ rounds t w) (fit : (w+42)*8000 ≤ 1200*7999) :
    charges t (2*(d*t^2307999)) n+1 ≤ d*t^2309809 := by
  have p : 0 < d := (pow_pos (by omega : 0 < t) _).trans_le base
  exact (Nat.add_le_add_left (by omega : 1 ≤ 20*d) _).trans (orbit_budget big base small fit)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A nonterminal ascent only has to reach the threshold for the next trace exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! The first ascent uses the common signed trace of all conjugates and a smaller number of steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

theorem opening_fee {v : ℕ} (top : v ≤ 345016) (e : ℕ) (_sharp : 2*v+2309999 ≤ e+34) :
    (openGain e v+42)*8000 ≤ (openGain e v+191)*7999 := by unfold openGain openIndex; omega

theorem opening_budget (big : 6000001 ≤ t) {d v : ℕ} (base : t^2309996 ≤ d)
    (low : openIndex e+2 ≤ v) (top : v ≤ 345016) (sharp : 2*v+2309999 ≤ e+34) (small : n ≤ rounds t (openGain e v)) :
    charges t (2*(d*t^(openPrice e v))) n+20*d ≤ d*t^2309799 := by
  have dp := (pow_pos (by omega : 0 < t) _).trans_le base
  have := openIndex_range e
  exact charge_budget big dp (by unfold openPrice; omega)
    (by unfold openPrice openGain; omega) small (opening_fee top e sharp)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Use the smaller of the ambient volume estimate and the word count for a window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} 
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

omit [DecidableEq (Rot E)] in
theorem window_volume (big : 6000001 ≤ t) {k m : ℕ}
    (size : finrank ℝ E ≤ t^(e+1)) (charge : e+55 ≤ k+m)
    (h : Apart b (fixedR t)) : b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  classical
  have w := unit_family_cost (univ : Finset b) (fun Y => op Y.val)
    (fun _ _ => norm_op _) (t^39)
  rw [BGT.Walks.end_dim] at w
  have a : (univ : Finset b).card ≤ 2^((t^39+3)*(finrank ℝ E)^2) := by
    refine le_trans (card_le_cost ?_) w
    intro X _ Y _ ne
    exact (fixed_floor big (t^32) (by omega)).trans_lt
      ((h _ X.property _ Y.property (fun z => ne (Subtype.ext z))).trans_le
        (separation_le _ _))
  rw [card_univ,Fintype.card_coe] at a
  refine a.trans (Nat.pow_le_pow_right (by decide) ?_)
  have tp : 0 < t := by omega
  have p : t^39+3 ≤ t^40 := by
    have g := Nat.le_self_pow (by decide : (39:ℕ) ≠ 0) t
    have j := Nat.mul_le_mul_right (t^39) (show 2 ≤ t by omega)
    rw [pow_succ' t 39]
    omega
  rw [sq,Nat.mul_left_comm, Nat.mul_assoc (finrank ℝ E),← pow_add]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul p size).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by omega)

omit [DecidableEq (Rot E)] in
theorem local_window_cap (big : 6000001 ≤ t) {k m v : ℕ}
    (size : finrank ℝ E ≤ t^(e+1)) (low : t^e ≤ finrank ℝ E)
    (charge : min (2*e+55) (v+1) ≤ e+k+m)
    (h : Apart b (fixedR t)) (cap : b.card ≤ 2^(t^v)) :
    b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  rw [min_le_iff] at charge
  rcases charge with a|a
  · exact window_volume big size (by omega) h
  refine cap.trans (Nat.pow_le_pow_right (by decide) ?_)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ low))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A common reserve for the conjugated powers and all the words used to round products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A single short-word ball includes all the translated comparisons, also for powers of the orbit seed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A near-identity contraction absorbs at most a fixed part of the mean square on the good subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    (fee : dR E*(tower t 695810)⁻¹ ≤ 1/32) (hx : x ∈ (forbidden J K Q)ᗮ) :
    ‖x‖^2 ≤ 4 * law.mean (fun U => ‖A (U⁻¹ x)‖^2) := by
  let B := (1/2:ℝ) • (1-A)
  have b : 2*‖frame B‖^2 + dR E*(tower t 695810)⁻¹ ≤ 1/16 := by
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A map small on the translated range of a common contraction is small on every good direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

variable [Nontrivial E]

theorem kernel_action (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (p : P = forbidden J K Q)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 695810)⁻¹ ≤ 1/32)
    (unit : ‖x‖ ≤ 1) (hit : ∀ i ∈ law.atoms, ‖adjoint A (i.2⁻¹ x)‖ ≤ δ) :
    ‖Pᗮ.starProjection x‖^2 ≤ 4*(δ^2 + dR E*(tower t 695810)⁻¹) := by
  have g : ‖adjoint A‖ ≤ 1 := (adjoint.norm_map _).le.trans f
  have a : ‖frame (adjoint A-1)‖^2 ≤ 1/32 := by
    rw [← adjoint_one (𝕜 := ℝ) (E := E),← map_sub,ray_frame_adjoint]
    exact cost
  obtain ⟨V,v,q⟩ := kernel_flip s p x
  have d := kernel_loss big h s dim g a fee
    (show Pᗮ.starProjection x ∈ (forbidden J K Q)ᗮ by rw [← p];exact Pᗮ.starProjection_apply_mem _)
  have u : law.mean (fun U => ‖adjoint A (U⁻¹ x)‖^2) ≤ δ^2 := by
    refine le_trans ?_ (law.mean_const _).le
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hit i hi) 2) (law.pos _ hi)
  have w := shift_kernel big h unit g v
  have z := kernel_diff law (adjoint A) q
  linarith only [d,u,w,z,mul_nonneg (dR_nonneg E) (inv_nonneg.mpr (tower_pos t 695810).le)]

theorem kernel_restrict (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (p : P = forbidden J K Q)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 695810)⁻¹ ≤ 1/32)
    (u : ‖M‖ ≤ 2) (hit : ∀ i ∈ law.atoms, ‖M*op i.2*A‖ ≤ δ)
    (c : 0 ≤ ε) (r : 16*(δ^2 + dR E*(tower t 695810)⁻¹) ≤ ε^2) :
    ‖M*Pᗮ.starProjection‖ ≤ ε := by
  rw [← adjoint.norm_map (M*Pᗮ.starProjection),transpose_mul,proj_adj]
  refine opNorm_le_of_unit_norm c (fun x nx => ?_)
  let y := (1/2:ℝ) • x
  have ny : ‖y‖ = 1/2 := by rw [show y=(1/2:ℝ) • x from rfl,norm_smul,nx,mul_one,
    Real.norm_of_nonneg (by norm_num)]
  have a : ‖adjoint M y‖ ≤ 1 := by
    refine ((adjoint M).le_opNorm _).trans ?_
    rw [adjoint.norm_map,ny]
    linarith only [u]
  have v (i) (hi : i ∈ law.atoms) : ‖adjoint A (i.2⁻¹ (adjoint M y))‖ ≤ δ := by
    have d := (adjoint (M*op i.2*A)).le_opNorm y
    rw [adjoint.norm_map,transpose_mul,transpose_mul,adj_op_inv] at d
    exact d.trans ((mul_le_of_le_one_right (norm_nonneg _) (by rw [ny];norm_num)).trans (hit i hi))
  have w := kernel_action big h s p dim f cost fee a v
  unfold y at w
  rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by norm_num),mul_pow] at w
  apply le_of_sq_le_sq _ c
  change ‖Pᗮ.starProjection (adjoint M x)‖^2 ≤ _
  linarith only [w,r]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
