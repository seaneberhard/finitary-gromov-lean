/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotAdaptiveWord
public import PowerGap.IntervalPilotArcStep
public import PowerGap.IntervalPilotKernelBase
public import PowerGap.PilotPrelude

/-! The filtered charge covers all doublings on the coarse mesh. -/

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

theorem Design.arc_gap_ascent (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (o : ArcOrbit (relatives s₀ R) t q j (forbidden J K Q) b c) (step : j ≤ n)
    (lo : 400 < b₀) (top : b₀ ≤ 8982)
    (sharp : 287399+3*gapIndex b₀ ≤ max 290429 (e+900))
    (fit : (gapIndex b₀-3)+8 < 4510)
    (none : GapAt t e (gapIndex b₀) ((relatives s₀ R)^gapSpan t q n) J)
    (price : c.card ≤ 2^(2*(finrank ℝ E*t^(gapCharge (gapIndex b₀))))*b.card)
    (hi : ∀ V ∈ b, invPower t b₀ ≤ tau (op V)) : False := by
  let := Ready.nontrivial p
  let P := forbidden J K Q
  have fit' := gap_index_fits lo top
  have rank := Ready.gap_rank scale p fit'.2.1 none
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t (Rotations.Interval.Pilot.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  have q : (Rotations.Interval.Pilot.splitAt e)+(b₀+4) < e := by unfold gapIndex at rank sharp; unfold Rotations.Interval.Pilot.splitAt; split <;> omega
  have rP : dR P ≤ 4*dR Q := by unfold dR; exact_mod_cast forbidden_rank J K Q
  have pp : exceptionalRatio P ≤ invPower t (b₀+4) := by
    refine le_trans ?_ (score_precision_at q big hv sz)
    exact mul_le_mul_of_nonneg_right (by linarith only [rP,dR_nonneg Q]) (inv_nonneg.mpr (dR_nonneg E))
  have avg : invPower t b₀ ≤ |tau (rotMean b)| := by
    rw [← mean_trace]
    exact (le_expect (o.nonempty (Ready.has_one p)) hi).trans (le_abs_self _)
  obtain ⟨f,r,v,cost,z⟩ := arc_finish (r := gapGain b₀) (ℓ := gapIndex b₀) p d
    (P := P) rfl o price (by omega) pp (by omega) avg (by unfold gapGain; omega)
  have dp : 0 < finrank ℝ E := finrank_pos
  have h := arc_restart fit p d o r v cost (gap_cost big dp lo top le_rfl)
    (by rwa [Nat.sub_add_cancel (by omega : 3 ≤ gapIndex b₀)])
  exact gap_conflict big rank sharp (Ready.has_one p) step fit'.1 none h

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The unused interval absorbs the powering test as well as the subsequent polynomially many letters. -/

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

set_option exponentiation.threshold 45100000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem gap_poly (big : 6000001 ≤ t) {k : ℕ} (h : k ≤ 6000001^2) :
    t^k ≤ (2:ℕ)^(t^20000) := by
  simpa only [orbitLength,mul_zero,zero_add,mul_one] using orbit_poly big 0 0 k h

theorem gap_length (big : 6000001 ≤ t) (q z : ℕ) (long : 20162 ≤ w) :
    t^45000001*gapSpan t q (z+t^w) ≤ orbitLength t q (z+2*t^w) := by
  have p : 0 < t := by omega
  have poly := gap_poly big (by decide : 45012964 ≤ (6000001:ℕ)^2)
  have room : t^20000+1+(5*(z+t^w)+t^20000)+(1+t^20161) ≤
      5*(z+2*t^w)+t^20000 := by
    have a := Nat.pow_le_pow_right p (by decide : 20000 ≤ 20161)
    have b := Nat.pow_le_pow_right p (show 20161 ≤ w by omega)
    have r : 1 ≤ t^20161 := Nat.one_le_pow _ _ p
    omega
  rw [gapSpan,orbitLength,orbitLength,openingPowers,arcLength]
  calc
    _ = ((t^45012964*2)*2^(5*(z+t^w)+t^20000)*(2*2^(t^20161)))*(q+1) := by
        rw [show 45012964 = 45000001+12963 by decide,pow_add t]
        ac_rfl
    _ ≤ ((2^(t^20000)*2)*2^(5*(z+t^w)+t^20000)*(2*2^(t^20161)))*(q+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ poly)))
    _ ≤ _ := by
        rw [← pow_succ,← pow_add,← pow_succ',← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A regular pair or an appreciable deficit gives a positive trace at the next level, with a fresh long moment bound. -/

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

set_option exponentiation.threshold 45100000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem Design.gap_word (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (lo : 400 < b₀) (hi : b₀ ≤ 8982) (band : ((Rotations.Interval.Pilot.splitAt e)+10)+b₀ ≤ e)
    (long : 20162 ≤ w) (start : ¬GapAt t e (gapIndex b₀) ((relatives s₀ R)^gapSpan t q (z+t^w)) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q (z+2*t^w),
      invPower t (b₀-1) ≤ tau (op W) ∧ Disc.Light (t^(powerLength t (finrank ℝ E))) W := by
  have el := scale.lo
  have cut : b₀-1 ≤ 13200 := by omega
  have ok : t^(((splitSize t (finrank ℝ E))+10)+(b₀-1)) ≤ finrank ℝ E :=
    (Nat.pow_le_pow_right (by omega : 0 < t) (by rw [scale.split_eq]; omega)).trans scale.lower
  have sqr := d.can_square p cut ok
  have one := Ready.has_one p
  have le := gap_base (n := z+t^w) big q
  have cost := gap_length big q z long
  have gain := (gap_index_fits lo hi).2.2.1
  by_cases hi : ∀ V ∈ (relatives s₀ R)^gapSpan t q (z+t^w), 1/100 < bias J V →
      1-bias J V ≤ arcThreshold t e ^ 2
  · have bad : ¬∀ V ∈ (relatives s₀ R)^gapSpan t q (z+t^w),
        TwoTraces J V → bias J V ≤ invPower t (gapIndex b₀+2) := fun z => start ⟨hi,z⟩
    push Not at bad
    obtain ⟨V,v,u,hv⟩ := bad
    obtain ⟨W,w',con⟩ := sqr _ v
    have l : 2*gapSpan t q (z+t^w)+4*q ≤ t^45000001*gapSpan t q (z+t^w) :=
      le_trans (by omega : 2*gapSpan t q (z+t^w)+4*q ≤ 6*gapSpan t q (z+t^w))
        (Nat.mul_le_mul_right _ (le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide) _)))
    exact ⟨W,pow_subset_pow_right one (l.trans cost) w',
      (keep_bias big (show invPower t (gapIndex b₀+2) ≤ bias J V from hv.le)
        gain le_rfl).trans con.real,con.tail u⟩
  push Not at hi
  obtain ⟨V,v,b,g⟩ := hi
  obtain ⟨m,c,T,u,trace,small⟩ := d.adaptive_stop scale p v b g.le
  obtain ⟨U,w',r⟩ := sqr _ u
  obtain ⟨W,a,f,tail⟩ := d.can_mix p cut ok _ _ u w' small (r.second small)
  have l := length_twice (length_twice c)
  have lim : 2^(arcSteps t+2)*(2*gapSpan t q (z+t^w)+4*q+4*q) ≤
      t^45000001*gapSpan t q (z+t^w) := by
    rw [pow_add,mul_assoc,show 45000001=45000000+1 by decide,pow_succ t 45000000,
      mul_assoc (t^45000000)]
    apply Nat.mul_le_mul (arc_steps_length big)
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show 128 ≤ t by omega))
    omega
  have k := (l.trans lim).trans cost
  exact ⟨W,pow_subset_pow_right one (by omega) a,
    real_third big trace small r f (by omega) le_rfl,tail⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Start from the dimension obstruction alone, then carry only a word from one interval to the next. -/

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

theorem Design.gap_step (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (lo : 400 < b₀) (hi : b₀ ≤ 8982) (band : ((Rotations.Interval.Pilot.splitAt e)+10)+b₀ ≤ e) (high : b₀ ≤ openStart e)
    (fit : (gapIndex b₀-3)+8 < 4510) (long : 20162 ≤ w)
    (fee : 587405 ≤ 284300+286899+w) (room : z+t^w ≤ t^20450)
    (m : W ∈ (relatives s₀ R)^orbitLength t q z)
    (seed : BiasedWord t (t^(powerLength t (finrank ℝ E))) J W) (pos : invPower t b₀ ≤ tau (op W)) :
    ∃ V ∈ (relatives s₀ R)^orbitLength t q (z+2*t^w),
      invPower t (b₀-1) ≤ tau (op V) ∧ Disc.Light (t^(powerLength t (finrank ℝ E))) V := by
  apply d.gap_word scale p lo hi band long
  intro gap
  have a := gap_index_fits lo hi
  have sharp : 287399+3*gapIndex b₀ ≤ max 290429 (e+900) := by
    have := scale.lo
    unfold openStart openIndex openDim at high
    unfold gapIndex
    omega
  obtain ⟨j,_,step,f,c,o,price,tr⟩ := d.arc_gap_window scale p fee a.2.1 a.1 sharp gap room m seed
  exact d.arc_gap_ascent scale p o step.le lo hi sharp fit gap price (fun V v => pos.trans (tr V v))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Amplify either sign of the initial trace on a common coarse mesh. -/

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

theorem Design.arc_not_early (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K) :
    ¬ NoStart t e ((relatives s₀ R)^openingSpan t q) J := by
  intro none
  let := Ready.nontrivial p
  obtain ⟨v,low,top,tight,j,step,b,c,o,card,y⟩ := d.arc_opening scale p none
  have room : finrank ℝ E*t^287199 ≤ finrank ℝ E*t^287209 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t (Rotations.Interval.Pilot.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  let P := forbidden J K Q
  have g : (Rotations.Interval.Pilot.splitAt e)+(v+4) < e := by unfold Rotations.Interval.Pilot.splitAt; split <;> omega
  have rP : dR P ≤ 4*dR Q := by unfold dR; exact_mod_cast forbidden_rank J K Q
  have pp : exceptionalRatio P ≤ invPower t (v+4) := by
    refine le_trans ?_ (score_precision_at g big hv sz)
    exact mul_le_mul_of_nonneg_right (by linarith only [rP,dR_nonneg Q]) (inv_nonneg.mpr (dR_nonneg E))
  have idx := openIndex_range e
  obtain ⟨f,r,n,cost,z⟩ := arc_finish (r := openGain e v) (ℓ := openIndex e) p d
    (P := P) rfl o card (by omega) pp (by omega) y (by unfold openGain; omega)
  have h := arc_restart (ℓ := openIndex e-3) (by omega) p d o r n cost
    ((opening_budget big p.rank low top le_rfl).trans room)
    (by rwa [Nat.sub_add_cancel (by omega : 3 ≤ openIndex e)])
  exact opening_conflict big (Ready.gap_rank (l := openIndex e) (n := t^14102) (q := q) scale p (by omega) none) (Ready.has_one p) step.le none h

theorem Design.after_opening (scale : BlockScale t (finrank ℝ E) e) (p : Ready big i h s₀ R J K)
    (d : Design law Q q t i h s₀ R J K) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q (t^20210),
      invPower t (openStart e) ≤ tau (op W) ∧ Disc.Light (t^(powerLength t (finrank ℝ E))) W := by
  exact d.adaptive_word scale p (d.arc_not_early scale p)

theorem opening_windows_fit (big : 6000001 ≤ t) {w : ℕ} (lo : 20210 ≤ w) (hi : w < 20450) :
    t^20210+(2*8982+1)*t^w ≤ t^20450 := by
  have a := Nat.pow_le_pow_right (by omega : 0 < t) lo
  have k := Nat.pow_le_pow_right (by omega : 0 < t) (show w+1 ≤ 20450 from hi)
  rw [pow_succ'] at k
  refine le_trans ?_ ((Nat.mul_le_mul_right _ (by omega : 150000 ≤ t)).trans k)
  omega


end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The terminal ascent forces a contradiction with the variance estimate. -/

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

set_option exponentiation.threshold 1500000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem exclude_orbit (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c)
    (price : c.card ≤ 2^(2*(finrank ℝ E*t^285399))*b.card) {e : ℕ}
    (hi : ∀ V ∈ b, invPower t e ≤ tau (op V)) (small : e+e+201 ≤ 1100) : False := by
  let := Ready.nontrivial p
  have y := mean_initial (o.nonempty (Ready.has_one p)) (invPower_pos big _).le hi
  rw [sq,invPower_mul] at y
  have l : invPower t 201 ≤ (invPower t 100)^2/32 := by
    rw [sq,invPower_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    exact invPower_gain big (by decide) (by norm_num)
  have g : 4*fixedFine t ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 6000001).trans (power_big big 300001 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big (t^32))).trans (invPower_mono big (by decide))

  have a : 40000*invPower t 2000 ≤ invPower t (e+e)*invPower t 201 := by
    rw [invPower_mul]
    exact invPower_gain big (by omega) (by norm_num)
  have fee : (e+e+201+42)*800 ≤ 1200*799 :=
    (Nat.mul_le_mul_right 800 (Nat.add_le_add small (le_refl 42))).trans (by decide)
  have f := score_limit (n := rounds t (e+e+201)) p d o y (invPower_gain big (by omega) (by norm_num))
    (invPower_pos big 100) le_rfl g price (fun _ z => restart_cost big p.rank z fee)
    (invPower_pos big _).le l a
  rw [invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),one_mul] at f
  exact (rounds_growth t (e+e+201)).not_ge f

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Pass one word to the next interval, with a strictly better trace bound. Finish by induction on its trace exponent. -/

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

set_option exponentiation.threshold 1500000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem terminal_ascent (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w z b₀ : ℕ} (fee : 587405 ≤ 287395+285399+w)
    (small : b₀ ≤ 400) (room : z+t^w ≤ t^20450)
    {W : Rot E} (mem : W ∈ (relatives S R)^orbitLength t q z)
    (bias : invPower t b₀ ≤ tau (op W)) (tail : Disc.Light (t^(powerLength t (finrank ℝ E))) W) : False := by
  have start : BiasedWord t (t^(powerLength t (finrank ℝ E))) J W :=
    ⟨(invPower_mono big (small.trans (by decide))).trans bias,tail⟩
  obtain ⟨j,_,_,b,c,o,price,h⟩ := d.in_window p fee room mem start
  exact exclude_orbit p d o price (fun _ v => bias.trans (h _ v)) (by omega)

theorem successive_ascents {e : ℕ} (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w : ℕ} (lo : 20449 ≤ w) (fee : 587405 ≤ 287395+285399+w)
    (b₀ : ℕ) (top : b₀ ≤ 8982) (band : ((Rotations.Interval.Pilot.splitAt e)+10)+b₀ ≤ e) (high : b₀ ≤ openStart e)
    (z : ℕ) (room : z+(2*b₀+1)*t^w ≤ t^20450)
    {W : Rot E} (mem : W ∈ (relatives S R)^orbitLength t q z)
    (bias : invPower t b₀ ≤ tau (op W)) (tail : Disc.Light (t^(powerLength t (finrank ℝ E))) W) : False := by
  induction b₀ generalizing W z with
  | zero =>
    exact terminal_ascent p d fee (by decide) (by simpa using room) mem bias tail
  | succ b₀ ih =>
    have room' : (z+2*t^w)+(2*b₀+1)*t^w ≤ t^20450 := by
      rw [show 2*(b₀+1)+1 = 2+(2*b₀+1) by omega,add_mul,← add_assoc] at room
      exact room
    have spare : z+t^w ≤ t^20450 := by omega
    by_cases last : b₀+1 ≤ 400
    · exact terminal_ascent p d fee last spare mem bias tail
    have start : BiasedWord t (t^(powerLength t (finrank ℝ E))) J W := ⟨(invPower_mono big (top.trans (by decide))).trans bias,tail⟩
    obtain ⟨V,v,m,k⟩ := d.gap_step scale p (by omega : 400 < b₀+1) top band high
      (by unfold gapIndex; omega) (by omega) (by omega) spare mem start bias
    exact ih (by omega) (by omega) (by omega) (z+2*t^w) room' v m k

theorem two_ascents (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w : ℕ} (lo : 20449 ≤ w) (hi : w < 20450) (fee : 587405 ≤ 287395+285399+w) : False := by
  obtain ⟨e,scale⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  obtain ⟨W,m,bias,tail⟩ := d.after_opening scale p
  exact successive_ascents scale p d (by omega) fee (openStart e) (openStart_range e).1
    ((openStart_range e).2 scale.lo) le_rfl _
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (show 2*openStart e+1 ≤ 2*8982+1 by
      have := openStart_range e; omega)) _).trans (opening_windows_fit big (by omega) hi))
    m bias tail

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
