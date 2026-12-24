/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndBridgeStart
public import PowerGap.TightEndConjugateMoments
public import PowerGap.TightEndGapConflict
public import PowerGap.TightEndKernelLoss

/-! A successful first ascent violates the proposed gap in the trace spectrum. -/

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

theorem opening_wide_twelve (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ t^490502) :
    12*orbitLength t q j ≤ openingSpan t q := by
  have a : 6 ≤ openingPowers t :=
    le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide : 489363 ≠ 0) _)
  have b := a.trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 2) (arcLength_pos t)))
  rw [show 12*orbitLength t q j = 2*orbitLength t q j*6 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q step)) b

theorem opening_conflict (big : 6000001 ≤ t)
    (rank : 2094979+(openIndex e+openIndex e) ≤ e+1)
    (one : 1 ∈ D) (step : j ≤ t^490502)
    (none : NoStart t e (D^openingSpan t q) J)
    (good : HigherStart t (openIndex e-3) J (D^(6*orbitLength t q j))) : False :=
  gap_conflict big rank (by unfold openIndex at *; omega) one step (by have := openIndex_range e; omega) none good

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A uniform polynomial length allowance for enlarging the small initial deficit. -/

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

def arcSteps (t : ℕ) := 150*(Nat.log 2 t+1)*1500000

theorem enough_arc (big : 6000001 ≤ t) :
    1 ≤ (1+(1:ℝ)/200)^(arcSteps t)*invPower t 1500000 := by
  rw [invPower,← div_eq_mul_inv,one_le_div (power_pos big _),arcSteps,pow_mul,pow_mul]
  have h : (2:ℝ) ≤ (1+1/200)^150 := by
    have r : (1:ℝ)+25*(1/200) ≤ (1+1/200)^25 := by norm_num
    rw [show 150=25*6 by decide,pow_mul]
    exact le_trans (by norm_num : (2:ℝ) ≤ (1+25*(1/200))^6)
      (pow_le_pow_left₀ (by norm_num) r _)
  have g : (t:ℝ) ≤ 2^(Nat.log 2 t+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  rw [power,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (g.trans (pow_le_pow_left₀ (by norm_num) h _)) _

theorem arc_steps_length (big : 6000001 ≤ t) : 2^arcSteps t ≤ t^450000000 := by
  have r : 2^(Nat.log 2 t+1) ≤ t^2 := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) (by omega)
  rw [arcSteps,Nat.mul_comm 150,pow_mul,pow_mul,show 450000000 = 2*150*1500000 by decide,
    pow_mul t,pow_mul t]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left r _) _

theorem initial_deficit (big : 6000001 ≤ t) (e : ℕ) :
    invPower t (e-((Rotations.TightEnd.splitAt e)+10)) ≤ arcThreshold t e ^ 2 := by
  rw [arcThreshold,sq,invPower_mul]
  exact invPower_mono big (by omega)

theorem adaptive_gain (big : 6000001 ≤ t) (lo : 2094995 ≤ e)
    (h : invPower t (e-((Rotations.TightEnd.splitAt e)+10)) ≤ 1-r) (b : 1/100 ≤ r)
    (v : s ≤ r^2 + 2*invPower t (e-((Rotations.TightEnd.splitAt e)+3))) :
    (1+1/200)*(1-r) ≤ 1-s := by
  have d := invPower_gain big (by unfold Rotations.TightEnd.splitAt; split <;> omega : e-((Rotations.TightEnd.splitAt e)+10) < e-((Rotations.TightEnd.splitAt e)+3)) (by norm_num : (400:ℝ) ≤ 6000001)
  have p := (invPower_pos big _).le.trans h
  linarith only [h,v,d,mul_le_mul_of_nonneg_right b p]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Every word used to resolve the initial trace gap fits before the first long interval. -/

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

set_option exponentiation.threshold 451000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem span_base (big : 6000001 ≤ t) (q : ℕ) : q+1 ≤ openingSpan t q := by
  have x : q+1 ≤ orbitLength t q 0 := by simpa using orbit_poly big q 0 0 (by decide)
  have r := opening_wide_twelve big q (Nat.zero_le _)
  omega

theorem opening_poly (big : 6000001 ≤ t) {k : ℕ} (h : k ≤ 6000001^2) :
    t^k ≤ (2:ℕ)^(t^20200) := by
  simpa only [orbitLength,mul_zero,zero_add,mul_one] using orbit_poly big 0 0 k h

theorem span_room (big : 6000001 ≤ t) (q : ℕ) :
    t^450000001*openingSpan t q ≤ orbitLength t q (t^493410) := by
  have p : 0 < t := by omega
  have poly := opening_poly big (by decide : 450489364 ≤ (6000001:ℕ)^2)
  have room : t^20200+1+(5*t^490502+t^20200)+(1+t^493361) ≤ 5*t^493410+t^20200 := by
    have a := Nat.pow_le_pow_right p (by decide : 20200 ≤ 493361)
    have b := Nat.pow_le_pow_right p (by decide : 490502 ≤ 493361)
    have c : 8*t^493361 ≤ t^493410 :=
      (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans
      ((pow_succ' t 493361).symm.le.trans (Nat.pow_le_pow_right p (by decide)))
    have r : 1 ≤ t^493361 := Nat.one_le_pow _ _ p
    omega
  rw [openingSpan,orbitLength,orbitLength,openingPowers,arcLength]
  calc
    _ = ((t^450489364*2)*2^(5*t^490502+t^20200)*(2*2^(t^493361)))*(q+1) := by
        rw [show 450489364 = 450000001+489363 by decide,pow_add t]
        ac_rfl
    _ ≤ ((2^(t^20200)*2)*2^(5*t^490502+t^20200)*(2*2^(t^493361)))*(q+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ poly)))
    _ ≤ _ := by
        rw [← pow_succ,← pow_add,← pow_succ',← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! An error allowance depending on the block dimension, used only for the first moment. -/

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

open scoped commutatorElement

theorem Design.precise (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n) :
    ∃ U ∈ (relatives s₀ R)^(2*q),
      ‖ctau J (op ⁅V,U⁆) - ((bias J V)^2:ℝ)‖ ≤ 2*invPower t (e-((Rotations.TightEnd.splitAt e)+3)) := by
  let := Ready.nontrivial p
  have j := scalar_skew (scalar_cases p.units).1
  have x : Commute J (op V) := word_central p.left v
  have z := commute_adj x j
  have hi : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have rk : dR Q ≤ power t (Rotations.TightEnd.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  have allowance := rank_allowance (s := (2*(Rotations.TightEnd.splitAt e)+1)-e) big hi rk (dR_nonneg Q) (by omega)
  have lo : 2094995 ≤ e := le_trans (by decide) scale.lo
  have top := scale.hi
  have hr := scale.remaining
  rw [scale.split_eq] at hr
  have ab := relaxed_errors (h := 0) (l := e-((Rotations.TightEnd.splitAt e)+3)) big p.dim d.moments d.sym
    p.units (norm_op V) (show ‖adjoint (op V)‖ ≤ 1 by rw [adj_op_inv]; exact norm_op _)
    (by rw [pow_zero]; exact le_trans (by omega : 10*1+17 ≤ t) ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
    hi allowance (by unfold Rotations.TightEnd.splitAt; split <;> omega)
  obtain ⟨u,hu,err,_⟩ := one_atom_pair (fun _ => scaledErrors_nonneg big _ _)
    (fun _ => scaledErrors_nonneg big _ _) ab ab
  have c : Commute J (op u.2) := (atom_central p d hu).1
  have m := (read_errors big err).1.meets p.units x (commute_spun c j z)
  exact ⟨u.2,atom_word p d hu,commutator_first p.units c (by simp) m⟩

theorem Design.adaptive_square (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n) (high : 1/100 < bias J V) :
    ∃ W ∈ (relatives s₀ R)^(2*n+4*q),
      invPower t 100 ≤ tau (op W) ∧
      bias J W ≤ (bias J V)^2 + 2*invPower t (e-((Rotations.TightEnd.splitAt e)+3)) := by
  obtain ⟨U,u,h⟩ := d.precise scale p v
  have sqr : SquaresBias 0 (2*invPower t (e-((Rotations.TightEnd.splitAt e)+3))) J V ⁅V,U⁆ :=
    ⟨h,fun l => False.elim (high.not_ge l),fun _ => by simp [Disc.Light]⟩
  refine ⟨_,word_commutator (relatives_inv _ _) v u,?_,sqr.upper⟩
  have lo : 2094995 ≤ e := le_trans (by decide) scale.lo
  linarith only [sqr.real,pow_le_pow_left₀ (by norm_num) high.le 2,
    invPower_tiny big (by decide : 1 ≤ 100),invPower_tiny big (by unfold Rotations.TightEnd.splitAt; split <;> omega : 1 ≤ e-((Rotations.TightEnd.splitAt e)+3))]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Commutators with a dimension dependent error move the trace out of the near-scalar range at polynomial cost. -/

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

theorem Design.adaptive_advance (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n)
    (start : invPower t 100 ≤ tau (op V)) (deficit : invPower t (e-((Rotations.TightEnd.splitAt e)+10)) ≤ 1-bias J V)
    (k : ℕ) :
    ∃ m, m+4*q ≤ 2^k*(n+4*q) ∧ ∃ W ∈ (relatives s₀ R)^m, invPower t 100 ≤ tau (op W) ∧
      (bias J W ≤ 1/100 ∨ (1+1/200)^k*invPower t (e-((Rotations.TightEnd.splitAt e)+10)) ≤ 1-bias J W) := by
  induction k with
  | zero => exact ⟨n,by simp,V,v,start,Or.inr (by simpa using deficit)⟩
  | succ k ih =>
    obtain ⟨m,c,W,w,b,h⟩ := ih
    by_cases a : bias J W ≤ 1/100
    · exact ⟨m,c.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ _))),W,w,b,Or.inl a⟩
    have s := h.resolve_left a
    have g : invPower t (e-((Rotations.TightEnd.splitAt e)+10)) ≤ 1-bias J W :=
      (le_mul_of_one_le_left (invPower_pos big _).le (one_le_pow₀ (by norm_num))).trans s
    obtain ⟨Z,z,kz,up⟩ := d.adaptive_square scale p w (not_le.mp a)
    refine ⟨_,length_twice c,Z,z,kz,Or.inr ?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left s (by norm_num)).trans
      (adaptive_gain big (le_trans (by decide) scale.lo) g (le_of_not_ge a) up)

theorem Design.adaptive_stop (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n)
    (b : 1/100 < bias J V) (deficit : arcThreshold t e ^ 2 ≤ 1-bias J V) :
    ∃ m, m+4*q ≤ 2^arcSteps t*(2*n+4*q+4*q) ∧ ∃ W ∈ (relatives s₀ R)^m,
      invPower t 100 ≤ tau (op W) ∧ bias J W ≤ 1/100 := by
  have g := (initial_deficit big e).trans deficit
  obtain ⟨Z,z,kz,up⟩ := d.adaptive_square scale p v b
  have hi : invPower t (e-((Rotations.TightEnd.splitAt e)+10)) ≤ 1-bias J Z :=
    (g.trans (le_mul_of_one_le_left ((invPower_pos big _).le.trans g)
      (by norm_num : (1:ℝ) ≤ 1+1/200))).trans
        (adaptive_gain big (le_trans (by decide) scale.lo) g b.le up)
  obtain ⟨m,c,W,w,a,f⟩ := d.adaptive_advance scale p z kz hi (arcSteps t)
  refine ⟨m,c,W,w,a,f.resolve_right ?_⟩
  have y := (invPower_pos big _).trans_le (a.trans (real_le_bias J _))
  have dim := scale.hi
  have l := (enough_arc big).trans (mul_le_mul_of_nonneg_left
    (invPower_mono big (by unfold Rotations.TightEnd.splitAt; split <;> omega : e-((Rotations.TightEnd.splitAt e)+10) ≤ 1500000)) (by positivity))
  linarith only [l,y]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Resolving the preliminary alternatives gives a single positive-trace word with a long tail. -/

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

set_option exponentiation.threshold 451000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem Design.adaptive_word (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (start : ¬NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q (t^493410),
      invPower t (openStart e) ≤ tau (op W) ∧ Disc.AtLevel t (powerLength t (finrank ℝ E)) W := by
  have bound := openStart_range e
  have idx := openIndex_range e
  have el := scale.lo
  have cut : openStart e ≤ 735000 := by omega
  have ok : t^(((splitSize t (finrank ℝ E))+10)+openStart e) ≤ finrank ℝ E :=
    (Nat.pow_le_pow_right (by omega : 0 < t) (by rw [scale.split_eq]; omega)).trans scale.lower
  have sqr := d.can_square p cut ok
  have one := Ready.has_one p
  have le := span_base big q
  by_cases hi : ∀ V ∈ (relatives s₀ R)^openingSpan t q, 1/100 < bias J V →
      1-bias J V ≤ arcThreshold t e ^ 2
  · have bad : ¬∀ V ∈ (relatives s₀ R)^openingSpan t q,
        TwoTraces J V → bias J V ≤ invPower t (openIndex e+2) := fun z => start ⟨hi,z⟩
    push Not at bad
    obtain ⟨V,v,u,hv⟩ := bad
    obtain ⟨W,w,con,extra⟩ := sqr _ v
    have l : 2*openingSpan t q+4*q ≤ t^450000001*openingSpan t q :=
      le_trans (by omega : 2*openingSpan t q+4*q ≤ 6*openingSpan t q)
        (Nat.mul_le_mul_right _ (le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide) _)))
    exact ⟨W,pow_subset_pow_right one (l.trans (span_room big q)) w,
      (keep_bias big (show invPower t (openIndex e+2) ≤ bias J V from hv.le)
        (by unfold openStart; omega) le_rfl).trans con.real,extra u⟩
  push Not at hi
  obtain ⟨V,v,b,g⟩ := hi
  obtain ⟨m,c,T,u,lo,small⟩ := d.adaptive_stop scale p v b g.le
  obtain ⟨U,w,r,_⟩ := sqr _ u
  obtain ⟨W,a,f,tail⟩ := d.can_mix p cut ok _ _ u w small (r.second small)
  have l := length_twice (length_twice c)
  have lim : 2^(arcSteps t+2)*(2*openingSpan t q+4*q+4*q) ≤
      t^450000001*openingSpan t q := by
    rw [pow_add,mul_assoc,show 450000001=450000000+1 by decide,pow_succ t 450000000,
      mul_assoc (t^450000000)]
    apply Nat.mul_le_mul (arc_steps_length big)
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show 128 ≤ t by omega))
    omega
  have k := (l.trans lim).trans (span_room big q)
  exact ⟨W,pow_subset_pow_right one (by omega) a,
    real_third big lo small r f (by unfold openStart; omega) le_rfl,tail⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The filtered charge covers all doublings on the coarse mesh. -/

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

variable {b₀ r₀ z w : ℕ}

theorem Design.arc_gap_ascent (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (o : ArcOrbit (relatives s₀ R) t q j (forbidden J K Q) b c) (step : j ≤ n)
    (lo : 400 < b₀) (top : b₀ ≤ 623116)
    (sharp : 2*gapIndex b₀ ≤ max 2016 (2*((min e 3000001-2507500)/3)+16))
    (fit : (gapIndex b₀-3)+8 < 311577)
    (none : GapAt t e (gapIndex b₀) ((relatives s₀ R)^gapSpan t q n) J)
    (price : c.card ≤ 2^(2*(finrank ℝ E*t^(gapCharge (gapIndex b₀))))*b.card)
    (hi : ∀ V ∈ b, invPower t b₀ ≤ tau (op V)) : False := by
  let := Ready.nontrivial p
  let P := forbidden J K Q
  have fit' := gap_index_fits lo top
  have rank := Ready.gap_rank scale p fit'.2.1 none
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t (Rotations.TightEnd.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  have q : (Rotations.TightEnd.splitAt e)+(b₀+4) < e := by
    have th := gap_threshold_room rank fit'.1 sharp
    unfold gapIndex at th
    omega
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The unused interval absorbs the powering test as well as the subsequent polynomially many letters. -/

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

set_option exponentiation.threshold 451000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem gap_poly (big : 6000001 ≤ t) {k : ℕ} (h : k ≤ 6000001^2) :
    t^k ≤ (2:ℕ)^(t^20200) := by
  simpa only [orbitLength,mul_zero,zero_add,mul_one] using orbit_poly big 0 0 k h

theorem gap_length (big : 6000001 ≤ t) (q z : ℕ) (long : 493362 ≤ w) :
    t^450000001*gapSpan t q (z+t^w) ≤ orbitLength t q (z+2*t^w) := by
  have p : 0 < t := by omega
  have poly := gap_poly big (by decide : 450489364 ≤ (6000001:ℕ)^2)
  have room : t^20200+1+(5*(z+t^w)+t^20200)+(1+t^493361) ≤
      5*(z+2*t^w)+t^20200 := by
    have a := Nat.pow_le_pow_right p (by decide : 20200 ≤ 493361)
    have b := Nat.pow_le_pow_right p (show 493361 ≤ w by omega)
    have r : 1 ≤ t^493361 := Nat.one_le_pow _ _ p
    omega
  rw [gapSpan,orbitLength,orbitLength,openingPowers,arcLength]
  calc
    _ = ((t^450489364*2)*2^(5*(z+t^w)+t^20200)*(2*2^(t^493361)))*(q+1) := by
        rw [show 450489364 = 450000001+489363 by decide,pow_add t]
        ac_rfl
    _ ≤ ((2^(t^20200)*2)*2^(5*(z+t^w)+t^20200)*(2*2^(t^493361)))*(q+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ poly)))
    _ ≤ _ := by
        rw [← pow_succ,← pow_add,← pow_succ',← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A regular pair or an appreciable deficit gives a positive trace at the next level, with a fresh long moment bound. -/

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

set_option exponentiation.threshold 451000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem Design.gap_word (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (lo : 400 < b₀) (hi : b₀ ≤ 623116) (band : ((Rotations.TightEnd.splitAt e)+10)+b₀ ≤ e)
    (long : 493362 ≤ w) (start : ¬GapAt t e (gapIndex b₀) ((relatives s₀ R)^gapSpan t q (z+t^w)) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q (z+2*t^w),
      invPower t (b₀-1) ≤ tau (op W) ∧ Disc.AtLevel t (powerLength t (finrank ℝ E)) W := by
  have el := scale.lo
  have cut : b₀-1 ≤ 735000 := by omega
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
    obtain ⟨W,w',con,extra⟩ := sqr _ v
    have l : 2*gapSpan t q (z+t^w)+4*q ≤ t^450000001*gapSpan t q (z+t^w) :=
      le_trans (by omega : 2*gapSpan t q (z+t^w)+4*q ≤ 6*gapSpan t q (z+t^w))
        (Nat.mul_le_mul_right _ (le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide) _)))
    exact ⟨W,pow_subset_pow_right one (l.trans cost) w',
      (keep_bias big (show invPower t (gapIndex b₀+2) ≤ bias J V from hv.le)
        gain le_rfl).trans con.real,extra u⟩
  push Not at hi
  obtain ⟨V,v,b,g⟩ := hi
  obtain ⟨m,c,T,u,trace,small⟩ := d.adaptive_stop scale p v b g.le
  obtain ⟨U,w',r,_⟩ := sqr _ u
  obtain ⟨W,a,f,tail⟩ := d.can_mix p cut ok _ _ u w' small (r.second small)
  have l := length_twice (length_twice c)
  have lim : 2^(arcSteps t+2)*(2*gapSpan t q (z+t^w)+4*q+4*q) ≤
      t^450000001*gapSpan t q (z+t^w) := by
    rw [pow_add,mul_assoc,show 450000001=450000000+1 by decide,pow_succ t 450000000,
      mul_assoc (t^450000000)]
    apply Nat.mul_le_mul (arc_steps_length big)
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show 128 ≤ t by omega))
    omega
  have k := (l.trans lim).trans cost
  exact ⟨W,pow_subset_pow_right one (by omega) a,
    real_third big trace small r f (by omega) le_rfl,tail⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Start from the dimension obstruction alone, then carry only a word from one interval to the next. -/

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

variable {b₀ r₀ z w : ℕ}

theorem gap_sharp (high : b₀ ≤ openStart e) :
    2*gapIndex b₀ ≤ max 2016 (2*((min e 3000001-2507500)/3)+16) := by
  unfold openStart openIndex at high
  unfold gapIndex
  generalize min e 3000001-2507500 = m at high ⊢
  omega

theorem Design.gap_step (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (lo : 400 < b₀) (hi : b₀ ≤ 623116) (band : ((Rotations.TightEnd.splitAt e)+10)+b₀ ≤ e) (high : b₀ ≤ openStart e)
    (fit : (gapIndex b₀-3)+8 < 311577) (long : 493362 ≤ w)
    (fee : 5095005 ≤ 2507400+2094499+w) (room : z+t^w ≤ t^493650)
    (m : W ∈ (relatives s₀ R)^orbitLength t q z)
    (seed : BiasedWord t (powerLength t (finrank ℝ E)) J W) (pos : invPower t b₀ ≤ tau (op W)) :
    ∃ V ∈ (relatives s₀ R)^orbitLength t q (z+2*t^w),
      invPower t (b₀-1) ≤ tau (op V) ∧ Disc.AtLevel t (powerLength t (finrank ℝ E)) V := by
  apply d.gap_word scale p lo hi band long
  intro gap
  have a := gap_index_fits lo hi
  have sharp := gap_sharp high
  obtain ⟨j,_,step,f,c,o,price,tr⟩ := d.arc_gap_window (pilot_scale p.scale) scale p fee a.2.1 a.1 sharp gap room m seed
  exact d.arc_gap_ascent scale p o step.le lo hi sharp fit gap price (fun V v => pos.trans (tr V v))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Amplify either sign of the initial trace on a common coarse mesh. -/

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

theorem Design.arc_not_early (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K) :
    ¬ NoStart t e ((relatives s₀ R)^openingSpan t q) J := by
  intro none
  let := Ready.nontrivial p
  obtain ⟨v,low,top,tight,j,step,b,c,o,card,y⟩ := d.second_advance scale p none
  have room : finrank ℝ E*t^2094799 ≤ finrank ℝ E*t^2094809 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t (Rotations.TightEnd.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  let P := forbidden J K Q
  have g : (Rotations.TightEnd.splitAt e)+(v+4) < e := by have := window_split scale.lo; omega
  have rP : dR P ≤ 4*dR Q := by unfold dR; exact_mod_cast forbidden_rank J K Q
  have pp : exceptionalRatio P ≤ invPower t (v+4) := by
    refine le_trans ?_ (score_precision_at g big hv sz)
    exact mul_le_mul_of_nonneg_right (by linarith only [rP,dR_nonneg Q]) (inv_nonneg.mpr (dR_nonneg E))
  have idx := openIndex_range e
  obtain ⟨f,r,n,cost,z⟩ := arc_finish (r := openGain e v) (ℓ := openIndex e) p d
    (P := P) rfl o card (by omega) pp (by omega) y (by unfold openGain; omega)
  have h := arc_restart (ℓ := openIndex e-3) (by omega) p d o r n cost
    ((opening_budget big p.rank low top tight le_rfl).trans room)
    (by rwa [Nat.sub_add_cancel (by omega : 3 ≤ openIndex e)])
  exact opening_conflict big (Ready.gap_rank (l := openIndex e) (n := t^490502) (q := q) scale p (by omega) none) (Ready.has_one p) step.le none h

theorem Design.after_opening (scale : BlockScale t (finrank ℝ E) e) (p : Ready big i h s₀ R J K)
    (d : Design law Q q t i h s₀ R J K) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q (t^493410),
      invPower t (openStart e) ≤ tau (op W) ∧ Disc.AtLevel t (powerLength t (finrank ℝ E)) W := by
  exact d.adaptive_word scale p (d.arc_not_early scale p)

theorem opening_windows_fit (big : 6000001 ≤ t) {w : ℕ} (lo : 493410 ≤ w) (hi : w < 493649) :
    t^493410+(2*623116+1)*t^w ≤ t^493649 := by
  have a := Nat.pow_le_pow_right (by omega : 0 < t) lo
  have k := Nat.pow_le_pow_right (by omega : 0 < t) (show w+1 ≤ 493649 from hi)
  rw [pow_succ'] at k
  refine le_trans ?_ ((Nat.mul_le_mul_right _ (by omega : 1500000 ≤ t)).trans k)
  omega


end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The terminal ascent forces a contradiction with the variance estimate. -/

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

theorem exclude_orbit (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c)
    (price : c.card ≤ 2^(2*(finrank ℝ E*t^2092999))*b.card) {e : ℕ}
    (hi : ∀ V ∈ b, invPower t e ≤ tau (op V)) (small : e+e+201 ≤ 1100) : False := by
  let := Ready.nontrivial p
  have y := mean_initial (o.nonempty (Ready.has_one p)) (invPower_pos big _).le hi
  rw [sq,invPower_mul] at y
  have l : invPower t 201 ≤ (invPower t 100)^2/32 := by
    rw [sq,invPower_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    exact invPower_gain big (by decide) (by norm_num)
  have g : 4*fixedFine t ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 6000001).trans (power_big big 3000001 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big (t^32))).trans (invPower_mono big (by decide))

  have a : 320000*invPower t 2000 ≤ invPower t (e+e)*invPower t 201 := by
    rw [invPower_mul]
    exact invPower_gain big (by omega) (by norm_num)
  have fee : (e+e+201+42)*8000 ≤ 1200*7999 :=
    (Nat.mul_le_mul_right 8000 (Nat.add_le_add small (le_refl 42))).trans (by decide)
  have f := score_limit (n := rounds t (e+e+201)) p d o y (invPower_gain big (by omega) (by norm_num))
    (invPower_pos big 100) le_rfl g price (fun _ z => restart_cost big p.rank z fee)
    (invPower_pos big _).le l a
  rw [invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),one_mul] at f
  exact (rounds_growth t (e+e+201)).not_ge f

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
