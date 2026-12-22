/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ClosingCoreTrace
public import PowerGap.ClosingCountingBlock
public import PowerGap.ClosingKernelFlip
public import PowerGap.ClosingOpeningWindow
public import PowerGap.ClosingPlaneCommon
public import PowerGap.ClosingRayScore
public import PowerGap.ClosingSparseProjection
public import PowerGap.ClosingSquareCount
public import PowerGap.ClosingSummandActions
public import PowerGap.ClosingWindowPayments
public import PowerGap.PilotPrelude

/-! A large score against a fixed net supplies a new starting word. The diameter alternative is impossible because each short translate would have a distinct image in the net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^2135809)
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
end BGT.Gap.Power.Rotations.Closing
end

/-! The first ascent pays for the graph argument as well. The second ascent starts again from its own net, so the bit costs from the two runs do not multiply. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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

theorem orbit_budget (big : 6000001 ≤ t) {d w : ℕ} (base : t^2135996 ≤ d)
    (small : n ≤ rounds t w) (fit : (w+42)*8000 ≤ 1200*7999) :
    charges t (2*(d*t^2133999)) n+20*d ≤ d*t^2135809 :=
  charge_budget big ((pow_pos (by omega : 0 < t) _).trans_le base) (by decide) (by decide) small fit

theorem restart_cost (big : 6000001 ≤ t) {d w : ℕ} (base : t^2135996 ≤ d)
    (small : n ≤ rounds t w) (fit : (w+42)*8000 ≤ 1200*7999) :
    charges t (2*(d*t^2133999)) n+1 ≤ d*t^2135809 := by
  have p : 0 < d := (pow_pos (by omega : 0 < t) _).trans_le base
  exact (Nat.add_le_add_left (by omega : 1 ≤ 20*d) _).trans (orbit_budget big base small fit)

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! A nonterminal ascent only has to reach the threshold for the next trace exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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
end BGT.Gap.Power.Rotations.Closing
end

/-! The first ascent uses the common signed trace of all conjugates and a smaller number of steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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

theorem opening_fee {v : ℕ} (top : v ≤ 432016) (e : ℕ) (_sharp : 2*v+2135999 ≤ e+34) :
    (openGain e v+42)*8000 ≤ (openGain e v+191)*7999 := by unfold openGain openIndex; omega

theorem opening_budget (big : 6000001 ≤ t) {d v : ℕ} (base : t^2135996 ≤ d)
    (low : openIndex e+2 ≤ v) (top : v ≤ 432016) (sharp : 2*v+2135999 ≤ e+34) (small : n ≤ rounds t (openGain e v)) :
    charges t (2*(d*t^(openPrice e v))) n+20*d ≤ d*t^2135799 := by
  have dp := (pow_pos (by omega : 0 < t) _).trans_le base
  have := openIndex_range e
  exact charge_budget big dp (by unfold openPrice; omega)
    (by unfold openPrice openGain; omega) small (opening_fee top e sharp)

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! A common reserve for the conjugated powers and all the words used to round products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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
end BGT.Gap.Power.Rotations.Closing
end

/-! A single short-word ball includes all the translated comparisons, also for powers of the orbit seed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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
end BGT.Gap.Power.Rotations.Closing
end

/-! A near-identity contraction absorbs at most a fixed part of the mean square on the good subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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
    (fee : dR E*(tower t 544810)⁻¹ ≤ 1/32) (hx : x ∈ (forbidden J K Q)ᗮ) :
    ‖x‖^2 ≤ 4 * law.mean (fun U => ‖A (U⁻¹ x)‖^2) := by
  let B := (1/2:ℝ) • (1-A)
  have b : 2*‖frame B‖^2 + dR E*(tower t 544810)⁻¹ ≤ 1/16 := by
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
end BGT.Gap.Power.Rotations.Closing
end

/-! A map small on the translated range of a common contraction is small on every good direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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
    (fee : dR E*(tower t 544810)⁻¹ ≤ 1/32)
    (unit : ‖x‖ ≤ 1) (hit : ∀ i ∈ law.atoms, ‖adjoint A (i.2⁻¹ x)‖ ≤ δ) :
    ‖Pᗮ.starProjection x‖^2 ≤ 4*(δ^2 + dR E*(tower t 544810)⁻¹) := by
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
  linarith only [d,u,w,z,mul_nonneg (dR_nonneg E) (inv_nonneg.mpr (tower_pos t 544810).le)]

theorem kernel_restrict (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (p : P = forbidden J K Q)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 544810)⁻¹ ≤ 1/32)
    (u : ‖M‖ ≤ 2) (hit : ∀ i ∈ law.atoms, ‖M*op i.2*A‖ ≤ δ)
    (c : 0 ≤ ε) (r : 16*(δ^2 + dR E*(tower t 544810)⁻¹) ≤ ε^2) :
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
end BGT.Gap.Power.Rotations.Closing
end

/-! A uniform restriction estimate after any permitted right translate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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
theorem kernel_twist (U V X W : Rot E) (A : E →L[ℝ] E) :
    (op V-op U)*op X*op W*A =
      op (U*(X*W)) * ((op ((X*W)⁻¹*(U⁻¹*V)*(X*W))-1)*A) := by
  have e : U*(X*W)*((X*W)⁻¹*(U⁻¹*V)*(X*W)) = V*(X*W) := by group
  rw [← mul_assoc (op (U*(X*W))),mul_sub,mul_one,← map_mul op,e]
  rw [sub_mul,sub_mul,← map_mul op,← map_mul op,← map_mul op,← map_mul op]
  simp only [mul_assoc]

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}

theorem ArcControl.uniform (g : ArcControl E C J K r η δ ρ)
    (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (p : P = forbidden J K Q) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (fee : dR E*(tower t 544810)⁻¹ ≤ 1/32)
    (near : NearOn (U⁻¹*V) 1 (r+r) (3*η))
    (inside : ∀ i ∈ law.atoms, (X*i.2)⁻¹*(U⁻¹*V)*(X*i.2) ∈ C)
    (c : 0 ≤ ε) (a : 16*(δ^2 + dR E*(tower t 544810)⁻¹) ≤ ε^2) :
    ‖(op V-op U)*op X*Pᗮ.starProjection‖ ≤ ε := by
  obtain ⟨A,f,cost,small⟩ := g.stable
  refine kernel_restrict big h g.scalar p dim f cost fee ?_ ?_ c a
  · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_op _)).trans ?_)
    exact (norm_sub_le _ _).trans ((add_le_add (norm_op V) (norm_op U)).trans_eq (by norm_num))
  intro i hi
  rw [kernel_twist]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans
    (small _ (inside i hi) (near.pull _)))

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! The exceptional rank pays for the normalized error from any aligned pair, including all its controlled powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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

theorem arc_fee (big : 6000001 ≤ t) (lo : t^e ≤ d) (fit : ((Rotations.Closing.splitAt e)+25)+j+j < e) :
    320*(↑(t^((Rotations.Closing.splitAt e)+25):ℕ):ℝ) ≤ (d:ℝ)*(invPower t j)^2 := by
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,le_div_iff₀ (power_pos big _)]
  change 320*power t ((Rotations.Closing.splitAt e)+25) * power t (j+j) ≤ (d:ℝ)
  rw [mul_assoc,power_mul]
  exact (power_gain big (by omega : ((Rotations.Closing.splitAt e)+25)+(j+j) < e) (by norm_num)).trans
    (Nat.cast_le.mpr lo)

theorem arc_fit (big : 6000001 ≤ t) (hi : d ≤ t^3000001) (lo : t^e ≤ d)
    (fit : ((Rotations.Closing.splitAt e)+25)+j+j < e) :
    8*(((t^((Rotations.Closing.splitAt e)+25)+t^((Rotations.Closing.splitAt e)+25):ℕ)):ℝ) + 2*(d:ℝ)*(3*(tower t 50)⁻¹)^2 ≤
      (d:ℝ)*(invPower t j)^2 := by
  have a : (d:ℝ)*(3*(tower t 50)⁻¹)^2 ≤ 1 := by
    refine le_trans ?_ (core_walk big hi)
    have w : 1 ≤ (coreM t:ℝ) := by rw [coreM_cast];exact tower_one _ _
    have v := tower_pos t 50
    gcongr
    linarith only [w]
  rw [Nat.cast_add]
  have l : 1 ≤ (↑(t^((Rotations.Closing.splitAt e)+25):ℕ):ℝ) := power_one big _
  linarith only [a,arc_fee big lo fit,l]

variable [DecidableEq (Rot E)]

theorem ArcScale.control (big : 6000001 ≤ t) (g : ArcScale t e (finrank ℝ E))
    (s : ScalarList J K) (a : CoreAccess D J (coreH t) (coreM t) C)
    (b : Early D J (arcThreshold t e) θ) (fit : ((Rotations.Closing.splitAt e)+25)+j+j < e) :
    ArcControl E C J K (t^((Rotations.Closing.splitAt e)+25)) (tower t 50)⁻¹ (tower t 40)⁻¹ (invPower t j) :=
  ⟨s,⟨D,_,_,_,_,a,b,common_budget big g⟩,(invPower_pos big j).le,invPower_one big _,
    arc_fit big g.max g.lower fit,
    (arc_fee big g.lower fit).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (invPower_pos big _).le (invPower_one big _)))⟩

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Quantitative budget at the translated inputs that occur in the conditioning argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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

theorem arc_design_small (big : 6000001 ≤ t) (hi : d ≤ t^3000001) :
    (d:ℝ) * (tower t 544810)⁻¹ ≤ invPower t 5000000 := by
  rw [invPower,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul]
  have q : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr hi
  refine (mul_le_mul_of_nonneg_right q (power_pos big _).le).trans ?_
  rw [power_mul]
  exact polynomial_le_tower big (by decide) _ (by decide)

theorem arc_precision (big : 6000001 ≤ t) (hi : d ≤ t^3000001) :
    (d:ℝ)*(tower t 544810)⁻¹ ≤ 1/32 ∧
      16*(((tower t 40)⁻¹)^2 + (d:ℝ)*(tower t 544810)⁻¹) ≤ (invPower t 2134799)^2 := by
  have h := arc_design_small big hi
  have p : ((tower t 40)⁻¹)^2 ≤ invPower t 5000000 := by
    rw [inv_pow,invPower]
    exact (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (power_pos big _)).mpr
      ((polynomial_le_tower big (by decide) _ (by decide)).trans
        (le_self_pow₀ (tower_one _ _) (by decide)))
  refine ⟨h.trans ((invPower_tiny big (by decide)).trans (by norm_num)),?_⟩
  rw [sq (invPower t 2134799),invPower_mul]
  linarith only [h,p,invPower_gain big (by decide : 2134799+2134799 < 5000000)
    (by norm_num : (32:ℝ) ≤ 6000001)]

theorem arc_price (big : 6000001 ≤ t) (lo : 54 ≤ j) {d : ℕ} (dp : 0 < d) :
    (t^50+3)*2 ≤ d*t^(j-1) := by
  have tp : 0 < t := by omega
  have b := Nat.mul_le_mul_right (t^50) (show 8 ≤ t by omega)
  have h := pow_pos tp 50
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ dp)
  exact le_trans (by omega : (t^50+3)*2 ≤ t*t^50) ((pow_succ' _ _).symm.le.trans
    (Nat.pow_le_pow_right tp (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Round at the small scale on every translate of a good column. On the whole space only a coarse estimate is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

def ArcRound (D : Finset (Rot E)) (t L : ℕ) (P : Submodule ℝ E) (X Y : Rot E) :=
  separation X Y ≤ invPower t 200 ∧
    ∀ V ∈ D^(3*L), ‖(op X - op Y)*op V*Pᗮ.starProjection‖ ≤ invPower t 2134799

def ArcNet (D : Finset (Rot E)) (t L : ℕ) (P : Submodule ℝ E) (c₀ : Finset (Rot E)) :=
  ∀ X ∈ D^(32*L), ∃ Y ∈ c₀, ArcRound D t L P X Y

theorem Design.arc_net (p : Ready big i h S R J K) (a : Design law Q q t i h S R J K)
    (g : ArcScale t e (finrank ℝ E)) (room : j ≤ n)
    (b : Early ((relatives S R)^gapSpan t q n) J (arcThreshold t e) θ)
    (m : Mesh J ((relatives S R)^(32*orbitLength t q j)) b₀) :
    ∃ c₀, ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c₀ ∧
      c₀.card ≤ 2^((t^50+3)*2)*b₀.card := by
  let := Ready.nontrivial p
  have lo := g.lo
  have u := g.control big p.units (Ready.arc_access p q room) b (j := 200) (by unfold Rotations.Closing.splitAt; split <;> omega)
  have one := Ready.has_one p
  have sym := relatives_inv S R
  obtain ⟨c,hc,z,h⟩ := m.refine u (fun _ x _ y => arc_diff big one sym le_rfl x y)
  refine ⟨c,fun X hx => ?_,z⟩
  obtain ⟨Y,hy,w⟩ := h X hx
  refine ⟨Y,hy,by rw [separation_symm];exact u.near w,fun V hv => ?_⟩
  have f := arc_precision big p.dim
  refine u.uniform big a.moments rfl (ray_capacity p a) f.1 w ?_
    (invPower_pos big _).le f.2
  intro i hi
  have l := mul_mem_mul hv (atom_word p a hi)
  rw [← pow_add] at l
  refine arc_twist big one sym (hc hy) hx l le_rfl ?_
  have t₀ : q+1 ≤ orbitLength t q j := by simpa using orbit_poly big q j 0 (by decide)
  have d : 5 ≤ t^3000002 := le_trans (by omega : 5 ≤ t) (Nat.le_self_pow (by decide) _)
  exact le_trans (by omega : _ ≤ orbitLength t q j * 5) (Nat.mul_le_mul_left _ d)

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Telescope with an arbitrary bound on the terminal mesh. The crude version needs only ambient dimension and the fine cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

theorem Design.terminal_crude (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (2*e+55) 5136005 ≤ e+k+m)
    (room : j ≤ t^544650) (mesh : Mesh J ((relatives S R)^orbitLength t q j) b₀) :
    b₀.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  let := Ready.nontrivial p
  have low : fixedR t ≤ 1 := dyadic_small _ _
  refine local_window_cap (v:=5136004) big scale.upto scale.lower fee
    (fun U x V y uv => low.trans_lt (mesh.apart U x V y uv)) ?_
  refine p.cap _ (orbit_limit big d.length room) _ mesh.subset ?_
  intro U x V y uv
  exact ((fixed_margin big p.index p.stage d.error room).trans low).trans_lt
    ((mesh.apart U x V y uv).trans_le (separation_le U V))

theorem Design.telescope_mesh (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (low : 54 ≤ k) (z : ℕ)
    (fee : ∀ b : Finset (Rot E), Mesh J ((relatives S R)^orbitLength t q (z+t^m)) b →
      b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m))
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ a c : Finset (Rot E),
      Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  let := Ready.nontrivial p
  choose f hf using fun j => mesh_exists p.units ((relatives S R)^orbitLength t q j)
  have ne : 1 ≤ (f z).card := card_pos.mpr
    ((hf z).nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩)
  have cost := fee _ (hf _)
  obtain ⟨v,l,c⟩ := telescope_card (f := fun k => (f (z+k)).card)
    (N := t^m) (A := finrank ℝ E*t^(k-1)) (pow_pos (by omega) _) (by simpa using ne) cost
  rw [← add_assoc] at c
  have g : ArcScale t e (finrank ℝ E) := ⟨scale.lo,scale.lower,scale.upto,p.dim⟩
  have b' : Mesh J ((relatives S R)^(32*orbitLength t q (z+v))) (f (z+v+1)) :=
    by rw [← orbit_succ]; exact hf _
  obtain ⟨a,w,hc⟩ := d.arc_net p g (by omega : z+v ≤ z+t^m) b b'
  refine ⟨z+v,by omega,by omega,f (z+v),a,hf _,w,?_⟩
  refine hc.trans ((Nat.mul_le_mul_left _ c).trans ?_)
  rw [← mul_assoc,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have r := arc_price big low (finrank_pos (R := ℝ) (M := E))
  refine (Nat.add_le_add_right r _).trans ?_
  rw [← two_mul,← mul_left_comm (finrank ℝ E)]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (show 2 ≤ t by omega))).trans
    (by rw [← pow_succ',Nat.sub_add_cancel (by omega)])

theorem Design.arc_window (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (2*e+55) 5136005 ≤ e+k+m)
    (low : 54 ≤ k) (z : ℕ) (room : z+t^m ≤ t^544650)
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ a c : Finset (Rot E),
      Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  exact d.telescope_mesh p scale low z (fun _ => d.terminal_crude p scale fee room) b

end Sketch
end BGT.Gap.Power.Rotations.Closing
end
