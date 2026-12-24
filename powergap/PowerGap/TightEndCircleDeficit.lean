/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import PowerGap.PilotPrelude
public import PowerGap.TightEndGramMean
public import PowerGap.TightEndJetRoom
public import PowerGap.TightEndJetSeparation
public import PowerGap.TightEndJointCluster
public import PowerGap.TightEndPowerSieve
public import PowerGap.TightEndProjectionCapture
public import PowerGap.TightEndPulseCommutator
public import PowerGap.TightEndSquareCount
public import PowerGap.TraceBlock

/-! A version of the code bound allowing exceptional pairs detected by the determinant at a single power. -/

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

variable {F I : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype I] {s : Finset ℕ} {h Q k M : ℕ} {a : ℝ}

def filterRank (d e k M : ℕ) := (e+k-1).choose k * (d^2+1)^M

omit [FiniteDimensional ℝ F] in
theorem filter_code_b (b : OrthonormalBasis A ℝ F) (f : I → Rot E) (v : I → F) (unit : ∀ i, ‖v i‖ = 1)
    (pos : ∀ j ∈ s, 0 < j) (top : ∀ j ∈ s, j ≤ Q) (lim : h ≤ finrank ℝ E)
    (deg : Q*finrank ℝ E*h*s.card ≤ M)
    (pair : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ a ∨
       ∃ q ∈ s, |angleFilter h q ((f i)⁻¹*f j)| ≤ a^k)
    (small : 2*((Fintype.card (Sym A k) * (finrank ℝ E^2+1)^M):ℝ)*(a^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*(Fintype.card (Sym A k) * (finrank ℝ E^2+1)^M) := by
  obtain ⟨W,p,one,rows⟩ := coordinate_space f (stdOrthonormalBasis ℝ E)
  rw [Fintype.card_fin] at p
  refine polynomial_code (a := a) b v unit p M k
    (fun i j => angleSieve s h ((f i)⁻¹*f j))
    (fun i => row_power_mono one deg (sieve_degree f one rows (f i) lim top)) ?_ ?_ ?_
  · intro i
    rw [inv_mul_cancel,sieve_one pos lim]
  · intro i j e
    rw [abs_mul,abs_pow]
    rcases pair i j e with l|⟨q,hq,r⟩
    · exact (mul_le_of_le_one_right (by positivity) (sieve_unit pos lim _)).trans
        (pow_le_pow_left₀ (abs_nonneg _) l _)
    · have b : |⟪v i,v j⟫| ≤ 1 := by simpa [unit] using abs_real_inner_le_norm (v i) (v j)
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) b)).trans
        ((sieve_le pos lim _ hq).trans r)
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using small

theorem filter_code (f : I → Rot E) (v : I → F) (unit : ∀ i, ‖v i‖ = 1)
    (pos : ∀ j ∈ s, 0 < j) (top : ∀ j ∈ s, j ≤ Q) (lim : h ≤ finrank ℝ E)
    (deg : Q*finrank ℝ E*h*s.card ≤ M)
    (pair : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ a ∨
       ∃ q ∈ s, |angleFilter h q ((f i)⁻¹*f j)| ≤ a^k)
    (small : 2*(filterRank (finrank ℝ E) (finrank ℝ F) k M:ℝ)*(a^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*filterRank (finrank ℝ E) (finrank ℝ F) k M := by
  have y := filter_code_b (stdOrthonormalBasis ℝ F) f v unit pos top lim deg pair
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at y
  exact y (by simpa only [filterRank,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using small)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Absorb the auxiliary polynomial dimension into one spare power in the spherical code estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t d e n j i k m l r M L H a : ℕ}

theorem coordinate_price_bound (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    d^2+1 ≤ 2^(t^2) := by
  have a : d^2 ≤ t^6000002 :=
    (Nat.pow_le_pow_left dim 2).trans_eq (pow_mul t 3000001 2).symm
  have p : 0 < t^6000002 := pow_pos (by omega) _
  calc
    _ ≤ 2*t^6000002 := by omega
    _ ≤ t*t^6000002 := Nat.mul_le_mul_right _ (by omega)
    _ = t^6000003 := (pow_succ' _ _).symm
    _ ≤ (2^(t-2))^6000003 := by
      apply Nat.pow_le_pow_left
      rw [show t-2=t-3+1 by omega,pow_succ']
      have := Nat.lt_two_pow_self (n := t-3)
      omega
    _ ≤ 2^(t^2) := by
      rw [← pow_mul,sq]
      apply Nat.pow_le_pow_right (by decide)
      refine (Nat.mul_le_mul_left (t-2) (show 6000003 ≤ t+2 by omega)).trans ?_
      have ht : t-2+2=t := by omega
      nlinarith

theorem sieve_price_bound (big : 6000001 ≤ t) (dim : d ≤ t^3000001)
    (deg : M ≤ d*t^m) (room : 2+m ≤ j) :
    (d^2+1)^M ≤ 2^(d*t^j) := by
  refine (Nat.pow_le_pow_left (coordinate_price_bound big dim) _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ deg).trans ?_
  rw [mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) room)

theorem filter_discount (big : 6000001 ≤ t) {N : ℕ} (cost : N ≤ 2^k) (i : ℕ) :
    (N:ℝ)*invPower t (i+1)^(2*k) ≤ invPower t i^(2*k) := by
  have h : N ≤ (t^1)^(2*k) := by
    rw [pow_mul]
    exact cost.trans (Nat.pow_le_pow_left (by
      rw [pow_one]; exact (show 2 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)) _)
  have g : (N:ℝ) ≤ power t 1^(2*k) := by unfold power; exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right g
    (pow_nonneg (invPower_pos big _).le _)).trans_eq ?_
  rw [← mul_pow,← invPower_mul,mul_left_comm,show invPower t 1 = (power t 1)⁻¹ from rfl,
    mul_inv_cancel₀ (power_pos big _).ne',mul_one]

theorem filter_small (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^3000001)
    (size : e ≤ d*t^l) (deg : M ≤ d*t^m) (room : 2+m ≤ j) (cap : j ≤ l)
    (angle : l < j+(i+i)) :
    2*(filterRank d e (d*t^j) M:ℝ)*(invPower t (i+1)^(d*t^j))^2 ≤ 1 := by
  have tp : 0 < t := by omega
  have cheap : 8*((e+d*t^j-1:ℕ):ℝ)*invPower t i^2 ≤ ((d*t^j:ℕ):ℝ) := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _)]
    have a : 8*(e+d*t^j-1) ≤ (d*t^j)*t^(i+i) := by
      rw [mul_assoc,← pow_add]
      refine le_trans (b := 16*(d*t^l)) ?_ ?_
      · have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp cap)
        omega
      rw [mul_left_comm]
      refine Nat.mul_le_mul_left _ ?_
      apply (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)).trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right tp angle
    unfold power
    exact_mod_cast a
  have two := ((by omega : 2 ≤ t).trans (Nat.le_self_pow (by omega : j ≠ 0) t)).trans
    (Nat.le_mul_of_pos_left _ dp)
  refine le_trans ?_ (small_binomial _ _ two cheap)
  rw [filterRank,Nat.cast_mul,← mul_assoc,mul_assoc (2*_:ℝ),← pow_mul,mul_comm (d*t^j) 2]
  have p := invPower_pos big (i+1)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (filter_discount big (sieve_price_bound big dim deg room) i) (by positivity) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Bound the size of a finite family after removing resonant pairs with a polynomial. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t d e n j i k m l r M L H a : ℕ}

theorem filter_price (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^3000001)
    (size : e ≤ d*t^l) (deg : M ≤ d*t^m) (room : 2+m ≤ j) (cap : j ≤ l) (hi : l ≤ 3000001) :
    2*filterRank d e (d*t^j) M ≤ 2^(d*t^(j+4)) := by
  have tp : 0 < t := by omega
  have a := angular_rectangle_cost big (by decide : 0 ≤ 6000002) (cap.trans hi) dim dp
    (size.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp hi)))
  have w : 2 ≤ 4*t^0 := by simp
  rw [filterRank,← Nat.mul_assoc]
  refine (Nat.mul_le_mul ((Nat.mul_le_mul_right _ w).trans a)
    (sieve_price_bound big dim deg room)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_add,show j+4 = j+3+1 by omega,pow_succ' t (j+3)]
  apply Nat.mul_le_mul_left
  have v := Nat.pow_le_pow_right tp (by omega : j ≤ j+3)
  exact (show t^(j+3)+t^j ≤ 2*t^(j+3) by omega).trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ t))

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Finset ℕ} {Q h : ℕ}

theorem filter_card (big : 6000001 ≤ t) (dp : 0 < finrank ℝ E)
    (dim : finrank ℝ E ≤ t^3000001) (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (room : 2+m ≤ j) (cap : j ≤ l) (hi : l ≤ 3000001) (angle : l < j+(i+i))
    (S : Finset I) (f : I → Rot E) (v : I → F) (unit : ∀ i ∈ S, ‖v i‖ = 1)
    (pos : ∀ j ∈ P, 0 < j) (top : ∀ j ∈ P, j ≤ Q) (lim : h ≤ finrank ℝ E)
    (deg : Q*finrank ℝ E*h*P.card ≤ finrank ℝ E*t^m)
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |⟪v x,v y⟫| ≤ invPower t (i+1) ∨
       ∃ q ∈ P, |angleFilter h q ((f x)⁻¹*f y)| ≤ invPower t (i+1)^(finrank ℝ E*t^j)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have a := filter_small big dp dim size le_rfl room cap angle
  have b := filter_code (fun x : S => f x) (fun x => v x)
    (fun x => unit x x.property) pos top lim deg
    (fun x y e => pair x x.property y y.property (fun l => e (Subtype.ext l))) a
  rw [Fintype.card_coe] at b
  exact b.trans (filter_price big dp dim size le_rfl room cap hi)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Parameters of the first, short interval and the rank of its exceptional subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t d e n j i k m l r M L H a : ℕ}

def arcLength (t : ℕ) : ℕ := 2^(t^493361)
def arcThreshold (t e : ℕ) := invPower t ((e-((Rotations.TightEnd.splitAt e)+10))/2)
theorem arcLength_pos (t : ℕ) : 0 < arcLength t := pow_pos (by decide) _

theorem arcLength_cast (t : ℕ) : (arcLength t:ℝ) = tower t 493361 := by
  rw [arcLength,tower,Nat.cast_pow,Nat.cast_ofNat]

theorem arcThreshold_pos (big : 6000001 ≤ t) (e : ℕ) : 0 < arcThreshold t e :=
  invPower_pos big _

theorem arcThreshold_small (big : 6000001 ≤ t) (lo : 2094995 ≤ e) :
    arcThreshold t e ≤ 1/100 :=
  (invPower_tiny big (by unfold Rotations.TightEnd.splitAt; split <;> omega : 1 ≤ (e-((Rotations.TightEnd.splitAt e)+10))/2)).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Apply the scalar concentration and the filter with the same dimension parameter. -/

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

structure ArcScale (t e d : ℕ) : Prop where
  lo : 2094995 ≤ e
  lower : t^e ≤ d
  upto : d ≤ t^(e+1)
  max : d ≤ t^3000001

def openingLength (t : ℕ) := t^489362
def openingPowers (t : ℕ) := t^489363
def openingTrace (t : ℕ) := invPower t 452516

def openDim (e : ℕ) := min 3000001 (max 2097149 (e+1))
def openIndex (e : ℕ) := min 311500 (max 1000 ((min e 3000001-2507500)/3))
def openPrice (e v : ℕ) := openIndex e + 2094599 - 2*v
def openGain (e v : ℕ) := 2*v + 5 - openIndex e
def openStart (e : ℕ) := 2*openIndex e+16

theorem openIndex_range (e : ℕ) : 1000 ≤ openIndex e ∧ openIndex e ≤ 311550 := by
  unfold openIndex
  omega

theorem openStart_range (e : ℕ) : openStart e ≤ 623116 ∧
    (2094995 ≤ e → ((Rotations.TightEnd.splitAt e)+10)+openStart e ≤ e) := by
  unfold openStart openIndex Rotations.TightEnd.splitAt
  split <;> omega

def startRadius (t : ℕ) := (tower t 39)⁻¹
def openingLimit (t : ℕ) := invPower t 1002

abbrev NoStart (t e : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) :=
  Early D J (arcThreshold t e) (invPower t (openIndex e+2))

abbrev SafePair (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) (V : Rot E) :=
  EarlyOrbit D J (arcLength t) (openingPowers t) V

abbrev SafeFamily (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E)
    (S : Finset I) (R : I → Rot E) :=
  EarlyFamily D J (arcLength t) (openingPowers t) S R

theorem two_openingLength (big : 6000001 ≤ t) :
    2*openingLength t ≤ openingPowers t := by
  rw [openingLength,openingPowers,pow_succ' t 489362]
  exact Nat.mul_le_mul_right _ (by omega)

theorem openingLength_pos (big : 6000001 ≤ t) : 0 < openingLength t :=
  pow_pos (by omega) _

theorem openingPowers_two (big : 6000001 ≤ t) : 2 ≤ openingPowers t := by
  have := openingLength_pos big
  exact (show 2 ≤ 2*openingLength t by omega).trans (two_openingLength big)

theorem ArcScale.large (scale : ArcScale t e d) (big : 6000001 ≤ t) : 1024 ≤ d := by
  have a := scale.lo
  exact (le_trans (by omega : 1024 ≤ t) (Nat.le_self_pow (by omega : e ≠ 0) _)).trans scale.lower

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A large trace either starts an interval of power cancellation or forces a resonance visible to one of the low-degree filters. -/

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
def RawOpening (t : ℕ) (J : E →L[ℝ] E) (W : Rot E) : Prop :=
  openingTrace t ≤ |tau (op W)| ∧
  ∀ i, 0 < i → i ≤ openingLength t → bias J (W^i) ≤ openingLimit t

omit [FiniteDimensional ℝ E] in
theorem SafePair.first (p : SafePair t D J V)
    (q : ℕ) (hq : q ≤ openingPowers t) : V^q ∈ D :=
  p.powers q (hq.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (arcLength_pos t))))

theorem SafePair.start_or_high (p : SafePair t D J V) (big : 6000001 ≤ t)
    (b : NoStart t e D J) (tr : openingTrace t ≤ |tau (op V)|) :
    RawOpening t J V ∨ ∃ q ∈ Icc 1 (openingPowers t), 1/100 < bias J (V^q) := by
  by_cases high : ∃ q ∈ Icc 1 (openingPowers t), 1/100 < bias J (V^q)
  · exact Or.inr high
  have low (q : ℕ) (a : 0 < q) (z : q ≤ openingPowers t) :
      bias J (V^q) ≤ 1/100 :=
    le_of_not_gt (fun bad => high ⟨q,mem_Icc.mpr ⟨a,z⟩,bad⟩)
  refine Or.inl ⟨tr,?_⟩
  intro i ip hi
  have u := two_openingLength big
  have v : i ≤ openingPowers t := by omega
  apply le_trans _ (invPower_mono big (show 1002 ≤ openIndex e+2 by have := openIndex_range e; omega))
  apply b.low (p.first i v) (low i ip v)
  rw [← pow_mul]
  exact low _ (by omega) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Geometric sums and powering estimates on the unit circle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {x y : ℂ} {H : ℕ}

theorem self (u : ‖x‖ = 1) : x*conj x = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,u,one_pow,Complex.ofReal_one]

theorem shift (u : ‖y‖ = 1) (x : ℂ) : ‖x*conj y - 1‖ = ‖x - y‖ := by
  calc
    _ = ‖(x-y)*conj y‖ := by rw [sub_mul,self u]
    _ = _ := by rw [norm_mul,Complex.norm_conj,u,mul_one]

theorem unit_mul (a : ‖x‖ = 1) (b : ‖y‖ = 1) : ‖x * conj y‖ = 1 := by
  rw [norm_mul,Complex.norm_conj,a,b,one_mul]

theorem powers_lip (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ n*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y^n*x) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) a).trans ih
    rw [← mul_sub,norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) b)

theorem sum_bound (a : ‖x‖ = 1) (H : ℕ) :
    ‖∑ i ∈ range H, x^i‖ * ‖x-1‖ ≤ 2 := by
  rw [← norm_mul,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,a,one_pow,norm_one]
  norm_num

theorem sum_lower (a : ‖x‖ = 1) (close : (H : ℝ)*‖x-1‖ ≤ 1/2) :
    (H : ℝ)/2 ≤ ‖∑ i ∈ range H, x^i‖ := by
  have h : ‖(∑ i ∈ range H, x^i) - ∑ _i ∈ range H, (1:ℂ)‖ ≤
      ∑ _i ∈ range H, (1:ℝ)/2 := by
    rw [← sum_sub_distrib]
    refine norm_sum_le_of_le _ ?_
    intro i hi
    have u := powers_lip a.le (norm_one (α := ℂ)).le i
    rw [one_pow] at u
    exact u.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (mem_range.mp hi).le) (norm_nonneg _)).trans close)
  rw [norm_sub_rev,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  have g := (norm_sub_norm_le _ _).trans h
  rw [Complex.norm_natCast] at g
  linarith only [g]

theorem invert_power (a : ‖x‖ = 1) (b : ‖y‖ = 1) (p : 0 < H)
    (close : (H : ℝ)*‖x-y‖ ≤ 1/2) : ‖x-y‖ ≤ 2*‖x^H-y^H‖ := by
  have t : (1:ℝ) ≤ H := by exact_mod_cast p
  let z := x * conj y
  have u : (H : ℝ)*‖z-1‖ ≤ 1/2 := by unfold z; rw [shift b]; exact close
  have e := mul_le_mul_of_nonneg_right (sum_lower (unit_mul a b) u) (norm_nonneg (z-1))
  rw [← norm_mul,geom_sum_mul] at e
  unfold z at e
  rw [shift b,mul_pow,← map_pow,shift (by rw [norm_pow,b,one_pow])] at e
  nlinarith only [e,t,norm_nonneg (x-y)]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Sum the squares of the entries of a Gram matrix in either order. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum

variable {I B₀ : Type}

def gramMass (S : Finset I) (T : Finset B₀) (f : I → B₀ → ℂ) :=
  ∑ i ∈ S, ∑ j ∈ S, ‖∑ k ∈ T, f i k * conj (f j k)‖^2

theorem gramComplex (S : Finset I) (T : Finset B₀) (f : I → B₀ → ℂ) :
    (gramMass S T f : ℂ) =
      ∑ p ∈ S ×ˢ S, ∑ q ∈ T ×ˢ T,
        (f p.1 q.1 * conj (f p.2 q.1)) * (conj (f p.1 q.2) * f p.2 q.2) := by
  simp only [gramMass,Complex.ofReal_sum,sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum]
  simp only [map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
  exact sum_comm

theorem gramSwap (S : Finset I) (T : Finset B₀) (f : I → B₀ → ℂ) :
    gramMass S T f = gramMass T S (fun k i => f i k) := by
  apply Complex.ofReal_injective
  rw [gramComplex,gramComplex,sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Choose a common orthonormal eigenbasis. Zero joint eigenspaces contribute no indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

theorem common_axes (a : X.toLinearMap.IsSymmetric) (b : Y.toLinearMap.IsSymmetric)
    (c : Commute X Y) :
    ∃ (d : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (r s : Fin (finrank ℝ E) → ℝ),
      Diagonal d X r ∧ Diagonal d Y s := by
  let V := fun i : ℝ × ℝ =>
    Module.End.eigenspace X.toLinearMap i.2 ⊓ Module.End.eigenspace Y.toLinearMap i.1
  have comm : Commute X.toLinearMap Y.toLinearMap := by
    ext x
    change (X*Y) x = (Y*X) x
    rw [c.eq]
  have h : DirectSum.IsInternal V := a.directSum_isInternal_of_commute b comm
  have o := a.orthogonalFamily_eigenspace_inf_eigenspace b
  let A := Σ i, Fin (finrank ℝ (V i))
  let e := fun i => stdOrthonormalBasis ℝ (V i)
  let w : Basis A ℝ E := h.collectedBasis (fun i => (e i).toBasis)
  let : Fintype A := FiniteDimensional.fintypeBasisIndex w
  have u : Orthonormal ℝ w := by
    exact h.collectedBasis_orthonormal o (fun i => by simp)
  let d := w.toOrthonormalBasis u
  let φ : A ≃ Fin (finrank ℝ E) := Fintype.equivFinOfCardEq (finrank_eq_card_basis w).symm
  have p (i : Fin (finrank ℝ E)) : d.reindex φ i ∈ V (φ.symm i).1 := by
    simp only [d,OrthonormalBasis.coe_reindex,Function.comp_apply]
    simp [w,h.collectedBasis_coe]
  refine ⟨d.reindex φ,fun i => (φ.symm i).1.2,fun i => (φ.symm i).1.1,
    ⟨a,fun i => Module.End.mem_eigenspace_iff.mp (p i).1⟩,
    ⟨b,fun i => Module.End.mem_eigenspace_iff.mp (p i).2⟩⟩

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! For a commuting complex structure the sine and cosine operators are commuting real symmetric maps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

def sine (J : E →L[ℝ] E) (V : Rot E) := J * (cosOp V - op V)

omit [FiniteDimensional ℝ E] in
theorem comm_inv (a : Commute J (op V)) : Commute J (op V⁻¹) := by
  have w : op V * op V⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have y : op V⁻¹ * op V = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  change J*op V⁻¹ = op V⁻¹*J
  calc
    _ = op V⁻¹*(op V*J)*op V⁻¹ := by rw [← mul_assoc,y,one_mul]
    _ = _ := by rw [← a.eq,mul_assoc,mul_assoc,w,mul_one]

omit [FiniteDimensional ℝ E] in
theorem comm_cos (a : Commute J (op V)) : Commute J (cosOp V) :=
  (a.add_right (comm_inv a)).smul_right _

omit [FiniteDimensional ℝ E] in
theorem comm_sine (a : Commute J (op V)) : Commute (cosOp V) (sine J V) :=
  (comm_cos a).symm.mul_right ((Commute.refl _).sub_right (comm_cos (Commute.refl _)).symm)

theorem sine_symm (j : Imaginary J) (a : Commute J (op V)) :
    (sine J V).toLinearMap.IsSymmetric := by
  have c : adjoint (cosOp V) = cosOp V := by
    rw [cosOp,map_smulₛₗ,map_add,counit,counit,starRingEnd_apply,star_trivial]
    change (2:ℝ)⁻¹ • (op V⁻¹+op V⁻¹⁻¹) = _
    rw [inv_inv,add_comm]
  have e : adjoint (sine J V) = sine J V := by
    have b : cosOp V - op V⁻¹ = -(cosOp V-op V) := by
      unfold cosOp
      module
    rw [sine,transpose_mul,map_sub,c,show adjoint (op V) = op V⁻¹ from counit V,j.skew,b,neg_mul_neg]
    exact ((comm_cos a).sub_right a).symm.eq
  intro x y
  change ⟪sine J V x,y⟫ = ⟪x,sine J V y⟫
  rw [← adjoint_inner_left,e]

theorem restore (j : Imaginary J) (V : Rot E) : cosOp V + J*sine J V = op V := by
  rw [sine,← mul_assoc,j.square,neg_one_mul]
  abel

theorem phase_axes (j : Imaginary J) (a : Commute J (op V)) :
    ∃ (d : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (w : Fin (finrank ℝ E) → ℂ),
      ∀ i, op V (d i) = scaleMatrix J (w i) (d i) := by
  obtain ⟨d,r,s,e,f⟩ := common_axes (cosOp_symm V) (sine_symm j a) (comm_sine a)
  refine ⟨d,fun i => ⟨r i,s i⟩,?_⟩
  intro i
  rw [← restore j V,add_apply,mul_apply_eq_comp,e.eval,f.eval,map_smul,scaleMatrix,add_apply,
    smul_apply,smul_apply,one_apply_eq_self]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Coordinates in a complex eigendirection and its orthogonal partner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

theorem orthogonal (j : Imaginary J) (x : E) : ⟪J x,x⟫ = 0 := by
  have h := adjoint_inner_left J x x
  rw [j.skew,neg_apply,inner_neg_left,real_inner_comm (J x)] at h
  linarith

theorem first_axis (j : Imaginary J) (u : ‖x‖ = 1) (z : ℂ) :
    ⟪scaleMatrix J z x,x⟫ = z.re := by
  rw [scaleMatrix,add_apply,smul_apply,smul_apply,one_apply_eq_self,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,orthogonal j,real_inner_self_eq_norm_sq,u]
  ring

theorem second_axis (j : Imaginary J) (u : ‖x‖ = 1) (z : ℂ) :
    ⟪scaleMatrix J z x,J x⟫ = z.im := by
  have d : ⟪J x,J x⟫ = 1 := by
    rw [← adjoint_inner_left]
    change ⟪(adjoint J*J) x,x⟫ = _
    rw [j.gram,one_apply_eq_self,real_inner_self_eq_norm_sq,u,one_pow]
  rw [scaleMatrix,add_apply,smul_apply,smul_apply,one_apply_eq_self,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,d,real_inner_comm (J x),orthogonal j]
  ring

theorem complex_unit (j : Imaginary J) (u : ‖x‖ = 1) (e : op V x = scaleMatrix J z x) :
    ‖z‖ = 1 := by
  have d : ⟪scaleMatrix J z x,scaleMatrix J z x⟫ = 1 := by
    rw [← e,real_inner_self_eq_norm_sq,op_apply,V.norm_map,u,one_pow]
  have h : scaleMatrix J z x = z.re • x + z.im • J x := by
    rw [scaleMatrix,add_apply,smul_apply,smul_apply,one_apply_eq_self]
  conv_lhs at d => rhs; rw [h]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    first_axis j u,second_axis j u] at d
  have e2 : ‖z‖^2 = 1 := by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,d]
  nlinarith only [e2,norm_nonneg z]

theorem complex_power (s : ScalarList J K) (nj : J ≠ 0) (a : Commute J (op V))
    (e : op V x = scaleMatrix J z x) (l : ℕ) :
    op (V^l) x = scaleMatrix J (z^l) x := by
  rw [map_pow,scale_nat s (fun h => (nj h).elim)]
  induction l with
  | zero => rw [pow_zero,pow_zero]
  | succ l ih =>
    rw [pow_succ',pow_succ,mul_apply_eq_comp,ih]
    change (op V * scaleMatrix J z ^ l) x = _
    rw [((scale_central a z).symm.pow_right l).eq,
      mul_apply_eq_comp,mul_apply_eq_comp,e]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Normalized geometric sums are bounded and Lipschitz. Products preserve the bounds with an additive loss in the Lipschitz constant. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {x y : ℂ} {L : ℕ} {C : Type}

def axis (L : ℕ) (x : ℂ) := (L:ℂ)⁻¹ * ∑ i ∈ range L, x^i

theorem axis_one (lp : 0 < L) : axis L 1 = 1 := by
  simp [axis,ne_of_gt lp]

theorem axis_bound (lp : 0 < L) (a : ‖x‖ = 1) : ‖axis L x‖ ≤ 1 := by
  rw [axis,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity)]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow,a]

theorem axis_small (lp : 0 < L) (a : ‖x‖ = 1) (d : 4 ≤ (L:ℝ)*‖x-1‖) :
    ‖axis L x‖ ≤ 1/2 := by
  have p : 0 < ‖x-1‖ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) d)
    (by positivity)
  rw [axis,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity)]
  apply le_of_mul_le_mul_right _ p
  linarith only [sum_bound a L,d]

theorem axis_lip (lp : 0 < L) (a : ‖x‖ = 1) (b : ‖y‖ = 1) :
    ‖axis L x - axis L y‖ ≤ L*‖x-y‖ := by
  rw [axis,axis,← mul_sub,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity),← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have e (i : ℕ) (h : i ∈ range L) : ‖x^i-y^i‖ ≤ L*‖x-y‖ :=
    (powers_lip a.le b.le i).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp h).le) (norm_nonneg _))
  exact (sum_le_sum e).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

theorem product_bound (f : C → ℂ) (a : ∀ i, ‖f i‖ ≤ 1) (s : Finset C) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => a i)

theorem product_lip (f g : C → ℂ) (a : ∀ i, ‖f i‖ ≤ 1) (b : ∀ i, ‖g i‖ ≤ 1)
    {d : ℝ} (h : ∀ i, ‖f i-g i‖ ≤ d) (s : Finset C) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ s.card*d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans
      (add_le_add ?_ ?_)
    · rw [← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (a i)).trans ih
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (product_bound _ b _)).trans (h i)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A long string of almost maximal moments forces all but a few phases into one short arc. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {x y : ℂ} {H : ℕ} {ε : ℝ}

def deficit (H : ℕ) (x y : ℂ) := ∑ j ∈ range H, (1 - ((x * conj y)^j).re)

theorem deficit_nonneg (a : ‖x‖ = 1) (b : ‖y‖ = 1) (H : ℕ) :
    0 ≤ deficit H x y := by
  apply sum_nonneg
  intro j _
  exact sub_nonneg.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    (by rw [norm_pow,unit_mul a b,one_pow])))

theorem deficit_far (a : ‖x‖ = 1) (b : ‖y‖ = 1) (pos : 0 < H) (h : 4/H < ‖x-y‖) :
    (H : ℝ)/2 ≤ deficit H x y := by
  have pp : (0:ℝ) < H := by positivity
  have r := (div_lt_iff₀ pp).mp h
  have n : 0 < ‖x-y‖ := lt_trans (by positivity) h
  have u := sum_bound (unit_mul a b) H
  rw [shift b] at u
  have v : ‖∑ j ∈ range H, (x*conj y)^j‖ ≤ H/2 := by
    apply le_of_mul_le_mul_right _ n
    linarith only [r,u]
  rw [deficit,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← Complex.re_sum]
  linarith only [(le_abs_self _).trans ((Complex.abs_re_le_norm _).trans v)]

theorem pair_deficit (f : B → ℂ) (u : ∀ i, ‖f i‖ = 1)
    (h : Fintype.card B - ‖∑ i, f i‖ ≤ Fintype.card B * ε^2) :
    (∑ i, ∑ j, (1 - (f i * conj (f j)).re)) ≤
      2 * (Fintype.card B : ℝ)^2 * ε^2 := by
  have a : (∑ i, ∑ j, (f i * conj (f j)).re) = ‖∑ i, f i‖^2 := by
    simp_rw [← Complex.re_sum]
    simp only [← mul_sum,← sum_mul,← map_sum,Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [sum_sub_distrib]
  rw [a,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have b := norm_sum_le (univ : Finset B) f
  simp [u] at b
  have c := mul_le_mul h (show (Fintype.card B : ℝ) + ‖∑ i, f i‖ ≤
    2*Fintype.card B by linarith only [b]) (by positivity) (by positivity)
  linarith only [c]

theorem total_deficit (z : B → ℂ) (u : ∀ i, ‖z i‖ = 1)
    (h : ∀ j < H, Fintype.card B - ‖∑ i, (z i)^j‖ ≤ Fintype.card B * ε^2) :
    ∑ i, ∑ l, deficit H (z i) (z l) ≤
      H * (2 * (Fintype.card B : ℝ)^2 * ε^2) := by
  have g := sum_le_sum (s := range H) (fun j hj => pair_deficit (fun i => (z i)^j)
    (by intro i; rw [norm_pow,u,one_pow]) (h j (mem_range.mp hj)))
  rw [sum_const,card_range,nsmul_eq_mul] at g
  simp only [deficit,mul_pow,← map_pow]
  simp_rw [show ∀ i, (∑ l, ∑ j ∈ range H, (1 - ((z i)^j * conj ((z l)^j)).re)) =
    ∑ j ∈ range H, ∑ l, (1 - ((z i)^j * conj ((z l)^j)).re) from fun _ => sum_comm]
  rw [sum_comm]
  exact g

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
