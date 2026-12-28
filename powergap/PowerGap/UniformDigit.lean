/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.DivisorScale
public import PowerGap.GridJetEnd
public import PowerGap.FrontThirtySecondTwirlEnd
public import PowerGap.GridJetSeamBox
public import Mathlib.Algebra.MvPolynomial.Rename
public import PowerGap.GridJetTopRound
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import PowerGap.GridJetSeamBounds
public import Mathlib.Algebra.BigOperators.Intervals
public import PowerGap.GridJetTopUnif
public import PowerGap.GridJetSeriesFlat
public import PowerGap.GridJetAsk
public import PowerGap.GridJetNorm
public import PowerGap.GridJetAxis
public import PowerGap.GridJetReal
public import PowerGap.GridJetPack

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

variable {r i a m l t : ℕ}

def period (r a : ℕ) := r / Nat.gcd r a

theorem period_dvd (r a : ℕ) : period r a ∣ r :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem period_pos (rp : 0 < r) (a : ℕ) : 0 < period r a :=
  Nat.pos_of_dvd_of_pos (period_dvd r a) rp

theorem period_test (rp : 0 < r) : period r a ∣ i ↔ r ∣ a*i := by
  rw [period,Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_left _ rp)]
  refine ⟨fun u => u.trans (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_refl i)),fun u => ?_⟩
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (dvd_mul_right r i) u

theorem period_mul (rp : 0 < r) (a i : ℕ) :
    period r (a*i) = period (period r a) i := by
  have h (m : ℕ) : period r (a*i) ∣ m ↔ period (period r a) i ∣ m := by
    rw [period_test rp, period_test (period_pos rp a), period_test rp, mul_assoc]
  exact Nat.dvd_antisymm ((h _).mpr (dvd_refl _)) ((h _).mp (dvd_refl _))

theorem period_large (ip : 0 < i) (ir : i < r) (nh : 2*i ≠ r) :
    2 < period r i := by
  have rp : 0 < r := by omega
  have one : period r i ≠ 1 := by
    intro e
    have dv : r ∣ i * 1 := (period_test rp).mp (by rw [e])
    rw [mul_one] at dv
    exact ir.not_ge (Nat.le_of_dvd ip dv)
  have two : period r i ≠ 2 := by
    intro e
    have dv : r ∣ i * 2 := (period_test rp).mp (by rw [e])
    obtain ⟨b,h⟩ := dv
    have small : b < 2 := (mul_lt_mul_iff_right₀ rp).mp (by omega)
    interval_cases b <;> omega
  have := period_pos rp i
  omega

theorem period_fiber (lr : l < r) (m : ℕ) :
    #{i ∈ range l | period r (i+1) = m} ≤ min m l := by
  refine le_min ?_ ((card_filter_le _ _).trans (card_range _).le)
  let S := {i ∈ range l | period r (i+1) = m}
  have rp : 0 < r := by omega
  have info (i : ℕ) (hi : i ∈ S) : i+1 < r ∧ 0 < m ∧ r ∣ (i+1)*m := by
    obtain ⟨h,e⟩ := mem_filter.mp hi
    have := mem_range.mp h
    exact ⟨by omega,e ▸ period_pos rp (i+1),(period_test rp).mp (dvd_of_eq e)⟩
  refine le_trans ?_ (card_range m).le
  apply card_le_card_of_injOn (fun i => ((i+1)*m)/r)
  · intro i hi
    obtain ⟨h,p,_⟩ := info i hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul rp).mpr (by
      rw [mul_comm m r]; exact Nat.mul_lt_mul_of_pos_right h p))
  intro i hi j hj e
  have x := congrArg (fun a : ℕ => a*r) e
  change ((i+1)*m/r)*r = ((j+1)*m/r)*r at x
  rw [Nat.div_mul_cancel (info i hi).2.2,Nat.div_mul_cancel (info j hj).2.2] at x
  exact Nat.succ.inj ((mul_right_cancel₀ (info i hi).2.1.ne') x)

open BGT.Gap.Power.Rotations.Sketch BGT.Gap.Power.Rotations.Sketch.Spectrum
set_option exponentiation.threshold 48000000

theorem period_count (base : divisorBase ≤ t) (rp : 0 < r) (hi : r ≤ t^19710000) :
    r.divisors.card ≤ t^5000 := by
  have big := divisorBase_start.trans base
  have x : 2^primeCutoff ≤ t :=
    (Nat.le_add_left _ 6000001).trans (divisorBase_eq.ge.trans base)
  have c : 2^(48840*primeCutoff) ≤ t^48840 := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left x _
  apply le_of_pow_le_pow_left₀ (by decide : (4070:ℕ) ≠ 0) (Nat.zero_le _)
  refine (divisor_degree rp.ne').trans ((Nat.mul_le_mul c hi).trans ?_)
  rw [←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

variable {r l t : ℕ}

/-- Each divisor m of r accounts for at most min m l powers of period m. -/
theorem weighted_sum (lr : l < r) {g : ℕ → ℝ} {B : ℝ}
    (bp : 0 ≤ B) (gp : ∀ i < l, 0 ≤ g i)
    (bd : ∀ i < l, (min (period r (i+1)) l : ℕ) * g i ≤ B) :
    ∑ i ∈ range l, g i ≤ (r.divisors.card:ℝ)*B := by
  have rp : 0 < r := by omega
  have maps : ∀ i ∈ range l, period r (i+1) ∈ r.divisors :=
    fun i _ => Nat.mem_divisors.mpr ⟨period_dvd r _,rp.ne'⟩
  rw [← sum_fiberwise_of_maps_to maps g]
  refine le_trans (b:=∑ _ ∈ r.divisors, B) (sum_le_sum ?_) (by rw [sum_const,nsmul_eq_mul])
  intro m _
  let S := {i ∈ range l | period r (i+1) = m}
  change ∑ i ∈ S, g i ≤ B
  by_cases h : S = ∅
  · rwa [h,sum_empty]
  have sp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  apply le_of_mul_le_mul_left _ sp
  rw [mul_sum]
  refine le_trans (b:=∑ _ ∈ S, B) (sum_le_sum ?_) (by rw [sum_const,nsmul_eq_mul])
  intro i hi
  obtain ⟨a,e⟩ := mem_filter.mp hi
  have u := mem_range.mp a
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (gp i u)) (bd i u)
  rw [e]
  exact_mod_cast period_fiber lr m

open BGT.Gap.Power.Rotations.Sketch
set_option exponentiation.threshold 48000000

theorem divisor_sum (base : divisorBase ≤ t) (hi : r ≤ t^19710000)
    (lr : l < r) {g : ℕ → ℝ} {B : ℝ}
    (bp : 0 ≤ B) (gp : ∀ i < l, 0 ≤ g i)
    (bd : ∀ i < l, (min (period r (i+1)) l : ℕ) * g i ≤ B) :
    ∑ i ∈ range l, g i ≤ (t:ℝ)^5000 * B :=
  (weighted_sum lr bp gp bd).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast period_count base (by omega : 0 < r) hi) bp)

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open BGT.Gap.Power.Rotations.Sketch
set_option exponentiation.threshold 88000000
set_option maxRecDepth 3200
set_option maxHeartbeats 700000
variable {t r a j m : ℕ} {f : ℕ → ℝ}

/-- Both trace components may be included by taking the larger absolute value. -/
structure Profile (t r : ℕ) (f : ℕ → ℝ) : Prop where
  base : divisorBase ≤ t
  pos : 0 < r
  hi : r ≤ t^19710000
  unit : ∀ a, 0 ≤ f a ∧ f a ≤ 1
  rough : ∀ a ≤ t^59130000, 2 < period r a → (t:ℝ)^7300000 * f a ≤ 1
  fine : ∀ a ≤ t^39420000, ∀ j : ℕ, 7068880 ≤ j → j ≤ 19710000 → t^j < period r a →
    (∑ i ∈ range (t^j), f (a*(i+1))^2) ≤ (t:ℝ)^8505 →
    (t:ℝ)^(max 10875200 (j+100000)) * f a ≤ 1

theorem Profile.big (P : Profile t r f) : 6000001 ≤ t := divisorBase_start.trans P.base

theorem Profile.two (P : Profile t r f) : (2:ℝ) ≤ t :=
  by exact_mod_cast (show 2 ≤ t from le_trans (by decide) P.big)

theorem Profile.one (P : Profile t r f) : (1:ℝ) ≤ t :=
  le_trans (by norm_num) P.two

theorem Profile.small_order (P : Profile t r f) (a : ℕ) (sm : m ≤ 2) :
    (m:ℝ) * f a ^ 2 ≤ 2 := by
  have sq := pow_le_one₀ (P.unit a).1 (P.unit a).2 (n:=2)
  have w : (m:ℝ) ≤ 2 := by exact_mod_cast sm
  exact (mul_le_of_le_one_right (Nat.cast_nonneg m) sq).trans w

theorem Profile.large_order (P : Profile t r f) (a : ℕ) (sm : m ≤ t^(2*j))
    (h : (t:ℝ)^j * f a ≤ 1) : (m:ℝ) * f a ^ 2 ≤ 2 := by
  have s : (m:ℝ) ≤ (t:ℝ)^(2*j) := by exact_mod_cast sm
  have sq := pow_le_one₀ (mul_nonneg (by positivity) (P.unit a).1) h (n:=2)
  refine le_trans (mul_le_mul_of_nonneg_right s (sq_nonneg _)) ?_
  rw [mul_comm 2 j,pow_mul,←mul_pow]
  exact sq.trans (by norm_num)

theorem Profile.energy (P : Profile t r f) (h : t^j < period r a)
    (e : ∀ i < t^j,
      (min (period r (a*(i+1))) (t^j) : ℕ) * f (a*(i+1))^2 ≤ 2) :
    ∑ i ∈ range (t^j), f (a*(i+1))^2 ≤ (t:ℝ)^8505 := by
  have high := (Nat.le_of_dvd P.pos (period_dvd r a)).trans P.hi
  refine (divisor_sum P.base high h (by norm_num : (0:ℝ) ≤ 2)
    (fun i _ => sq_nonneg (f (a*(i+1)))) ?_).trans ?_
  · intro i hi
    rw [← period_mul P.pos]
    exact e i hi
  · calc
      _ ≤ (t:ℝ)^5000 * t := mul_le_mul_of_nonneg_left P.two (by positivity)
      _ = (t:ℝ)^(5000+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ P.one (by decide)


end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open BGT.Gap.Power.Rotations.Sketch
set_option exponentiation.threshold 88000000
set_option maxRecDepth 3200
set_option maxHeartbeats 700000
variable {t r a j m : ℕ} {f : ℕ → ℝ}

theorem Profile.initial (P : Profile t r f) (u : a ≤ t^39420000)
    (h : t^7068880 < period r a) : (t:ℝ)^10875200 * f a ≤ 1 := by
  have tp : 0 < t := lt_of_lt_of_le (by decide) P.big
  refine P.fine a u 7068880 le_rfl (by decide) h (P.energy h ?_)
  intro i hi
  let x := a*(i+1)
  by_cases s : period r x ≤ 2
  · exact P.small_order x ((min_le_left _ _).trans s)
  have xb : x ≤ t^59130000 := by
    refine (Nat.mul_le_mul u hi).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  exact P.large_order x ((min_le_right _ _).trans
    (Nat.pow_le_pow_right tp (by decide))) (P.rough x xb (by omega))

theorem Profile.advance (P : Profile t r f) (u : a ≤ t^19710000)
    (jl : 7068880 ≤ j) (jh : j ≤ 19710000)
    (h : t^j < period r a) : (t:ℝ)^(j+100000) * f a ≤ 1 := by
  have tp : 0 < t := lt_of_lt_of_le (by decide) P.big
  have au := u.trans (Nat.pow_le_pow_right tp (by decide : 19710000 ≤ 39420000))
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.one (le_max_right _ _))
    (P.unit a).1) (P.fine a au j jl jh h (P.energy h ?_))
  intro i hi
  let x := a*(i+1)
  have xb : x ≤ t^39420000 := by
    refine (Nat.mul_le_mul u hi).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right tp (by omega)
  by_cases s : period r x ≤ 2
  · exact P.small_order x ((min_le_left _ _).trans s)
  by_cases l : period r x ≤ t^7068880
  · have b := xb.trans (Nat.pow_le_pow_right tp (by decide : 39420000 ≤ 59130000))
    exact P.large_order x (((min_le_left _ _).trans l).trans
      (Nat.pow_le_pow_right tp (by decide))) (P.rough x b (by omega))
  exact P.large_order x ((min_le_right _ _).trans
    (Nat.pow_le_pow_right tp (by omega))) (P.initial xb (lt_of_not_ge l))

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open BGT.Gap.Power.Rotations.Sketch
set_option exponentiation.threshold 88000000
set_option maxRecDepth 3200
set_option maxHeartbeats 700000
variable {t r a j m : ℕ} {f : ℕ → ℝ}

theorem choose_window (tp : 0 < t) (lo : t^7068880 < m) (hi : m ≤ t^19710000) :
    ∃ j : ℕ, 7068880 ≤ j ∧ j ≤ 19710000 ∧ t^j < m ∧ m ≤ t^(j+1) := by
  have ex : ∃ k : ℕ, m ≤ t^k := ⟨_,hi⟩
  have least := Nat.find_spec ex
  have upper := Nat.find_min' ex hi
  have lower : 7068880 < Nat.find ex := by
    by_contra! he
    exact lo.not_ge (least.trans (Nat.pow_le_pow_right tp he))
  let j := Nat.find ex - 1
  refine ⟨j,by unfold j;omega,by unfold j;omega,?_,?_⟩
  · exact lt_of_not_ge (Nat.find_min ex (by unfold j;omega))
  rwa [show j+1 = Nat.find ex by unfold j;omega]

theorem Profile.damping (P : Profile t r f) (u : a ≤ t^19710000)
    (h : 2 < period r a) : (t:ℝ)^99999 * ((period r a : ℝ)*f a) ≤ 1 := by
  have tp : 0 < t := lt_of_lt_of_le (by decide) P.big
  rw [←mul_assoc]
  by_cases s : period r a ≤ t^7068880
  · have sm : (period r a : ℝ) ≤ (t:ℝ)^7068880 := by exact_mod_cast s
    have b := u.trans (Nat.pow_le_pow_right tp (by decide : 19710000 ≤ 59130000))
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (P.unit a).1) (P.rough a b h)
    refine (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ (t:ℝ)^99999)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ P.one (by decide)
  obtain ⟨i,il,ih,l,m⟩ := choose_window tp (lt_of_not_ge s)
    ((Nat.le_of_dvd P.pos (period_dvd _ _)).trans P.hi)
  have sm : (period r a : ℝ) ≤ (t:ℝ)^(i+1) := by exact_mod_cast m
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (P.unit a).1) (P.advance u il ih l)
  refine (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ (t:ℝ)^99999)).trans ?_
  rw [←pow_add,show 99999+(i+1) = i+100000 by omega]

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open BGT.Gap.Power.Rotations.Sketch
set_option exponentiation.threshold 88000000
set_option maxRecDepth 3200
set_option maxHeartbeats 700000
variable {t r a j m : ℕ} {f : ℕ → ℝ}

/-- The sum required by the digit test, apart from the possible half turn. -/
theorem Profile.absolute (P : Profile t r f) :
    (t:ℝ)^94999 * (∑ i ∈ range (r-1), if 2*(i+1) = r then 0 else f (i+1)) ≤ 1 := by
  have rp := P.pos
  let g := fun i : ℕ => if 2*(i+1) = r then 0 else f (i+1)
  have gp (i : ℕ) (_ : i < r-1) : 0 ≤ g i := by
    unfold g
    split
    · exact le_rfl
    · exact (P.unit _).1
  have tp : 0 < t := lt_of_lt_of_le (by decide) P.big
  have x : 0 < (t:ℝ)^99999 := pow_pos (by exact_mod_cast tp) _
  have b (i : ℕ) (hi : i < r-1) :
      (min (period r (i+1)) (r-1) : ℕ) * g i ≤ ((t:ℝ)^99999)⁻¹ := by
    unfold g
    split
    · rw [mul_zero];exact (inv_pos.mpr x).le
    next ne =>
      rw [← one_div,le_div_iff₀' x]
      have v : i+1 < r := by omega
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ?_ (P.unit _).1) x.le)
        (P.damping (v.le.trans P.hi) (period_large (by omega) v ne))
      exact_mod_cast min_le_left (period r (i+1)) (r-1)
  have est := divisor_sum P.base P.hi (by omega : r-1 < r) (inv_pos.mpr x).le gp b
  refine (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ (t:ℝ)^94999)).trans ?_
  rw [←mul_assoc,←pow_add,show 94999+5000 = (99999:ℕ) by decide,mul_inv_cancel₀ x.ne']

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open BGT.Gap.Power.Rotations.Sketch
set_option exponentiation.threshold 88000000
set_option maxRecDepth 3200
set_option maxHeartbeats 700000
variable {t r a j m : ℕ} {f : ℕ → ℝ}
/-- Reinsert the possible half turn, using only a constant bound there. -/
theorem Profile.total (P : Profile t r f)
    (half : ∀ i, 0 < i → 2*i = r → f i ≤ 1/50) :
    (∑ i ∈ range (r-1), f (i+1)) ≤ 1/40 := by
  let g := fun i : ℕ => if 2*(i+1) = r then (0:ℝ) else f (i+1)
  let q := fun i : ℕ => if i = r/2-1 then (1:ℝ)/50 else 0
  have b : (200:ℝ) ≤ (t:ℝ)^94999 := by
    exact_mod_cast ((by have := P.big; omega : 200 ≤ t).trans (Nat.le_self_pow (by decide) t))
  have pos : 0 ≤ ∑ i ∈ range (r-1), g i :=
    sum_nonneg (fun i _ => by unfold g;split; exact le_rfl;exact (P.unit _).1)
  have a : (200:ℝ) * (∑ i ∈ range (r-1), g i) ≤ 1 :=
    (mul_le_mul_of_nonneg_right b pos).trans P.absolute
  have d : (∑ i ∈ range (r-1), q i) ≤ 1/50 := by
    simp only [q,sum_ite_eq']
    split <;> norm_num
  refine le_trans (b:=∑ i ∈ range (r-1), (g i + q i)) (sum_le_sum ?_) ?_
  · intro i _
    by_cases e : 2*(i+1) = r
    · have h : i = r/2-1 := by omega
      simp only [g,q,ite_eq_left e,ite_eq_left h,zero_add]
      exact half _ (by omega) e
    have z : 0 ≤ q i := by unfold q;split <;> norm_num
    simp only [g,ite_eq_right e]
    exact le_add_of_nonneg_right z
  rw [sum_add_distrib]
  linarith only [a,d]

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 4000000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front
set_option exponentiation.threshold 4000000000


open Growth.DigitTest ContinuousLinearMap
variable {V : Rot E} {B : ℕ} {ρ : ℝ}

/-- The larger of the two projected moments. -/
def component (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E) (j : ℕ) : ℝ :=
  max |tau (P.starProjection*op (V^j))| |tau (J*P.starProjection*op (V^j))|

omit [Nontrivial E] in
theorem digit_norm (s : ScalarList J K) : ‖J‖ ≤ 1 := by
  rcases s with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
  · rw [a,norm_zero];exact zero_le_one
  · exact a.norm
  · exact a.norm

omit [Nontrivial E] in
theorem component_unit (s : ScalarList J K) (P : Submodule ℝ E) (V : Rot E) (j : ℕ) :
    0 ≤ component P J V j ∧ component P J V j ≤ 1 := by
  have a := P.starProjection_norm_le
  have b := digit_norm s
  have c := norm_op (V^j)
  have g : ‖J*P.starProjection‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) b).trans a)
  exact ⟨(abs_nonneg _).trans (le_max_left _ _),
    max_le ((tau_bound _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) a).trans c)))
      ((tau_bound _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) g).trans c)))⟩

theorem digit_corner (big : 120000000 ≤ t)
    (rk : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (c : ‖X‖ ≤ 1) (a : |tau X| ≤ 1/100) :
    |tau (X*P.starProjection)| ≤ 1/50 := by
  have tp : 0 < t := by omega
  have large : (100:ℝ) ≤ (t:ℝ)^70000 := by
    exact_mod_cast ((show 100 ≤ t by omega).trans (Nat.le_self_pow (by decide) t))
  have q : ((t:ℝ)^70000)⁻¹ ≤ 1/100 := by
    rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) large
  have v := (ThirtySecond.corner_error rk tp X).trans
    ((mul_le_of_le_one_right (by positivity) c).trans q)
  have h : tau (X*P.starProjection) = tau X - tau (X*Pᗮ.starProjection) := by
    rw [ThirtySecond.axis_orthogonal_op,mul_sub,mul_one,map_sub,sub_sub_cancel]
  rw [h]
  exact (abs_sub _ _).trans ((add_le_add a v).trans (by norm_num))

theorem component_half (s : ScalarList J K) (big : 120000000 ≤ t)
    (rk : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (h : bias J (V^j) ≤ 1/100) :
    component P J V j ≤ 1/50 := by
  apply max_le
  · rw [tau_comm]
    exact digit_corner big rk (norm_op _) ((Complex.abs_re_le_norm _).trans h)
  have b := (Complex.abs_im_le_norm _).trans h
  rw [ctau_im,(field_skew s).1,neg_mul,map_neg,abs_neg,tau_comm] at b
  rw [tau_comm,← mul_assoc]
  exact digit_corner big rk ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (digit_norm s)).trans (norm_op _))) b

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam
set_option maxHeartbeats 680000
variable {σ κ ι : Type*}
local notation "Poly" => MvPolynomial σ ℂ

theorem mass_rename (x : Poly) (v : σ → κ) :
    mass (rename v x) ≤ mass x := by
  calc
    _ = mass (∑ u ∈ x.support, rename v (monomial u (x.coeff u))) :=
      congrArg mass (by rw [← map_sum,← MvPolynomial.as_sum])
    _ ≤ ∑ u ∈ x.support, mass (rename v (monomial u (x.coeff u))) := mass_sum _ _
    _ = _ := by simp only [rename_monomial,mass_monomial];rfl

theorem flat_control (x : Poly) (j : ℕ) :
    mass (flat j x) ≤ (mass x + mass (1-x))^(2*j+1) := by
  have cost (n r : ℕ) : mass (basis n x r) ≤
      (mass x)^r * (mass (1-x))^(n-r) * n.choose r := by
    unfold basis
    apply (mass_mul _ _).trans
    rw [mass_nat]
    refine mul_le_mul_of_nonneg_right ((mass_mul _ _).trans ?_) (by positivity)
    exact mul_le_mul (mass_pow _ _) (mass_pow _ _) (mass_nonneg _) (pow_nonneg (mass_nonneg _) _)
  calc
    _ ≤ ∑ r ∈ range (j+1), mass (basis (2*j+1) x r) := mass_sum _ _
    _ ≤ ∑ r ∈ range (2*j+1+1), mass (basis (2*j+1) x r) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => mass_nonneg _)
    _ ≤ _ := by rw [add_pow];exact sum_le_sum fun r _ => cost _ _

theorem flat_five (x : Poly) (h : mass x ≤ 2) (j : ℕ) :
    mass (flat j x) ≤ (5:ℝ)^(2*j+1) := by
  have c := mass_sub 1 x
  rw [mass_one] at c
  exact (flat_control x j).trans (pow_le_pow_left₀
    (add_nonneg (mass_nonneg _) (mass_nonneg _)) (by linarith only [h,c]) _)

theorem piece_five (x : Poly) (h : mass x ≤ 2) (j : ℕ) :
    mass (piece j x) ≤ 2*(5:ℝ)^(2*j+1) := by
  cases j with
  | zero =>
    apply (flat_five x h 0).trans
    norm_num
  | succ j =>
    rw [piece, two_mul]
    apply (mass_sub _ _).trans
    exact add_le_add (flat_five _ h _) ((flat_five _ h _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))

variable [Fintype ι] {J : ℕ}

theorem layer_five (b : ι → Poly) (hb : ∀ i, mass (b i) ≤ 2) (a : ℂ)
    (ha : ‖a‖ ≤ 1) (j : ℕ) :
    mass (layer b (C a) j) ≤ (1+2*(Fintype.card ι:ℝ))*5^(2*j+1) := by
  have cnt : mass (∑ i, piece j (b i)) ≤ (Fintype.card ι:ℝ)*(2*5^(2*j+1)) := by
    apply (mass_sum _ _).trans
    apply (sum_le_sum (s := univ) (fun i _ => piece_five (b i) (hb i) j)).trans
    simp
  unfold layer
  apply (mass_sub _ _).trans
  rw [add_mul,one_mul,mul_assoc, mul_left_comm (2:ℝ)]
  apply add_le_add
  · have pp : (1:ℝ) ≤ 5^(2*j+1) := one_le_pow₀ (by norm_num)
    split
    · exact mass_one.le.trans pp
    · exact mass_zero.le.trans (zero_le_one.trans pp)
  · apply (mass_mul _ _).trans
    rw [mass_C]
    exact (mul_le_of_le_one_left (mass_nonneg _) ha).trans cnt

theorem term_five {f : Fin J → Fin (J+1)} (h : f ∈ kept (Fin J) J)
    (b : ι → Poly) (hb : ∀ i, mass (b i) ≤ 2) :
    mass (term b f) ≤ (1+2*(Fintype.card ι:ℝ))^J * 5^(3*J) := by
  unfold term recip
  refine (mass_prod _ _).trans (le_trans (b := ∏ a, (1+2*(Fintype.card ι:ℝ))*5^(2*(f a).val+1)) ?_ ?_)
  · exact compare_prod (fun _ _ => mass_nonneg _) (fun a _ => layer_five b hb _ (small_recip a.val) _)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (allowance h)) (by positivity)


def gatePrice (k J : ℕ) : ℝ :=
  ((J:ℝ)+1)^J * ((1+2*(k:ℝ))^J * 5^(3*J))

theorem gate_five (J : ℕ) (b : ι → Poly) (hb : ∀ i, mass (b i) ≤ 2) :
    mass (gate b J) ≤ gatePrice (Fintype.card ι) J := by
  let W := (1+2*(Fintype.card ι:ℝ))^J * 5^(3*J)
  change mass (∑ f ∈ kept (Fin J) J, term b f) ≤ ((J:ℝ)+1)^J * W
  refine (mass_sum _ _).trans ((sum_le_sum (g := fun _ => W) (fun f h => term_five h b hb)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold W; positivity)
  exact_mod_cast menu J

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam
set_option maxHeartbeats 650000
variable {r m j h k B s : ℕ} {w ζ : ℂ} {z : Fin m → ℂ}
local notation "ListPoly" => MvPolynomial (Fin m) ℂ

def occ (z : Fin m → ℂ) (w : ℂ) := univ.filter (fun i => z i = w)

def misses (z : Fin m → ℂ) (w : ℂ) (i : Fin m) :=
  univ.filter (fun j => (j < i ∧ z j = w) ∨ (j = i ∧ z j ≠ w))

def seek (r : ℕ) (w : ℂ) (i j : Fin m) : ListPoly :=
  let a := box r (variableRatio (fun _ => w) j)
  if j < i then 1-a else if j = i then a else 1

theorem seek_degree (r : ℕ) (w : ℂ) (i j : Fin m) :
    (seek r w i j).totalDegree ≤ r := by
  have a := box_degree r (ratio_degree (fun _ => w) j)
  unfold seek
  dsimp only
  split
  · exact (degree_sub _ _).trans (max_le (by simp) a)
  split
  · exact a
  · simp

theorem seek_mass (rp : 0 < r) (hw : w^r = 1) (i j : Fin m) :
    mass (seek r w i j) ≤ 2 := by
  have u := Complex.norm_eq_one_of_pow_eq_one hw rp.ne'
  have a := box_mass rp (ratio_mass (w:=fun _ => w) (i:=j) u)
  unfold seek
  dsimp only
  split
  · exact complement _ a
  split
  · exact a.trans (by norm_num)
  · rw [mass_one];norm_num

theorem seek_eval (rp : 0 < r) (hw : w^r = 1) (hz : ∀ j, z j^r = 1)
    (i j : Fin m) :
    eval z (seek r w i j) = if j ∈ misses z w i then 0 else 1 := by
  have nw : w ≠ 0 := norm_ne_zero_iff.mp (by
    rw [Complex.norm_eq_one_of_pow_eq_one hw rp.ne'];norm_num)
  have val : eval z (box r (variableRatio (fun _ => w) j)) =
      if z j = w then 1 else 0 := by
    split
    next e => exact box_one rp (by rw [ratio_eval,e];exact div_self nw)
    next e =>
      apply box_zero
      · rw [ratio_eval]
        exact mt (div_eq_one_iff_eq nw).mp e
      rw [ratio_eval,div_pow,hz,hw,div_one]
  by_cases lt : j < i
  · have ne := lt.ne
    by_cases e : z j = w <;> simp [seek,misses,lt,ne,val,e]
  by_cases eq : j = i
  · subst j
    by_cases e : z i = w <;> simp [seek,misses,val,e]
  simp [seek,misses,lt,eq]

theorem misses_le (i : Fin m) :
    (misses z w i).card ≤ (occ z w).card+1 := by
  have sub : misses z w i ⊆ insert i (occ z w) := by
    intro j hj
    rcases (mem_filter.mp hj).2 with x|x
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,x.2⟩)
    · exact mem_insert.mpr (Or.inl x.1)
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem first (ne : (occ z w).Nonempty) :
    ∃ i : Fin m, ∀ j, (misses z w j).card = 0 ↔ j = i := by
  let i := (occ z w).min' ne
  have hi : i ∈ occ z w := min'_mem _ _
  have vi := (mem_filter.mp hi).2
  have small (j) (e : z j = w) : i ≤ j :=
    min'_le (occ z w) j (mem_filter.mpr ⟨mem_univ _,e⟩)
  refine ⟨i,fun j => ⟨fun h => ?_,fun e => ?_⟩⟩
  · have none := card_eq_zero.mp h
    have a : z j = w := by
      by_contra bad
      have f : j ∈ misses z w j := mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,bad⟩⟩
      rw [none] at f
      exact notMem_empty _ f
    apply le_antisymm _ (small j a)
    by_contra! lt
    have f : i ∈ misses z w j := mem_filter.mpr ⟨mem_univ _,Or.inl ⟨lt,vi⟩⟩
    rw [none] at f
    exact notMem_empty _ f
  subst j
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro j h
  rcases (mem_filter.mp h).2 with x|x
  · exact x.1.not_ge (small j x.2)
  · exact x.2 (x.1.symm ▸ vi)

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam
set_option maxHeartbeats 650000
variable {r m j h k B s : ℕ} {w ζ : ℂ} {z : Fin m → ℂ}
local notation "ListPoly" => MvPolynomial (Fin m) ℂ

def cap (r m h : ℕ) := 4*m/r+1+h

def pick (r h : ℕ) (w : ℂ) (i : Fin m) :=
  gate (seek r w i) (cap r m h)

theorem pick_mass (rp : 0 < r) (hw : w^r = 1) (i : Fin m) :
    mass (pick r h w i) ≤ gatePrice m (cap r m h) := by
  simpa only [pick,Fintype.card_fin] using gate_five (cap r m h) (seek r w i) (seek_mass rp hw i)

theorem pick_degree (r h : ℕ) (w : ℂ) (i : Fin m) :
    (pick r h w i).totalDegree ≤ 3*cap r m h*r :=
  gate_degree _ _ (seek_degree r w i)

theorem pick_jet (rp : 0 < r) (hw : w^r = 1) (hz : ∀ i, z i ^ r = 1)
    (few : (occ z w).card ≤ 4*m/r) (i : Fin m) :
    pick r h w i - (if (misses z w i).card = 0 then 1 else 0) ∈ (atPoint z)^(h+1) := by
  have hle : h+1 ≤ cap r m h + 1 := by unfold cap;omega
  have e := (misses_le (z:=z) (w:=w) i).trans (by unfold cap;omega : (occ z w).card+1 ≤ cap r m h)
  apply Ideal.pow_le_pow_right hle
  refine gate_jet ?_ ?_ e
  · intro j hj
    rw [seek_eval rp hw hz, ite_eq_left hj]
  intro j hj
  rw [seek_eval rp hw hz, ite_eq_right hj]

structure Full (r : ℕ) (z : Fin m → ℂ) : Prop where
  roots : ∀ i, z i ^ r = 1
  hits : ∀ w : ℂ, w^r = 1 → (occ z w).Nonempty
  thin : ∀ w : ℂ, w^r = 1 → (occ z w).card ≤ 4*m/r

theorem Full.winner (a : Full r z) (rp : 0 < r) (hw : w^r = 1) (h : ℕ) :
    ∃ i, z i = w ∧ ∀ j : Fin m, pick r h w j - (if j = i then 1 else 0) ∈ (atPoint z)^(h+1) := by
  obtain ⟨i,eq⟩ := first (a.hits w hw)
  refine ⟨i,?_,fun j => ?_⟩
  · by_contra ne
    have u : i ∈ misses z w i := mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,ne⟩⟩
    rw [card_eq_zero.mp ((eq i).mpr rfl)] at u
    exact notMem_empty _ u
  simpa only [eq j] using pick_jet (h:=h) rp hw a.roots (a.thin w hw) j

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam
set_option maxHeartbeats 650000
variable {r m j h k B s : ℕ} {w ζ : ℂ} {z : Fin m → ℂ}
local notation "ListPoly" => MvPolynomial (Fin m) ℂ

theorem root_filter (rp : 0 < r) (hw : w^r = 1) (roots : ∀ i, z i ^ r = 1) :
    (∑ j ∈ range r, ∑ i, (z i/w)^j) = (r:ℂ) * (occ z w).card := by
  have nz : w ≠ 0 := norm_ne_zero_iff.mp (by
    rw [Complex.norm_eq_one_of_pow_eq_one hw rp.ne'];norm_num)
  have one (i : Fin m) : ∑ j ∈ range r, (z i/w)^j = if z i = w then (r:ℂ) else 0 := by
    split
    next e => simp [e,div_self nz]
    next ne => rw [geom_sum_eq (mt (div_eq_one_iff_eq nz).mp ne),div_pow,roots,hw,
      div_one,sub_self,zero_div]
  rw [sum_comm]
  simp_rw [one]
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_comm,occ]

theorem root_error (rp : 0 < r) (hw : w^r = 1) (roots : ∀ i, z i ^ r = 1) :
    |(r:ℝ) * (occ z w).card - m| ≤
      ∑ j ∈ range (r-1), ‖∑ i, z i ^ (j+1)‖ := by
  have u := Complex.norm_eq_one_of_pow_eq_one hw rp.ne'
  have h : (r:ℂ)*(occ z w).card - m =
      ∑ j ∈ range (r-1), ∑ i, (z i/w)^(j+1) := by
    have h := Finset.sum_range_succ' (fun j => ∑ i, (z i/w)^j) (r-1)
    rw [Nat.sub_add_cancel rp,root_filter rp hw roots] at h
    rw [h]
    simp
  have e : |(r:ℝ) * (occ z w).card - m| = ‖(r:ℂ)*(occ z w).card - m‖ := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    rfl
  rw [e,h]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  simp_rw [div_pow,←sum_div,norm_div,norm_pow,u,one_pow,div_one]
  exact le_rfl

theorem root_counts (rp : 0 < r) (floor : 4*r ≤ m) (hw : w^r = 1)
    (roots : ∀ i, z i ^ r = 1)
    (sm : ∑ j ∈ range (r-1), ‖∑ i, z i ^ (j+1)‖ ≤ (m:ℝ)/2) :
    2 ≤ (occ z w).card ∧ (occ z w).card * r ≤ 2*m := by
  obtain ⟨lo,hi⟩ := abs_le.mp ((root_error rp hw roots).trans sm)
  have big : (4:ℝ)*r ≤ m := by exact_mod_cast floor
  have bound : (r:ℝ)*2 ≤ r*(occ z w).card := by linarith only [lo,big]
  have top : ((occ z w).card:ℝ)*r ≤ 2*m := by linarith only [hi,Nat.cast_nonneg (α:=ℝ) m]
  exact ⟨(mul_le_mul_iff_right₀ rp).mp (by exact_mod_cast bound),by exact_mod_cast top⟩

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam
set_option maxHeartbeats 650000
variable {r m j h k B s : ℕ} {w ζ : ℂ} {z : Fin m → ℂ}
local notation "ListPoly" => MvPolynomial (Fin m) ℂ

open Growth.ScalarGrid.Perturb (ratio)
variable {N L : ℕ} {y : Fin N → ℂ}

theorem sublist_card (φ : Fin m ↪ Fin N) (k : m+1=N)
    (agree : ∀ i, z i=w ↔ y (φ i)=ζ) :
    (occ z w).card ≤ (occ y ζ).card ∧ (occ y ζ).card ≤ (occ z w).card+1 := by
  have img : (occ z w).image φ ⊆ occ y ζ := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(agree i).mp (mem_filter.mp hi).2⟩
  have exactImg : occ y ζ ⊆ (occ z w).image φ ∪ (univ \ univ.image φ) := by
    intro j hj
    by_cases h : j ∈ univ.image φ
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨mem_univ _,(agree i).mpr (mem_filter.mp hj).2⟩,rfl⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have a := card_le_card img
  have b := (card_le_card exactImg).trans (card_union_le _ _)
  rw [card_image_of_injective _ φ.injective] at a b
  rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ φ.injective,card_univ,
    Fintype.card_fin,card_univ,Fintype.card_fin] at b
  exact ⟨a,by omega⟩

theorem fill (rp : 0 < r) (floor : 4*r ≤ N) (roots : ∀ i, y i^r = 1)
    (sm : ∑ i ∈ range (r-1), ‖∑ j, y j^(i+1)‖ ≤ (N:ℝ)/2)
    (a : Fin N) (φ : Fin m ↪ Fin N) (k : m+1=N) :
    Full r (ratio y a φ) := by
  have nz : y a ≠ 0 := norm_ne_zero_iff.mp (by
    rw [Complex.norm_eq_one_of_pow_eq_one (roots a) rp.ne'];norm_num)
  have counts (w : ℂ) (hw : w^r = 1) :
      (occ (ratio y a φ) w).Nonempty ∧ (occ (ratio y a φ) w).card ≤ 4*m/r := by
    have e : (w*y a)^r = 1 := by rw [mul_pow,hw,roots,mul_one]
    obtain ⟨lo,hi⟩ := root_counts rp floor e roots sm
    obtain ⟨a₁,a₂⟩ := sublist_card (z:=ratio y a φ) (w:=w) (y:=y) (ζ:=w*y a)
      φ k (fun _ => div_eq_iff nz)
    refine ⟨card_pos.mp (by omega),(Nat.le_div_iff_mul_le rp).mpr ?_⟩
    exact (Nat.mul_le_mul_right _ a₁).trans (hi.trans (by omega))
  refine ⟨?_,fun w h => (counts w h).1,fun w h => (counts w h).2⟩
  intro i
  rw [ratio,div_pow,roots,roots,div_one]

def FitsSum (s : ℕ) (a : Fin N → ℂ) (p : ℝ) : Prop :=
  (∀ i, ‖a i‖ ≤ 1) ∧ (∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ i, ‖a i^s-ξ‖ ≤ p) ∧
    (∑ i ∈ range (s-1), (‖∑ j, a j^(i+1)‖ + N*((↑(i+1):ℝ)*p))) ≤ (N:ℝ)/2

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

variable {B k r s n : ℕ}

/-- An exponent vector with entries bounded by the radix. -/
theorem expand (hb : 0 < B) (hn : n < B^k) :
    ∃ e : Fin k → ℕ, (∀ i, e i < B) ∧ ∑ i, B^i.val * e i = n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    refine ⟨fun _ => 0,fun _ => hb,?_⟩
    simp [show n = 0 by omega]
  | succ k ih =>
    have hl : n / B < B^k := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← pow_succ])
    obtain ⟨e,he,eq⟩ := ih hl
    refine ⟨Fin.cons (n%B) e,?_,?_⟩
    · exact Fin.cases (by simpa using Nat.mod_lt n hb) fun i => by simpa using he i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.cons_zero, one_mul, Fin.val_succ,
        Fin.cons_succ, pow_succ', mul_assoc, ← Finset.mul_sum]
      rw [eq, Nat.mod_add_div]

def word (z : Fin k → ℂ) (v : Fin k → ℕ) := ∏ i, z i ^ v i

theorem word_add (z : Fin k → ℂ) (a b : Fin k → ℕ) :
    word z (a+b) = word z a * word z b := by
  simp only [word,Pi.add_apply,pow_add,prod_mul_distrib]

theorem word_grid {z : Fin k → ℂ} (h : ∀ i, z i ^ s = 1) (a : Fin k → ℕ) :
    word z a ^ s = 1 := by
  unfold word
  rw [← prod_pow]
  exact prod_eq_one fun i _ => by rw [← pow_mul,mul_comm,pow_mul,h,one_pow]

def digitsPoint (B k : ℕ) (ζ : ℂ) (i : Fin k) := ζ^(B^i.val)

theorem digits_code (hb : 0 < B) (width : r ≤ B^k) (ζ : ℂ) :
    ∃ d : Fin r → Fin k → ℕ, (∀ a i, d a i < B) ∧
      ∀ a, word (digitsPoint B k ζ) (d a) = ζ ^ a.val := by
  choose d h g using fun a : Fin r => expand hb (a.isLt.trans_le width)
  refine ⟨d,h,fun a => ?_⟩
  simp only [word,digitsPoint,←pow_mul,Finset.prod_pow_eq_pow_sum,g]

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

variable {B k r s : ℕ} {z w : Fin k → ℂ}

/-- A low-degree test forces every short equality at z to hold at w. -/
def Transfers (B : ℕ) (z w : Fin k → ℂ) :=
  ∀ u v : Fin k → ℕ, (∀ i, u i ≤ 3*B) → (∀ i, v i ≤ 3*B) →
    word z u = word z v → word w u = word w v

theorem word_ne_zero (sp : 0 < s) (h : ∀ i, z i ^ s = 1) (u : Fin k → ℕ) :
    word z u ≠ 0 := by
  intro e
  have a := word_grid h u
  rw [e, zero_pow sp.ne'] at a
  exact zero_ne_one a

theorem too_many (sp : 0 < s) (hi : s < 2*r) (a b : Fin r → ℂ)
    (am : ∀ i, a i ^ s = 1) (bm : ∀ i, b i ^ s = 1)
    (ai : Function.Injective a) (bi : Function.Injective b) :
    ∃ i j, a i = b j := by
  by_contra! n
  have dis : Disjoint (univ.image a) (univ.image b) := by
    rw [Finset.disjoint_left]
    intro u au bu
    obtain ⟨i,_,rfl⟩ := mem_image.mp au
    obtain ⟨j,_,f⟩ := mem_image.mp bu
    exact n i j f.symm
  have sub : univ.image a ∪ univ.image b ⊆ Polynomial.nthRootsFinset s (1:ℂ) := by
    intro x hx
    apply (Polynomial.mem_nthRootsFinset sp _).mpr
    rcases mem_union.mp hx with ax|bx
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ax
      exact am i
    · obtain ⟨j,_,rfl⟩ := mem_image.mp bx
      exact bm j
  have loss : (Polynomial.nthRootsFinset s (1:ℂ)).card ≤ s :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have ub := (card_le_card sub).trans loss
  rw [card_union_of_disjoint dis, card_image_of_injective _ ai,
    card_image_of_injective _ bi,card_univ,Fintype.card_fin] at ub
  omega

theorem Transfers.reverse (v : Transfers B z w) (sp : 0 < s) (hi : s < 2*r)
    (h : ∀ i, z i ^ s = 1) (hw : ∀ i, w i ^ r = 1) (d : Fin r → Fin k → ℕ)
    (small : ∀ a i, d a i < B) (inj : Function.Injective fun a => word w (d a))
    (x y : Fin k → ℕ) (xs : ∀ i, x i ≤ 2*B) (ys : ∀ i, y i ≤ 2*B)
    (eq : word w x = word w y) : word z x = word z y := by
  have iz : Function.Injective fun a => word z (d a) := by
    intro i j e
    exact inj (v _ _ (fun l => by have := small i l; omega)
      (fun l => by have := small j l; omega) e)
  have shift (u : Fin k → ℕ) : Function.Injective fun a => word z (u + d a) := by
    intro i j e
    simp only [word_add] at e
    exact iz (mul_left_cancel₀ (word_ne_zero sp h u) e)
  obtain ⟨a,b,c⟩ := too_many sp hi _ _ (fun _ => word_grid h _) (fun _ => word_grid h _)
    (shift x) (shift y)
  have t := v (x + d a) (y + d b)
    (fun i => by simp only [Pi.add_apply]; have := xs i; have := small a i; omega)
    (fun i => by simp only [Pi.add_apply]; have := ys i; have := small b i; omega) c
  have wn := word_ne_zero (by omega : 0 < r) hw y
  rw [word_add,word_add,eq] at t
  have ab : a=b := inj (mul_left_cancel₀ wn t)
  subst b
  simp only [word_add] at c
  exact mul_right_cancel₀ (word_ne_zero sp h _) c

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

variable {B k r s : ℕ} {z : Fin k → ℂ} {ζ : ℂ}

/-- The equality pattern for the digit point determines its order
inside a band of ratio two. -/
theorem Transfers.order (v : Transfers B z (digitsPoint B k ζ))
    (hb : 0 < B) (width : r ≤ B^k) (prim : IsPrimitiveRoot ζ r)
    (sp : 0 < s) (hi : s < 2*r) (h : ∀ i, z i ^ s = 1) : s = r := by
  have rp : 0 < r := by omega
  obtain ⟨d,small,eq⟩ := digits_code hb width ζ
  have inj : Function.Injective fun a => word (digitsPoint B k ζ) (d a) := by
    intro a b e
    simp only [eq] at e
    exact Fin.ext (prim.pow_inj a.isLt b.isLt e)
  have hw : ∀ i, (digitsPoint B k ζ i)^r = 1 := by
    intro i
    rw [digitsPoint,←pow_mul,mul_comm,pow_mul,prim.pow_eq_one,one_pow]
  let f (n : ℕ) := d ⟨n%r,Nat.mod_lt n rp⟩
  have fs (n : ℕ) (i : Fin k) : f n i < B := small _ _
  have fw (n : ℕ) : word (digitsPoint B k ζ) (f n) = ζ^n := by
    change word (digitsPoint B k ζ) (d _) = _
    rw [eq]
    change ζ ^ (n%r) = _
    rw [prim.eq_orderOf]
    exact pow_mod_orderOf _ _
  have rev := v.reverse sp hi h hw d small inj
  have z0 : word z (f 0) = 1 := by
    have a := rev (f 0) 0 (fun i => by have := fs 0 i; omega)
      (fun i => by simp) (by rw [fw];simp [word])
    simpa [word] using a
  have fz (n : ℕ) : word z (f n) = word z (f 1) ^ n := by
    induction n with
    | zero => simpa using z0
    | succ n ih =>
      rw [pow_succ,← ih,← word_add]
      apply rev
      · intro i
        have := fs (n+1) i
        omega
      · intro i
        simp only [Pi.add_apply]
        have := fs n i
        have := fs 1 i
        omega
      · rw [word_add,fw,fw,fw,pow_succ,pow_one]
  have c := v (f s) (f 0) (fun i => by have := fs s i; omega)
    (fun i => by have := fs 0 i; omega) (by rw [fz,z0,word_grid h])
  rw [fw,fw,pow_zero] at c
  have div := prim.dvd_of_pow_eq_one _ c
  obtain ⟨j,hj⟩ := div
  have jm : j < 2 := by
    by_contra! g
    have e : 2*r ≤ r*j := (mul_comm _ _).le.trans (Nat.mul_le_mul_left r g)
    omega
  rcases (show j = 0 ∨ j = 1 by omega) with q | q <;> simp [q] at hj <;> omega

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

variable {k r B s : ℕ} {z w : Fin k → ℂ} {ζ : ℂ}

/-- Shifting the difference of two exponent vectors by a fixed vector turns
a Laurent monomial comparison into an ordinary binomial. -/
def pad (B k : ℕ) (_i : Fin k) := 3*B

abbrev Box (B k : ℕ) := Fin k → Fin (6*B+1)
def vec (a : Box B k) (i : Fin k) := (a i).val

theorem box_card (B k : ℕ) : Fintype.card (Box B k) = (6*B+1)^k := by
  simp [Box]

theorem difference (u v : Fin k → ℕ) (lo : ∀ i, u i ≤ 3*B) (hi : ∀ i, v i ≤ 3*B) :
    ∃ a : Box B k, vec a + v = u + pad B k := by
  refine ⟨fun i => ⟨u i + 3*B - v i,by have := lo i; omega⟩,?_⟩
  ext i
  simp only [vec, Pi.add_apply, pad]
  have := hi i
  omega

theorem box_transfer (sp : 0 < s) (rp : 0 < r) (h : ∀ i, z i ^ s = 1)
    (hw : ∀ i, w i ^ r = 1)
    (test : ∀ a : Box B k, word z (vec a) = word z (pad B k) →
       word w (vec a) = word w (pad B k)) : Transfers B z w := by
  intro u v lo hi e
  obtain ⟨a,eq⟩ := difference u v lo hi
  have az : word z (vec a) = word z (pad B k) := by
    apply mul_right_cancel₀ (word_ne_zero sp h v)
    rw [←word_add,eq,word_add,e,mul_comm]
  have g := congrArg (word w) eq
  rw [word_add,word_add,test a az,mul_comm] at g
  exact mul_right_cancel₀ (word_ne_zero rp hw _) g.symm

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open Growth.ScalarGrid.Farey

variable {z w : ℂ} {r : ℕ}

theorem root_gap (rp : 0 < r) (zpow : z^r = 1) (zne : z ≠ 1) :
    2 ≤ (r:ℝ)*‖z-1‖ := by
  have sumz : ∑ i ∈ range r, z^i = 0 := by
    rw [geom_sum_eq zne r,zpow,sub_self,zero_div]
  have h : (r:ℝ) ≤ (∑ i ∈ range r, (i:ℝ)) * ‖z-1‖ := by
    calc
      (r:ℝ) = ‖∑ i ∈ range r, (z^i-1)‖ := by
        rw [sum_sub_distrib,sumz]
        simp
      _ ≤ ∑ i ∈ range r, ‖z^i-1‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range r, (i:ℝ) * ‖z-1‖ := sum_le_sum fun i _ =>
        telescope _ (Complex.norm_eq_one_of_pow_eq_one zpow rp.ne') i
      _ = _ := (sum_mul _ _ _).symm
  have a : (∑ i ∈ range r, (i:ℝ)) * 2 ≤ (r:ℝ) * r := by
    rw [← Nat.cast_sum]
    exact_mod_cast (sum_range_id_mul_two r).le.trans (Nat.mul_le_mul_left r (Nat.sub_le r 1))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by exact_mod_cast rp)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)
    _ = (∑ i ∈ range r, (i:ℝ)) * 2 * ‖z-1‖ := by rw [mul_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right a (norm_nonneg _)
    _ = _ := mul_assoc _ _ _

theorem gap_two (rp : 0 < r) (zp : z^r = 1) (wp : w^r = 1) (diff : z ≠ w) :
    2 ≤ (r:ℝ)*‖z-w‖ := by
  have wu := Complex.norm_eq_one_of_pow_eq_one wp rp.ne'
  have wn := norm_ne_zero_iff.mp (by rw [wu];norm_num : ‖w‖ ≠ 0)
  have h := root_gap (z:=z/w) rp (by rw [div_pow,zp,wp,div_one])
    (fun e => diff ((div_eq_one_iff_eq wn).mp e))
  rwa [div_sub_one wn,norm_div,wu,div_one] at h

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam

variable {k r B : ℕ} {w : Fin k → ℂ}
local notation "Poly" => MvPolynomial (Fin k) ℂ

def termWord (v : Fin k → ℕ) : Poly := ∏ i, X i ^ v i

theorem termWord_eval (z : Fin k → ℂ) (v : Fin k → ℕ) :
    eval z (termWord v) = word z v := by
  simp [termWord,word]

theorem termWord_degree {N : ℕ} {v : Fin k → ℕ} (s : ∀ i, v i ≤ N) :
    (termWord v).totalDegree ≤ k*N := by
  refine (degree_prod _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, N := by
      apply sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans (by simpa using s i)
    _ = _ := by simp

theorem termWord_mass (v : Fin k → ℕ) : mass (termWord v) ≤ 1 := by
  refine (mass_prod _ _).trans ?_
  calc
    _ ≤ ∏ _ : Fin k, (1:ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => mass_nonneg _)
      intro i _
      exact (mass_pow _ _).trans (by rw [mass_X, one_pow])
    _ = 1 := by simp

def stepPoly (w : Fin k → ℂ) (a : Box B k) : Poly :=
  C (word w (vec a) - word w (pad B k))⁻¹ * (termWord (vec a) - termWord (pad B k))

theorem step_degree (a : Box B k) :
    (stepPoly w a).totalDegree ≤ k*(6*B) := by
  unfold stepPoly
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (degree_sub _ _).trans (max_le
    (termWord_degree fun i => Nat.lt_succ_iff.mp (a i).isLt)
    (termWord_degree fun i => by unfold pad; omega))

theorem step_mass (rp : 0 < r) (hw : ∀ i, w i ^ r = 1) (a : Box B k)
    (ne : word w (vec a) ≠ word w (pad B k)) : mass (stepPoly w a) ≤ r := by
  have h := gap_two rp (word_grid hw _) (word_grid hw _) ne
  unfold stepPoly
  refine (mass_mul _ _).trans ?_
  rw [mass_C, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ne)),mul_comm]
  exact (mass_sub _ _).trans ((add_le_add (termWord_mass _) (termWord_mass _)).trans
    ((by norm_num : (1:ℝ)+1 ≤ 2).trans h))

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam

variable {k r s B : ℕ} {ζ : ℂ} {w z : Fin k → ℂ}
local notation "Poly" => MvPolynomial (Fin k) ℂ

def shifts (B : ℕ) (w : Fin k → ℂ) :=
  univ.filter fun a : Box B k => word w (vec a) ≠ word w (pad B k)

def marker (B : ℕ) (w : Fin k → ℂ) : Poly :=
  ∏ a ∈ shifts B w, stepPoly w a

theorem shifts_size (B : ℕ) (w : Fin k → ℂ) : (shifts B w).card ≤ (6*B+1)^k :=
  (card_le_univ _).trans (box_card B k).le

theorem marker_degree (B : ℕ) (w : Fin k → ℂ) :
    (marker B w).totalDegree ≤ (6*B+1)^k * (k*(6*B)) := by
  refine (degree_prod _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ shifts B w, k*(6*B) := sum_le_sum fun a _ => step_degree (w:=w) a
    _ = (shifts B w).card * (k*(6*B)) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (shifts_size _ _)

theorem marker_mass (B : ℕ) (rp : 0 < r) (hw : ∀ i, w i ^ r = 1) :
    mass (marker B w) ≤ (r:ℝ)^((6*B+1)^k) := by
  refine (mass_prod _ _).trans ?_
  calc
    _ ≤ ∏ _ ∈ shifts B w, (r:ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => mass_nonneg _)
        (fun a ha => step_mass rp hw a (mem_filter.mp ha).2)
    _ = (r:ℝ)^(shifts B w).card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast rp : (1:ℝ) ≤ r) (shifts_size _ _)

theorem marker_one (B : ℕ) (w : Fin k → ℂ) : eval w (marker B w) = 1 := by
  rw [marker,map_prod]
  apply prod_eq_one
  intro a ha
  have h : word w (vec a) ≠ word w (pad B k) := (mem_filter.mp ha).2
  rw [stepPoly,map_mul,eval_C,map_sub,termWord_eval,termWord_eval]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr h)

theorem marker_transfer (nh : eval z (marker B w) ≠ 0)
    (sp : 0 < s) (rp : 0 < r) (h : ∀ i, z i ^ s = 1)
    (hw : ∀ i, w i ^ r = 1) : Transfers B z w := by
  apply box_transfer sp rp h hw
  intro a q
  by_contra bad
  apply nh
  rw [marker,map_prod]
  have ha : a ∈ shifts B w := mem_filter.mpr ⟨mem_univ _,bad⟩
  apply prod_eq_zero ha
  rw [stepPoly,map_mul,map_sub,termWord_eval,termWord_eval,q,sub_self,mul_zero]

theorem digit_test (hb : 0 < B) (width : r ≤ B^k) (prim : IsPrimitiveRoot ζ r)
    (sp : 0 < s) (hi : s < 2*r) (ne : s ≠ r) (h : ∀ i, z i ^ s = 1) :
    eval z (marker B (digitsPoint B k ζ)) = 0 := by
  by_contra nh
  have hw : ∀ i, (digitsPoint B k ζ i)^r = 1 := by
    intro i
    rw [digitsPoint,←pow_mul,mul_comm,pow_mul,prim.pow_eq_one,one_pow]
  exact ne ((marker_transfer nh sp (by omega : 0 < r) h hw).order hb width prim sp hi h)

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam
set_option maxHeartbeats 650000
variable {r m j h k B s : ℕ} {w ζ : ℂ} {z : Fin m → ℂ}
local notation "ListPoly" => MvPolynomial (Fin m) ℂ

def ticket (B h : ℕ) (u : Fin k → ℂ) (v : Fin k → Fin m) : ListPoly :=
  flat h (1 - rename v (marker B u))

def choiceProd (r h : ℕ) (u : Fin k → ℂ) (v : Fin k → Fin m) : ListPoly :=
  ∏ i, pick r h (u i) (v i)

def sumTest (m B r h : ℕ) (u : Fin k → ℂ) : MvPolynomial (Fin m) ℂ :=
  ∑ v : Fin k → Fin m, ticket B h u v * choiceProd r h u v

theorem away (hb : 0 < B) (width : r ≤ B^k) (prim : IsPrimitiveRoot ζ r)
    (sp : 0 < s) (hi : s < 2*r) (ne : s ≠ r) (hz : ∀ i, z i ^ s = 1) (h : ℕ) :
    sumTest m B r h (digitsPoint B k ζ) ∈ (atPoint z)^(h+1) := by
  apply Submodule.sum_mem
  intro v _
  apply Ideal.mul_mem_right
  apply at_one
  rw [sub_sub_cancel,mem_at,eval_rename]
  exact digit_test hb width prim sp hi ne (fun j => hz (v j))

theorem designated {u : Fin k → ℂ} {v : Fin k → Fin m} (eq : ∀ i, z (v i) = u i)
    (B h : ℕ) : ticket B h u v - 1 ∈ (atPoint z)^(h+1) := by
  apply at_zero
  rw [mem_at,map_sub,map_one,eval_rename,
    show z ∘ v = u from funext eq, marker_one,sub_self]

theorem total_choice (a : Full r z) (rp : 0 < r)
    {u : Fin k → ℂ} (hw : ∀ i, u i ^ r = 1) (B h : ℕ) :
    sumTest m B r h u - 1 ∈ (atPoint z)^(h+1) := by
  choose v matchv good using fun i => a.winner rp (hw i) h
  have each (y : Fin k → Fin m) :
      ticket B h u y * choiceProd r h u y - (if y = v then 1 else 0)
        ∈ (atPoint z)^(h+1) := by
    have q := prod_congruent (I := (atPoint z)^(h+1))
      (fun i => pick r h (u i) (y i)) (fun i => if y i = v i then 1 else 0)
      (fun i => good i (y i))
    by_cases eq : y = v
    · subst y
      simp only [ite_true,prod_const_one] at q ⊢
      have val := designated matchv B h
      rw [show ticket B h u v * choiceProd r h u v - 1 =
          ticket B h u v * (choiceProd r h u v - 1) + (ticket B h u v - 1) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ q) val
    obtain ⟨i,ne⟩ := Function.ne_iff.mp eq
    have zero : (∏ i, if y i = v i then (1 : ListPoly) else 0) = 0 :=
      prod_eq_zero (mem_univ i) (ite_eq_right ne)
    rw [zero,sub_zero] at q
    rw [ite_eq_right eq,sub_zero]
    exact Ideal.mul_mem_left _ _ q
  have all := Submodule.sum_mem ((atPoint z)^(h+1) : Ideal ListPoly) (t:=univ) (fun y _ => each y)
  rw [sum_sub_distrib] at all
  simpa only [sumTest,sum_ite_eq',mem_univ,ite_true] using all

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam
set_option maxHeartbeats 650000
variable {r m j h k B s : ℕ} {w ζ : ℂ} {z : Fin m → ℂ}
local notation "ListPoly" => MvPolynomial (Fin m) ℂ

def work (B : ℕ) := (6*B+1)^4 * (4*(6*B))

def scale (m : ℕ) := 6*(m:ℝ)+6

theorem scale_six (m : ℕ) : 6 ≤ scale m := by
  unfold scale
  exact le_add_of_nonneg_left (by positivity)

theorem scale_one (m : ℕ) : 1 ≤ scale m := (by norm_num : (1:ℝ) ≤ 6).trans (scale_six m)

theorem scale_m (m : ℕ) : (m:ℝ) ≤ scale m := by
  unfold scale
  linarith only [Nat.cast_nonneg (α:=ℝ) m]

/-- One set of digit and degree parameters for all orders being tested. -/
structure Room (m B L h : ℕ) : Prop where
  bp : 0 < B
  lp : 2 ≤ L
  lm : L ≤ m
  width : L ≤ B^4
  budget : (h+1)*work B ≤ m

variable {L : ℕ}

theorem Room.mp (R : Room m B L h) : 1 ≤ m :=
  (by decide : 1 ≤ 2).trans (R.lp.trans R.lm)

theorem Room.cells (R : Room m B L h) : (6*B+1)^4 ≤ work B :=
  Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) R.bp))

theorem Room.positive (R : Room m B L h) : 1 ≤ work B :=
  (show 1 ≤ (6*B+1)^4 from pow_pos (by omega : 0 < 6*B+1) _).trans R.cells

theorem Room.threshold (R : Room m B L h) (lr : r ≤ L) : r ≤ work B := by
  exact le_trans (lr.trans R.width) ((Nat.pow_le_pow_left (by omega : B ≤ 6*B+1) _).trans R.cells)

theorem Room.cap_bound (R : Room m B L h) (lr : r ≤ L) : cap r m h*r ≤ 5*m := by
  have a := Nat.div_mul_le_self (4*m) r
  have b := (Nat.mul_le_mul_left (h+1) (R.threshold lr)).trans R.budget
  unfold cap
  rw [add_assoc,add_mul,add_comm 1 h]
  omega

theorem Room.cap_size (R : Room m B L h) (rp : 0 < r) (lr : r ≤ L) : cap r m h ≤ 5*m :=
  (Nat.le_mul_of_pos_right _ rp).trans (R.cap_bound lr)

theorem Room.jet (R : Room m B L h) : (2*h+1)*(work B+1) ≤ 4*m := by
  have w := R.positive
  have a := Nat.mul_le_mul (by omega : 2*h+1 ≤ 2*(h+1)) (by omega : work B+1 ≤ 2*work B)
  refine a.trans ?_
  calc
    _ = 4*((h+1)*work B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ R.budget

theorem Room.pick_bound (R : Room m B L h) (rp : 0 < r) (lr : r ≤ L) :
    gatePrice m (cap r m h) ≤ scale m^(25*m) := by
  let c := cap r m h
  have e := R.cap_size rp lr
  have cf : (c:ℝ) ≤ 5*(m:ℝ) := by exact_mod_cast e
  have small : (c:ℝ)+1 ≤ scale m := by
    unfold scale
    linarith only [cf,Nat.cast_nonneg (α:=ℝ) m]
  have a := pow_le_pow_left₀ (by positivity) small c
  have b := pow_le_pow_left₀ (by positivity) (by
    unfold scale
    linarith only [Nat.cast_nonneg (α:=ℝ) m] : 1+2*(m:ℝ) ≤ scale m) c
  have d : (5:ℝ) ≤ scale m := le_trans (by norm_num) (scale_six m)
  have w := pow_le_pow_left₀ (by norm_num) d (3*c)
  have s : 0 ≤ scale m := zero_le_one.trans (scale_one _)
  refine (mul_le_mul a (mul_le_mul b w (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [←pow_add,←pow_add]
  exact pow_le_pow_right₀ (scale_one _) (by unfold c; omega)

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam
set_option maxHeartbeats 650000
variable {r m j h k B s : ℕ} {w ζ : ℂ} {z : Fin m → ℂ}
local notation "ListPoly" => MvPolynomial (Fin m) ℂ

variable {L : ℕ} {u : Fin 4 → ℂ} {v : Fin 4 → Fin m}

theorem Room.ticket_degree (R : Room m B L h) :
    (ticket B h u v).totalDegree ≤ 4*m := by
  have x : (rename v (marker B u)).totalDegree ≤ work B :=
    (totalDegree_rename_le _ _).trans (marker_degree B u)
  have b : (1-rename v (marker B u)).totalDegree ≤ work B :=
    (degree_sub _ _).trans (max_le (by simp) x)
  exact (flat_deg _ h).trans ((Nat.mul_le_mul_left _ (b.trans (Nat.le_succ _))).trans R.jet)

theorem Room.product_degree (R : Room m B L h) (lr : r ≤ L) :
    (choiceProd r h u v).totalDegree ≤ 60*m := by
  refine (degree_prod _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, 3*cap r m h*r := sum_le_sum fun i _ => pick_degree _ _ _ _
    _ = 12*(cap r m h*r) := by simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul];ring
    _ ≤ 60*m := by have := R.cap_bound lr; omega

theorem Room.list_degree (R : Room m B L h) (lr : r ≤ L) :
    (sumTest m B r h u).totalDegree ≤ 64*m := by
  apply degree_sum
  intro v _
  apply (totalDegree_mul _ _).trans
  exact (Nat.add_le_add R.ticket_degree (R.product_degree lr)).trans (by omega)

theorem Room.ticket_mass (R : Room m B L h) (rp : 0 < r) (lr : r ≤ L)
    (hw : ∀ i, u i ^ r = 1) :
    mass (ticket B h u v) ≤ scale m^(4*m) := by
  let Z := rename v (marker B u)
  have sm : (r:ℝ) ≤ scale m := (Nat.cast_le.mpr (lr.trans R.lm)).trans (scale_m m)
  have cz : mass Z ≤ scale m^work B :=
    (mass_rename _ _).trans ((marker_mass _ rp hw).trans
      ((pow_le_pow_left₀ (by positivity) sm _).trans (pow_le_pow_right₀ (scale_one _) R.cells)))
  have n := mass_sub 1 Z
  rw [mass_one] at n
  have tight : mass (1-Z) + mass (1-(1-Z)) ≤ scale m^(work B+1) := by
    have lo := one_le_pow₀ (scale_one m) (n:=work B)
    have hi := mul_le_mul_of_nonneg_left (scale_six m) (zero_le_one.trans lo)
    rw [sub_sub_cancel,pow_succ]
    linarith only [lo,hi,n,cz]
  refine (flat_control (1-Z) h).trans ?_
  refine (pow_le_pow_left₀ (add_nonneg (mass_nonneg _) (mass_nonneg _)) tight _).trans ?_
  rw [←pow_mul,mul_comm (work B+1)]
  exact pow_le_pow_right₀ (scale_one _) R.jet

theorem Room.product_mass (R : Room m B L h) (rp : 0 < r) (lr : r ≤ L)
    (hw : ∀ i, u i ^ r = 1) :
    mass (choiceProd r h u v) ≤ scale m^(100*m) := by
  refine (mass_prod _ _).trans ?_
  calc
    _ ≤ ∏ _ : Fin 4, scale m^(25*m) := Finset.prod_le_prod₀ (fun _ _ => mass_nonneg _)
      (fun i _ => (pick_mass rp (hw i) (v i)).trans (R.pick_bound rp lr))
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,←pow_mul];congr 1;omega

theorem Room.list_mass (R : Room m B L h) (rp : 0 < r) (lr : r ≤ L)
    (hw : ∀ i, u i ^ r = 1) :
    mass (sumTest m B r h u) ≤ scale m^(108*m) := by
  have s : 0 ≤ scale m := zero_le_one.trans (scale_one m)
  refine (mass_sum _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4 → Fin m, scale m^(4*m) * scale m^(100*m) := by
      apply sum_le_sum
      intro v _
      exact (mass_mul _ _).trans (mul_le_mul (R.ticket_mass rp lr hw)
        (R.product_mass rp lr hw) (mass_nonneg _) (by positivity))
    _ = (m:ℝ)^4 * (scale m^(4*m) * scale m^(100*m)) := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_fin,Nat.cast_pow]
    _ ≤ scale m^4 * (scale m^(4*m) * scale m^(100*m)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (scale_m m) _) (by positivity)
    _ ≤ _ := by
      rw [←pow_add,←pow_add]
      exact pow_le_pow_right₀ (scale_one m) (by have := R.mp;omega)

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam
set_option maxHeartbeats 650000
variable {r m j h k B s : ℕ} {w ζ : ℂ} {z : Fin m → ℂ}
local notation "ListPoly" => MvPolynomial (Fin m) ℂ

variable {L : ℕ} {u : Fin 4 → ℂ} {v : Fin 4 → Fin m}

variable {b : ℕ}

def grid (B r : ℕ) := digitsPoint B 4 (Complex.exp (2*Real.pi*Complex.I/r))

theorem grid_pow (rp : 0 < r) (i : Fin 4) : grid B r i ^ r = 1 := by
  rw [grid,digitsPoint,←pow_mul,mul_comm (B^i.val) r,pow_mul,(Complex.isPrimitiveRoot_exp r rp.ne').pow_eq_one,one_pow]

def orders (L b : ℕ) := (Icc 2 L).filter (fun r => b ≤ r ∧ r < 2*b)

theorem in_orders : r ∈ orders L b ↔ 2 ≤ r ∧ r ≤ L ∧ b ≤ r ∧ r < 2*b := by
  simp only [orders,mem_filter,mem_Icc,and_assoc]

theorem order_count (L b : ℕ) : (orders L b).card ≤ L := by
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]
  omega

def band (m B L b h : ℕ) : MvPolynomial (Fin m) ℂ :=
  1 - ∑ r ∈ orders L b, sumTest m B r h (grid B r)

theorem Room.at_one_grid (R : Room m B L h) (b : ℕ) :
    eval 1 (band m B L b h) = 1 := by
  rw [band,map_sub,map_one,map_sum,sub_eq_self]
  apply sum_eq_zero
  intro r hr
  obtain ⟨lo,hi,_⟩ := in_orders.mp hr
  have q := away R.bp (hi.trans R.width) (Complex.isPrimitiveRoot_exp r (by omega))
    (by decide : 0 < 1) (by omega) (by omega) (z:=(1 : Fin m → ℂ)) (by simp) h
  have f := Ideal.pow_le_pow_right (show 1 ≤ h+1 by omega) q
  rw [pow_one] at f
  exact mem_at.mp f

theorem Room.at_band (R : Room m B L h) (hs : s ∈ orders L b)
    (full : Full s z) : band m B L b h ∈ (atPoint z)^(h+1) := by
  have p := in_orders.mp hs
  have sp : 0 < s := by omega
  have hit := total_choice full sp (grid_pow (B:=B) sp) B h
  have rem : (∑ r ∈ (orders L b).erase s, sumTest m B r h (grid B r)) ∈
      (atPoint z)^(h+1) := by
    apply Submodule.sum_mem
    intro r hr
    obtain ⟨ne,mem⟩ := mem_erase.mp hr
    obtain ⟨lo,hi,bl,bu⟩ := in_orders.mp mem
    exact away R.bp (hi.trans R.width) (Complex.isPrimitiveRoot_exp r (by omega))
      sp (by omega) ne.symm full.roots h
  rw [band,← add_sum_erase _ _ hs,←neg_sub,add_sub_right_comm]
  exact ((atPoint z)^(h+1) : Ideal ListPoly).neg_mem (Ideal.add_mem _ hit rem)

theorem Room.band_degree (R : Room m B L h) (b : ℕ) :
    (band m B L b h).totalDegree ≤ 64*m := by
  apply (degree_sub _ _).trans
  apply max_le (by simp)
  apply degree_sum
  exact fun r hr => R.list_degree (in_orders.mp hr).2.1

theorem Room.band_mass (R : Room m B L h) (b : ℕ) :
    mass (band m B L b h) ≤ scale m^(109*m) := by
  let N := scale m^(108*m)
  have one : 1 ≤ N := one_le_pow₀ (scale_one _)
  have bp := zero_le_one.trans one
  have s : (↑(orders L b).card:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr ((order_count _ _).trans R.lm)
  have sm : mass (∑ r ∈ orders L b, sumTest m B r h (grid B r)) ≤ m*N := by
    refine (mass_sum _ _).trans (le_trans (b:=∑ _ ∈ orders L b, N) (sum_le_sum ?_) ?_)
    · intro r hr
      obtain ⟨lo,hi,_⟩ := in_orders.mp hr
      have rp : 0 < r := by omega
      exact R.list_mass rp hi (grid_pow rp)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right s bp
  refine (mass_sub _ _).trans ?_
  rw [mass_one]
  calc
    _ ≤ N+(m:ℝ)*N := add_le_add one sm
    _ = (1+(m:ℝ))*N := by rw [add_mul, one_mul]
    _ ≤ scale m*N := mul_le_mul_of_nonneg_right (by
      unfold scale; linarith only [Nat.cast_nonneg (α:=ℝ) m]) bp
    _ = scale m^(108*m+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (scale_one _) (by have := R.mp;omega)

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open MvPolynomial Growth.ScalarGrid.Seam
set_option maxHeartbeats 650000
variable {r m j h k B s : ℕ} {w ζ : ℂ} {z : Fin m → ℂ}
local notation "ListPoly" => MvPolynomial (Fin m) ℂ

variable {L : ℕ} {u : Fin 4 → ℂ} {v : Fin 4 → Fin m}

theorem Room.through (R : Room m B L h) (e : ℕ) :
    ∃ P : ListPoly, eval 1 P = 1 ∧ P.totalDegree ≤ 64*m*e ∧
      mass P ≤ scale m^(109*m*e) ∧
      ∀ s : ℕ, 2 ≤ s → s ≤ L → s < 2^(e+1) → ∀ z : Fin m → ℂ,
        Full s z → P ∈ (atPoint z)^(h+1) := by
  induction e with
  | zero =>
    refine ⟨1,map_one _,by simp,by simp [mass_one],?_⟩
    intro s ls _ lt
    exact False.elim (by norm_num at lt; omega)
  | succ e ih =>
    obtain ⟨P,one,de,massP,small⟩ := ih
    let b := 2^(e+1)
    refine ⟨P * band m B L b h,by rw [map_mul,one,R.at_one_grid,one_mul],?_,?_,?_⟩
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add de (R.band_degree _)).trans
        (by rw [Nat.mul_succ]))
    · refine (mass_mul _ _).trans ((mul_le_mul massP (R.band_mass b) (mass_nonneg _)
        ((mass_nonneg _).trans massP)).trans ?_)
      rw [←pow_add,Nat.mul_succ]
    intro s lo hi top z full
    by_cases c : s < b
    · exact Ideal.mul_mem_right _ _ (small s lo hi c z full)
    have u : s < 2*b := by rwa [pow_succ, mul_comm] at top
    exact Ideal.mul_mem_left _ _ (R.at_band (in_orders.mpr ⟨lo,hi,le_of_not_gt c,u⟩) full)

/-- A high-order zero at every fully occupied grid, with cost logarithmic in the
number of potential return orders. -/
theorem Room.polynomial (R : Room m B L h) :
    ∃ P : ListPoly, eval 1 P = 1 ∧ P.totalDegree ≤ 64*m*Nat.log 2 L ∧
      mass P ≤ scale m^(109*m*Nat.log 2 L) ∧
      ∀ s : ℕ, 2 ≤ s → s ≤ L → ∀ z : Fin m → ℂ,
        Full s z → P ∈ (atPoint z)^(h+1) := by
  obtain ⟨P,one,de,g,small⟩ := R.through (Nat.log 2 L)
  exact ⟨P,one,de,g,fun _ lo hi => small _ lo hi (lt_of_le_of_lt hi
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L))⟩

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Perturb
open Growth.ScalarGrid.Traces
open Growth.ScalarGrid.Seam
open MvPolynomial
set_option maxHeartbeats 670000

variable {N k U L J s : ℕ} {p : ℝ}

/-- U bounds the order, L is the separate parameter in the degree bound. -/
structure Parameters (N k U L J : ℕ) : Prop where
  witness : ∃ B, Room k B U J
  next : k+1=N
  floor : 4*U ≤ N
  kp : 4 ≤ k
  lp : 0 < L
  jet : J ≤ k
  deg : 64*k*Nat.log 2 U ≤ 132489*(k*L)
  charge : scale k^(109*k*Nat.log 2 U) ≤ Real.exp (8300*(↑(k*L):ℝ))

theorem Parameters.scalar (v : Parameters N k U L J) :
    ∃ P : MvPolynomial (Pair k) ℂ,
      eval (twin (1 : Fin k → ℂ)) P = 1 ∧
      P.totalDegree ≤ 132489*(k*L) ∧ mass P ≤ Real.exp (8300*(↑(k*L):ℝ)) ∧
      ∀ {s : ℕ} {a : Fin N → ℂ} {p : ℝ}, 1 < s → s ≤ U → 0 ≤ p → p ≤ 1/4 →
        FitsSum s a p → (∀ i, 1/2 ≤ ‖a i‖) ∧
        ∀ (j : Fin N) (φ : Fin k ↪ Fin N),
        ‖eval (twin (ratio a j φ)) P‖ ≤ Real.exp (140789*(↑(k*L):ℝ)) * (4*p)^(J+1) := by
  obtain ⟨B,R⟩ := v.witness
  obtain ⟨P,one,de,g,kill⟩ := R.polynomial
  let map : Fin k → Pair k := Sum.inl
  have d := de.trans v.deg
  have m := g.trans v.charge
  have e (y : Fin k → ℂ) : eval (twin y) (rename map P) = eval y P := by
    rw [eval_rename]
    rfl
  refine ⟨rename map P,(e _).trans one,(totalDegree_rename_le _ _).trans d,
    (mass_rename _ _).trans m,?_⟩
  rintro s a p lo hi lower upper ⟨size,⟨ξ,u,h⟩,sm⟩
  have sp : 0 < s := by omega
  obtain ⟨w,b,unit,root,close,errors⟩ := rounded_list sp u size h
  have un (i : Fin N) := Complex.norm_eq_one_of_pow_eq_one (root i) sp.ne'
  constructor
  · intro i
    have j := unit_lower (close i) (un i) upper
    rwa [norm_div,unit,div_one] at j
  intro j φ
  have floor := (Nat.mul_le_mul_left 4 hi).trans v.floor
  have low : ∑ i ∈ range (s-1), ‖∑ j, b j^(i+1)‖ ≤ (N:ℝ)/2 :=
    (sum_le_sum (fun i _ => errors (i+1))).trans sm
  have full := fill sp floor root low j φ v.next
  have near (i : Fin k) : ‖ratio a j φ i - ratio b j φ i‖ ≤ 4*p := by
    have nz : w ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
    rw [← common_division nz a j φ]
    exact division (close (φ i)) (close j) (un (φ i)) (un j) upper
  have good (i : Fin k) : ‖ratio b j φ i‖ = 1 := by rw [ratio,norm_div,un,un,div_one]
  have raw : mass P * 2^P.totalDegree ≤ Real.exp (140789*(↑(k*L):ℝ)) := by
    have ee := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) d).trans
      (Growth.ScalarGrid.Multiscale.base_exp (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 1+1) _)
    apply (mul_le_mul m ee (by positivity) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    push_cast
    ring
  rw [e]
  exact (ideal_estimate (kill s lo hi _ full) good (by positivity : 0 ≤ 4*p)
    (by linarith only [upper]) near).trans (mul_le_mul_of_nonneg_right raw (by positivity))

theorem Parameters.weighted (v : Parameters N k U L J) (h : k+1 ≤ N) :
    ∃ f : Expression, f.eval (1 : Fin N → ℂ) = 1 ∧
      f.factors ≤ k+1 ∧ f.degree ≤ 264978*(k*L) ∧
      f.weight N ≤ Real.exp (8300*(↑(k*L):ℝ)) * 2^(2*(k+1)) ∧
      ∀ {s : ℕ} {a : Fin N → ℂ} {p : ℝ}, 1 < s → s ≤ U → 0 ≤ p → p ≤ 1/4 →
        FitsSum s a p → (∀ i, 1/2 ≤ ‖a i‖) ∧
        ‖f.eval a‖ ≤ Real.exp (140789*(↑(k*L):ℝ)) * (4*p)^(J+1) := by
  obtain ⟨P,e,d,m,small⟩ := v.scalar
  obtain ⟨f,r,w,y,u⟩ := weighted_average h P
  refine ⟨f,(r _).trans (averaged_one h e),w,by omega,
    u.trans (mul_le_mul_of_nonneg_right m (by positivity)),?_⟩
  intro s a p free sl lo hi fit
  obtain ⟨nz,est⟩ := small free sl lo hi fit
  rw [r]
  exact ⟨nz,averaged_bound h est⟩

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open Growth.ScalarGrid.Multiscale (base_exp)
set_option maxHeartbeats 830000
set_option maxRecDepth 2900
set_option exponentiation.threshold 175000000
variable {t d k N : ℕ}

theorem horizon (big : 120000000 ≤ t) : Nat.log 2 (t^19710000) ≤ t^2 := by
  have a := Nat.pow_le_pow_left (Nat.lt_two_pow_self : t < 2^t).le 19710000
  rw [←pow_mul] at a
  refine (Nat.log_mono_right (b:=2) a).trans ?_
  rw [Nat.log_pow (by decide),sq]
  exact Nat.mul_le_mul_left _ (by omega)

theorem scale_price (big : 120000000 ≤ t) (hi : k ≤ t^78165500) :
    scale k ≤ Real.exp ((t:ℝ)^2) := by
  have tp : 1 ≤ t := by omega
  have mul : 6*k+6 ≤ t^78165501 := by
    rw [show 78165501 = 78165500+1 by decide,pow_succ]
    refine le_trans (b:=t^78165500*12) ?_ (Nat.mul_le_mul_left _ (by omega))
    have a := one_le_pow₀ tp (n:=78165500)
    omega
  have m : scale k ≤ (t:ℝ)^78165501 := by unfold scale; exact_mod_cast mul
  refine m.trans (le_trans (base_exp (Nat.cast_nonneg t)
    (by linarith only : (t:ℝ) ≤ t + 1) _) ?_)
  rw [Real.exp_le_exp,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 78165501 ≤ t)) (by positivity)

theorem polynomial_price (big : 120000000 ≤ t) (hi : k ≤ t^78165500) :
    scale k^(109*k*Nat.log 2 (t^19710000)) ≤ Real.exp (8300*(↑(k*t^1000):ℝ)) := by
  have f := scale_price big hi
  have r := horizon big
  have i : 109*k*Nat.log 2 (t^19710000)*t^2 ≤ 8300*(k*t^1000) :=
    calc
      _ ≤ 109*k*t^2*t^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ r)
      _ = 109*(k*t^4) := by ring
      _ ≤ _ := Nat.mul_le_mul (by decide)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  refine (pow_le_pow_left₀ (zero_le_one.trans (scale_one k)) f _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  exact_mod_cast i

theorem work_price (big : 120000000 ≤ t) :
    work (t^4927500) ≤ t^24637501 := by
  let a := t^4927500
  have ap : 1 ≤ a := one_le_pow₀ (by omega : 1 ≤ t)
  have first : 6*a+1 ≤ 7*a := by omega
  calc
    _ ≤ (7*a)^4 * (4*(6*a)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left first 4)
    _ = a^5*57624 := by ring
    _ ≤ a^5*t := Nat.mul_le_mul_left _ (by omega)
    _ = t^24637501 := by unfold a;rw [←pow_mul,←pow_succ]

theorem word_budget (big : 120000000 ≤ t) (low : t^74499000 < d)
    (dim : d ≤ 8*k) :
    (d/t^25000000+1)*work (t^4927500) ≤ k := by
  have tp : 0 < t := by omega
  have a : t^25000000 ≤ d :=
    (Nat.pow_le_pow_right tp (by decide : 25000000 ≤ 74499000)).trans low.le
  have b := Nat.div_mul_le_self d (t^25000000)
  have e : work (t^4927500) * 16 ≤ t^25000000 := by
    refine (Nat.mul_le_mul (work_price big) (show 16 ≤ t by omega)).trans ?_
    rw [←pow_succ]
    exact Nat.pow_le_pow_right tp (by decide)
  apply (mul_le_mul_iff_left₀ (by decide : (0:ℕ) < 16)).mp
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ e).trans ?_
  rw [add_mul,one_mul]
  omega

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open Growth.ScalarGrid.Multiscale (base_exp)
set_option maxHeartbeats 830000
set_option maxRecDepth 2900
set_option exponentiation.threshold 175000000
variable {t d k N : ℕ}

theorem grade (big : 120000000 ≤ t) (low : t^74499000 < d)
    (hi : d ≤ t^78165500) (dim : d ≤ 4*N) (size : N ≤ d) :
    Parameters N (N-1) (t^19710000) (t^1000) (d/t^25000000) := by
  have tp : 0 < t := by omega
  have cap : 4*t^19710000 ≤ N := by
    have a : 16*t^19710000 ≤ d := by
      refine (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)).trans ?_
      rw [mul_comm,←pow_succ]
      exact (Nat.pow_le_pow_right tp (by decide : 19710000+1 ≤ 74499000)).trans low.le
    omega
  have lon : 2 ≤ t^19710000 :=
    (by omega : 2 ≤ t).trans (Nat.le_self_pow (by decide) t)
  have cost := word_budget big low (by omega : d ≤ 8*(N-1))
  have wit : Room (N-1) (t^4927500) (t^19710000) (d/t^25000000) := by
    refine ⟨pow_pos tp _,lon,by omega,?_,cost⟩
    rw [←pow_mul]
  have l : 1 ≤ work (t^4927500) := wit.positive
  have j := (Nat.le_mul_of_pos_right _ l).trans cost
  refine ⟨⟨_,wit⟩,by omega,cap,by omega,pow_pos tp _,by omega,?_,
    polynomial_price big ((Nat.sub_le N 1).trans (size.trans hi))⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left _
    ((horizon big).trans (Nat.pow_le_pow_right tp (by decide))))

theorem jet_price (big : 120000000 ≤ t) (d : ℕ) :
    d*t^400000 ≤ (d/t^25000000+1)*t^25779999 := by
  have tp : 0 < t := by omega
  have fit : d ≤ (d/t^25000000+1)*t^25000000 :=
    ((Nat.div_lt_iff_lt_mul (pow_pos tp _)).mp (Nat.lt_succ_self _)).le
  refine (Nat.mul_le_mul_right _ fit).trans ?_
  rw [mul_assoc,←pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Traces (Slot Expression charge powerSum term)
open Growth.ScalarGrid.Multiscale (base_exp)
open MvPolynomial
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {n N k U L J : ℕ}

def Tests (V : Mat n) (s : ℕ) (p : ℝ) : Prop :=
  (∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ‖V^s - ξ • (1 : Mat n)‖ ≤ p) ∧
  (∑ j ∈ range (s-1), (‖tr n (V^(j+1))‖ + n*((↑(j+1):ℝ)*p))) ≤ (n:ℝ)/2

theorem tests {V Y : Mat n} {s : ℕ} {p : ℝ}
    (c : ‖V‖ ≤ 1) (e : Y * V = 1) (h : Tests V s p) :
    ∃ z : Fin n → ℂ, Spectrum V Y z ∧ FitsSum s z p := by
  obtain ⟨z,hz,t⟩ := schur e
  obtain ⟨ξ,hξ,b⟩ := h.1
  refine ⟨z,hz,?_,⟨ξ,hξ,fun i => (t s ξ i).trans b⟩,?_⟩
  · intro i
    have a := t 1 0 i
    simp only [pow_one,sub_zero,zero_smul] at a
    exact a.trans c
  exact le_trans (sum_le_sum (fun j _ => by
    have r : tr n (V^(j+1)) = ∑ i, z i ^ (j+1) := by
      simpa [powerSum,term] using hz (j+1,0)
    rw [r])) h.2

theorem parameters_poly (v : Parameters N k U L J) (h : k+1 ≤ N) :
    ∃ P : MvPolynomial (Cells N) ℂ, P.totalDegree ≤ 264978*(k*L)+2*J ∧
      eval (inputs 1 1) P = 1 ∧
      (∀ V W : Mat N, ‖V‖ ≤ 1 → ‖W‖ ≤ 1 → ‖1-V*W‖ ≤ 1 →
        ‖eval (inputs V W) P‖ ≤ 2^J * flatBound k L) ∧
      ∀ (V W Y : Mat N) (s : ℕ) (z : Fin N → ℂ) (p δ : ℝ),
        ‖V‖ ≤ 1 → ‖W‖ ≤ 1 → Y*V = 1 → Spectrum V Y z →
        1 < s → s ≤ U → 0 ≤ p → p ≤ 1/4 → FitsSum s z p →
        0 < δ → δ ≤ 1/2 → ‖1-V*W‖ ≤ δ →
        ‖eval (inputs V W) P‖ ≤ flatSmall k L J p δ := by
  have np : 0 < N := by omega
  let : NeZero N := ⟨np.ne'⟩
  have u : (1:ℝ) ≤ N := by exact_mod_cast np
  obtain ⟨f,one,_,d,c,sm⟩ := v.weighted h
  obtain ⟨P,de,ev⟩ := approximation_polynomial N J f
  have price : weighted N f ≤ flatBound k L := by
    apply (weighted_mono u f d).trans
    exact mul_le_mul_of_nonneg_right c (by positivity)
  refine ⟨P,de.trans (Nat.add_le_add_right d _),?_,?_,?_⟩
  · rw [ev,identity np,one]
  · intro V W a b w
    rw [ev]
    exact (weighted_general J f u a b w tr_le).trans (mul_le_mul_of_nonneg_left price (by positivity))
  intro V W Y s z p δ a b iy eq free sl lo hi fit dp du q
  have e := weighted_near J f u a b iy dp du q tr_le
  rw [eq.eval,norm_sub_rev] at e
  rw [ev,flatSmall]
  apply le_trans (b := ‖f.eval z‖ + ‖approximate J (tr N) V W f - f.eval z‖)
  · exact (sub_le_iff_le_add'.mp (norm_sub_norm_le _ _))
  exact add_le_add (sm free sl lo hi fit).2 (e.trans
    (mul_le_mul_of_nonneg_right price (by positivity)))

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace Growth.DigitTest

open Finset
open scoped Classical

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Traces (Slot Expression charge powerSum term)
open Growth.ScalarGrid.Multiscale (base_exp)
open MvPolynomial
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {n N k U L J : ℕ}

theorem parameters_star (v : Parameters N k U L J) (h : k+1 ≤ N) :
    ∃ P : MvPolynomial (Cells N) ℂ, P.totalDegree ≤ 264978*(k*L)+2*J ∧
      eval (inputs 1 1) P = 1 ∧
      (∀ V : Mat N, ‖V‖ ≤ 1 → ‖eval (inputs V (star V)) P‖ ≤ 2^J * flatBound k L) ∧
      ∀ (V : Mat N) (s : ℕ) (p : ℝ), ‖V‖ ≤ 1 → 1 < s → s ≤ U →
        0 ≤ p → p ≤ 1/4 → Tests V s p →
        ‖eval (inputs V (star V)) P‖ ≤ flatPrice k L * (4*p)^(J+1) := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨P,d,i,g,r⟩ := parameters_poly v h
  refine ⟨P,d,i,fun V c => g V (star V) c ((norm_star V).trans_le c) (residual_bound V c),?_⟩
  intro V s p c lo hi pn pu hs
  obtain ⟨ξ,a,b⟩ := hs.1
  have w := adjoint_defect c (show 0 < s by omega) a b (by linarith only [pu])
  have u : 2*p ≤ 1/2 := by linarith only [pu]
  obtain ⟨Y,e⟩ := inverse_of_close (w.trans_lt (by linarith only [u]))
  obtain ⟨z,m,q⟩ := tests c e hs
  have t := fun δ : ℝ => r V (star V) Y s z p δ c ((norm_star V).trans_le c)
    e m lo hi pn pu q
  unfold flatPrice
  rw [add_mul]
  by_cases pp : 0 < p
  · have f := t (2*p) (by positivity) u w
    rwa [flatSmall,show 2*(2*p) = 4*p by ring] at f
  have eq := le_antisymm (le_of_not_gt pp) pn
  rw [show (4*p)^(J+1) = 0 by simp [eq],mul_zero,mul_zero,add_zero]
  apply close_endpoint (K := flatBound k L) (j := J) (by unfold flatBound; positivity)
  intro δ dp db
  have f := t δ dp db (w.trans (by rw [eq,mul_zero]; exact dp.le))
  simpa [flatSmall,eq] using f


theorem parameters_cost (v : Parameters N k U L J) :
    264978*(k*L)+2*J ≤ 264980*(k*L) ∧
    2^J * flatBound k L ≤ ceilingCost k L ∧ flatPrice k L ≤ ceilingCost k L := by
  have kl : k ≤ k*L := Nat.le_mul_of_pos_right k v.lp
  have j := v.jet
  have a : (J:ℝ) ≤ ↑(k*L) := by exact_mod_cast (show J ≤ k*L by omega)
  have b : (1:ℝ) ≤ ↑(k*L) := by exact_mod_cast (show 1 ≤ k*L by have := v.kp; omega)
  have s := flat_cost v.kp v.lp
  have q : 0 ≤ flatBound k L := by unfold flatBound; positivity
  unfold ceilingCost
  refine ⟨by omega,?_,?_⟩
  · have w := base_exp (x := 2) (y := 1) (by norm_num) (by norm_num) J
    apply (mul_le_mul w s q (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [a]
  unfold flatPrice
  have h : Real.exp (140789*(↑(k*L):ℝ)) ≤ Real.exp (273281*(↑(k*L):ℝ)) := by
    rw [Real.exp_le_exp]; linarith only [b]
  apply (add_le_add h s).trans
  rw [← two_mul]
  have e : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [b]


theorem contraction_test (v : Parameters N k U L J) (h : k+1 ≤ N) :
    ∃ P : MvPolynomial (Cells N) ℂ, P.totalDegree ≤ 264980*(k*L) ∧
      eval (inputs 1 1) P = 1 ∧
      (∀ V : Mat N, ‖V‖ ≤ 1 → ‖eval (inputs V (star V)) P‖ ≤ ceilingCost k L) ∧
      ∀ (V : Mat N) (s : ℕ) (p : ℝ), ‖V‖ ≤ 1 → 1 < s → s ≤ U →
        0 ≤ p → p ≤ 1/4 → Tests V s p →
        ‖eval (inputs V (star V)) P‖ ≤ ceilingCost k L * (4*p)^(J+1) := by
  obtain ⟨P,d,i,g,t⟩ := parameters_star v h
  obtain ⟨a,b,r⟩ := parameters_cost v
  refine ⟨P,d.trans a,i,fun V c => (g V c).trans b,?_⟩
  intro V s p c lo hi pn pu hs
  exact (t V s p c lo hi pn pu hs).trans
    (mul_le_mul_of_nonneg_right r (by positivity))

end Growth.DigitTest
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane

open Module Finset
open Growth.ScalarGrid.Compression
open Growth.DigitTest (Parameters)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

def SmallSum (r N : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range (r-1), f (i+1)) ≤ (N:ℝ)/2

theorem SmallSum.mono {r N : ℕ} {f g : ℕ → ℝ} (h : SmallSum r N f)
    (e : ∀ j, 0 < j → j < r → g j ≤ f j) : SmallSum r N g := by
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i hi
  have := mem_range.mp hi
  exact e (i+1) (by omega) (by omega)

theorem ceiling_mono {n k : ℕ} (nk : n ≤ k) (L : ℕ) : ceilingCost n L ≤ ceilingCost k L := by
  unfold ceilingCost
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_right _ nk)) (by norm_num)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {I : Type} {W : Submodule ℝ (I → ℝ)} {k U L H : ℕ}

theorem operator_digit (v : Parameters (finrank ℂ V) (finrank ℂ V-1) U L H) (kn : finrank ℂ V ≤ k)
    (X : I → End ℂ V) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : V, Degree W 1 (fun i => inner ℂ x (X i y)))
    (ctr : ∀ i x, ‖X i x‖ ≤ ‖x‖) :
    ∃ F : I → ℝ, F ∈ W^(264980*(k*L)) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ ceilingCost k L) ∧
      (∀ i, ∀ r : ℕ, 1 < r → r ≤ U → ∀ ξ : ℂ, ‖ξ‖ = 1 →
        ∀ p : ℝ, 0 ≤ p → p ≤ 1/4 →
        (∀ x, ‖(X i^r) x - ξ • x‖ ≤ p * ‖x‖) → SmallSum r (finrank ℂ V)
          (fun j => ‖LinearMap.trace ℂ V (X i ^ j)‖ + (finrank ℂ V:ℝ)*(j*p)) →
          |F i| ≤ ceilingCost k L * (4*p)^(H+1)) := by
  let b := stdOrthonormalBasis ℂ V
  let M := LinearMap.toMatrixOrthonormal b
  have cols (a c : Fin (finrank ℂ V)) : Degree W 1 (fun i => M (X i) a c) := by
    simp only [M,LinearMap.toMatrixOrthonormal_apply_apply]
    exact rows _ _
  have norm (i : I) : ‖M (X i)‖ ≤ 1 :=
    coordinates_bound b _ (by norm_num) (by simpa only [one_mul] using ctr i)
  obtain ⟨P,d,id,bnd,test⟩ := Growth.DigitTest.contraction_test v v.next.le
  have small := (Nat.sub_le (finrank ℂ V) 1).trans kn
  have ds := d.trans (Nat.mul_le_mul_left 264980 (Nat.mul_le_mul_right L small))
  have cb := ceiling_mono small L
  refine ⟨fun i => (MvPolynomial.eval (inputs (M (X i)) (star (M (X i)))) P).re,
    (jet_degree one _ (jet_columns (M := fun i => M (X i)) cols) P ds).re,?_,?_,?_⟩
  · intro i hi
    simp only [hi,map_one,star_one,id,Complex.one_re]
  · exact fun i => (Complex.abs_re_le_norm _).trans ((bnd _ (norm i)).trans cb)
  intro i r lo hi ξ hn p hp bp close small
  refine (Complex.abs_re_le_norm _).trans ((test _ r p (norm i) lo hi hp bp ⟨⟨ξ,hn,?_⟩,?_⟩).trans
    (mul_le_mul_of_nonneg_right cb (by positivity)))
  · have eq : (M (X i))^r - ξ • 1 = M (X i ^ r - ξ • 1) := by
      rw [map_sub,map_pow,map_smul,map_one]
    rw [eq]
    exact coordinates_bound b _ hp close
  simpa only [SmallSum,M,← map_pow,coordinates_trace] using small

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane

open Module Finset
open Growth.ScalarGrid.Compression
open Growth.DigitTest (Parameters)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type} {W : Submodule ℝ (I → ℝ)} {k U L H : ℕ} {J : End ℝ V}

theorem axis_digit (hj : ComplexAxis J)
    (v : ∀ N, 2*N = finrank ℝ V → Parameters N (N-1) U L H ∧ N ≤ k)
    (X : I → End ℝ V) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y, (fun i => ⟪X i x,y⟫) ∈ W)
    (c : ∀ i x, X i (J x) = J (X i x)) (ctr : ∀ i x, ‖X i x‖ ≤ ‖x‖) :
    ∃ F : I → ℝ, F ∈ W^(264980*(k*L)) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ ceilingCost k L) ∧
      (∀ i, ∀ r : ℕ, 1 < r → r ≤ U → ∀ ξ : ℂ, ‖ξ‖ = 1 →
        ∀ (p : ℝ) (δ : ℕ → ℝ), 0 ≤ p → p ≤ 1/4 →
        (∀ x, ‖(X i^r) x - (ξ.re • x + ξ.im • J x)‖ ≤ p * ‖x‖) →
        (∀ j : ℕ, 0 < j → j < r →
          |LinearMap.trace ℝ V (X i^j)| ≤ δ j ∧ |LinearMap.trace ℝ V (J * X i^j)| ≤ δ j) →
        (∀ N, 2*N = finrank ℝ V → SmallSum r N (fun j => δ j + (N:ℝ)*(j*p))) →
          |F i| ≤ ceilingCost k L * (4*p)^(H+1)) := by
  obtain ⟨sc,tow,a⟩ := module_exists hj
  have act : Acts J := a
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have eq := finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex] at eq
  choose Y y using fun i => lift act (X i) (c i)
  let _ := alongAxis hj act
  have cols (x z : V) : Degree W 1 (fun i => inner ℂ x (Y i z)) := by
    constructor
    · change (fun i => ⟪x,Y i z⟫) ∈ W^1
      simp only [pow_one,y,real_inner_comm _ x]
      exact rows z x
    · change (fun i => ⟪J x,Y i z⟫) ∈ W^1
      simp only [pow_one,y,real_inner_comm _ (J x)]
      exact rows z (J x)
  obtain ⟨inp,kn⟩ := v _ eq
  obtain ⟨F,w,d,b,t⟩ := operator_digit inp kn Y one cols (fun i z => by rw [y]; exact ctr _ _)
  refine ⟨F,w,?_,b,?_⟩
  · intro i id
    apply d
    ext z
    rw [y,id]
    rfl
  intro i r lo hi ξ hn p δ hp bp close small budget
  apply t i r lo hi ξ hn p hp bp
  · intro x
    rw [pow_lift (y i),act ξ]
    exact close x
  apply (budget _ eq).mono
  intro j jp jr
  apply add_le_add_left
  obtain ⟨p₁,p₂⟩ := small j jp jr
  rw [(lifted_traces act (y i) j).1,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at p₁
  rw [(lifted_traces act (y i) j).2,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at p₂
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [p₁,p₂])

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane

open Module Finset
open Growth.ScalarGrid.Compression
open Growth.DigitTest (Parameters)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type} {W : Submodule ℝ (I → ℝ)} {k U L H : ℕ} {J : End ℝ V}

theorem real_digit (hj : ComplexAxis J ∨ J = 0)
    (v : ∀ N, finrank ℝ V ≤ 2*N → N ≤ finrank ℝ V → Parameters N (N-1) U L H ∧ N ≤ k)
    (X : I → End ℝ V) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y, (fun i => ⟪X i x,y⟫) ∈ W)
    (c : ∀ i x, X i (J x) = J (X i x)) (ctr : ∀ i x, ‖X i x‖ ≤ ‖x‖) :
    ∃ F : I → ℝ, F ∈ W^(264980*(k*L)) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ ceilingCost k L) ∧
      (∀ i, ∀ r : ℕ, 1 < r → r ≤ U → ∀ ξ : ℂ, ‖ξ‖ = 1 → (J = 0 → ξ.im = 0) →
        ∀ (p : ℝ) (δ : ℕ → ℝ), 0 ≤ p → p ≤ 1/4 →
        (∀ x, ‖(X i^r) x - (ξ.re • x + ξ.im • J x)‖ ≤ p * ‖x‖) →
        (∀ j : ℕ, 0 < j → j < r →
          |LinearMap.trace ℝ V (X i^j)| ≤ δ j ∧ |LinearMap.trace ℝ V (J * X i^j)| ≤ δ j) →
        (∀ N, finrank ℝ V ≤ 2*N → N ≤ finrank ℝ V →
          SmallSum r N (fun j => 2*δ j + (N:ℝ)*(j*p))) →
          |F i| ≤ ceilingCost k L * (4*p)^(H+1)) := by
  rcases hj with hj|hj
  · obtain ⟨F,w,d,b,t⟩ := axis_digit hj (fun N e => v N e.ge (by omega)) X one rows c ctr
    refine ⟨F,w,d,b,?_⟩
    intro i r lo hi ξ hn _ p δ hp bp close small budget
    apply t i r lo hi ξ hn p δ hp bp close small
    intro N e
    apply (budget N e.ge (by omega)).mono
    intro j jp jr
    have z := (abs_nonneg _).trans (small j jp jr).1
    linarith only [z]
  subst J
  have dims (N) (e : 2*N = finrank ℝ (Twice V)) :
      Parameters N (N-1) U L H ∧ N ≤ k := by
    rw [twice_dim] at e
    apply v <;> omega
  obtain ⟨F,w,d,b,t⟩ := axis_digit exchange_axis dims (fun i => twice (X i)) one
    (double_rows rows) (fun i => twice_swap (X i)) (fun i => twice_contract (ctr i))
  refine ⟨F,w,?_,b,?_⟩
  · intro i m
    apply d
    rw [m,twice_one]
  intro i r lo hi ξ hn re p δ hp bp close small budget
  apply t i r lo hi ξ hn p (fun j => 2*δ j) hp bp
  · intro x
    rw [twice_pow,re rfl,zero_smul,add_zero]
    apply twice_return hp _ x
    intro y
    simpa using close y
  · intro j jp jr
    rw [twice_pow,twice_trace,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),twice_mixed,abs_zero]
    have z := (abs_nonneg _).trans (small j jp jr).1
    exact ⟨mul_le_mul_of_nonneg_left (small j jp jr).1 (by norm_num),by positivity⟩
  intro N e
  rw [twice_dim] at e
  exact budget N (by omega) (by omega)

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane

open Module Finset
open Growth.ScalarGrid.Compression
open Growth.DigitTest (Parameters)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {d k N r U L H : ℕ} {η : ℝ} {δ : ℕ → ℝ}

def digitLoss (k U L H : ℕ) (η : ℝ) := ceilingCost k L * (4*(U*η+η))^(H+1)

structure DigitCost (d k U L H : ℕ) (η : ℝ) : Prop where
  fit : ∀ N, d ≤ 4*N → N ≤ d → Parameters N (N-1) U L H ∧ N ≤ k
  shift : 0 ≤ η
  tiny : U*η+η ≤ 1/4
  sum : (U:ℝ)*(U*(U*η+η)) ≤ 1/1000

theorem DigitCost.ledger (a : DigitCost d k U L H η) (hi : r ≤ U)
    (low : d ≤ 4*N) (bound : (∑ i ∈ range (r-1), δ (i+1)) ≤ 1/40) :
    SmallSum r N (fun j => 2*(d*(r*η+δ j)) + (N:ℝ)*(j*(r*η+η))) := by
  let p := U*η+η
  have w := a.shift
  have n : 0 ≤ p := by unfold p; positivity
  have close : r*η+η ≤ p := by unfold p;gcongr
  have usa : (↑(r-1):ℝ) ≤ (U:ℝ) := by exact_mod_cast (by omega : r-1 ≤ U)
  have x : (∑ _i ∈ range (r-1), (r:ℝ)*η) ≤ 1/1000 := by
    rw [sum_const,nsmul_eq_mul,card_range]
    refine le_trans ?_ a.sum
    exact mul_le_mul usa (mul_le_mul (Nat.cast_le.mpr hi)
      ((le_add_of_nonneg_left (by positivity : 0 ≤ (U:ℝ)*η))) w
      (Nat.cast_nonneg _)) (by positivity) (Nat.cast_nonneg _)
  have y : (∑ i ∈ range (r-1), (↑(i+1):ℝ)*(r*η+η)) ≤ 1/1000 := by
    refine le_trans (b:=∑ _i ∈ range (r-1), (U:ℝ)*p) (sum_le_sum ?_) ?_
    · intro i h
      have ii := mem_range.mp h
      have u : i+1 ≤ U := by omega
      exact mul_le_mul (Nat.cast_le.mpr u) close (by positivity) (Nat.cast_nonneg _)
    rw [sum_const,nsmul_eq_mul,card_range]
    exact (mul_le_mul_of_nonneg_right usa (mul_nonneg (Nat.cast_nonneg _) n)).trans a.sum
  have first := mul_le_mul_of_nonneg_left (add_le_add x bound) (Nat.cast_nonneg (α:=ℝ) d)
  have second := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) N)
  have rat : (d:ℝ) ≤ 4*N := by exact_mod_cast low
  unfold SmallSum
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_add_distrib]
  linarith only [first,second,rat,Nat.cast_nonneg (α:=ℝ) N]

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane

open Module Finset
open Growth.ScalarGrid.Compression
open Growth.DigitTest (Parameters)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {k L Q H : ℕ} {η ε δ : ℝ}

def DigitMoments (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E) (r : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → j < r →
    |tau (P.starProjection * op (V^j))| ≤ δ j ∧
    |tau (J * P.starProjection * op (V^j))| ≤ δ j

omit [Nontrivial P] in
theorem digit_moments {V : Rot E} {δ : ℕ → ℝ} {j r : ℕ} (h : Shift P V η)
    (s : Preserves P J) (a : ScalarList J K) (b : DigitMoments P J V r δ)
    (jp : 0 < j) (jr : j < r) :
    |LinearMap.trace ℝ P (pack P (op V)^j)| ≤ (finrank ℝ E:ℝ)*(r*η+δ j) ∧
    |LinearMap.trace ℝ P (pack P J * pack P (op V)^j)| ≤ (finrank ℝ E:ℝ)*(r*η+δ j) := by
  rcases b j jp jr with ⟨p,q⟩
  constructor
  · have c : Preserves P 1 := fun _ => rfl
    have w := compressed_trace (δ := δ j) h c (fun _ => le_rfl) jr.le (by rw [one_mul]; exact p)
    rwa [pack_one,one_mul] at w
  · have g (x : E) : ‖J x‖ ≤ ‖x‖ := by
      rcases a with ⟨k,_⟩ | ⟨i,_⟩ | ⟨i,_⟩
      · rw [k,zero_apply,norm_zero]
        exact norm_nonneg _
      · exact (imaginary_orthogonal i x).1.le
      · exact (imaginary_orthogonal i x).1.le
    exact compressed_trace h s g jr.le q

def DigitNear (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E) (Q : ℕ)
    (η : ℝ) : Prop :=
  ∃ r : ℕ, 1 < r ∧ r ≤ Q ∧ Shift P V η ∧ ScalarOn P J V r η ∧
    ∃ δ : ℕ → ℝ, DigitMoments P J V r δ ∧ (∑ i ∈ range (r-1), δ (i+1)) ≤ 1/40

theorem compress_digit (s : ScalarList J K) (h : Preserves P J)
    (X : I → Rot E) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (X i) x,y⟫) ∈ W)
    (c : ∀ i x, op (X i) (J x) = J (op (X i) x))
    (count : finrank ℝ E ≤ 2*finrank ℝ P)
    (b : DigitCost (finrank ℝ E) k Q L H η) :
    ∃ F : I → ℝ, F ∈ W^(264980*(k*L)) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ ceilingCost k L) ∧
      (∀ i, DigitNear P J (X i) Q η → |F i| ≤ digitLoss k Q L H η) := by
  let Y i := pack P (op (X i))
  have fit : ∀ N, finrank ℝ P ≤ 2*N → N ≤ finrank ℝ P →
      Parameters N (N-1) Q L H ∧ N ≤ k := by
    intro N low high
    exact b.fit N (by omega) (high.trans P.finrank_le)
  obtain ⟨F,w,a,bc,t⟩ := real_digit (pack_scalar h s) fit Y one (packed_rows rows)
    (fun i => pack_commutes h (c i)) (fun i => pack_contract (X i))
  refine ⟨F,w,?_,bc,?_⟩
  · intro i m
    apply a
    simp only [Y,m,map_one,pack_one]
  intro i near
  obtain ⟨r,lo,lr,shift,ret,δ,small,ok⟩ := near
  obtain ⟨ξ,n,v,z⟩ := ret
  have w₀ := b.shift
  have ld : r*η+η ≤ Q*η+η := by gcongr
  have cc : 0 ≤ ceilingCost k L := (Real.exp_pos _).le
  apply le_trans (t i r lo lr ξ n (fun eq => v (real_axis h s eq)) (r*η+η)
    (fun j => finrank ℝ E*(r*η+δ j)) (by positivity) (ld.trans b.tiny)
    (packed_return shift h z) (fun _ jp jr => digit_moments shift h s small jp jr) _)
  · unfold digitLoss
    gcongr
  intro N lo _hi
  exact b.ledger lr (by omega) ok


theorem digit_matrix (s : ScalarList J K) (h : Preserves P J)
    (f : I → Rot E) (c : ∀ i j, Commute J (op ((f i)⁻¹ * f j)))
    (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (count : finrank ℝ E ≤ 2*finrank ℝ P) (budget : DigitCost (finrank ℝ E) k Q L H η) :
    ∃ T : I → I → ℝ, (∀ i, T i ∈ W^(264980*(k*L))) ∧
      (∀ i, T i i = 1) ∧ (∀ i j, |T i j| ≤ ceilingCost k L) ∧
      (∀ i j, DigitNear P J ((f i)⁻¹*f j) Q η → |T i j| ≤ digitLoss k Q L H η) := by
  have coord (i : I) (x y : E) : (fun j => ⟪op ((f i)⁻¹*f j) x,y⟫) ∈ W := by
    have e (j : I) : ⟪op ((f i)⁻¹*f j) x,y⟫ = ⟪op (f j) x,op (f i) y⟫ := by
      rw [map_mul,←ContinuousLinearMap.adjoint_inner_left,counit]
      rfl
    simp_rw [e]
    exact rows x (op (f i) y)
  have center (i j : I) (x : E) : op ((f i)⁻¹*f j) (J x) = J (op ((f i)⁻¹*f j) x) :=
    DFunLike.congr_fun (c i j).eq.symm x
  choose T mem diag bound hit using fun i => compress_digit s h (fun j => (f i)⁻¹*f j)
    one (coord i) (center i) count budget
  refine ⟨T,mem,fun i => diag i i (inv_mul_cancel _),bound,?_⟩
  exact hit

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 190000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey

open Front

def digitPrecision (t : ℕ) : ℝ := (tower t 25780000)⁻¹

theorem digit_polynomial (big : 120000000 ≤ t) {n j : ℕ} (e : n ≤ 120000000) (order : 2 ≤ j) :
    (t:ℝ)^n ≤ tower t j := by
  have a : t^n ≤ 2^(t^j) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self : t < 2^t).le n).trans ?_
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    refine (Nat.mul_le_mul_left t (e.trans big)).trans ?_
    rw [←sq]
    exact Nat.pow_le_pow_right (by omega) order
  unfold tower
  exact_mod_cast a

theorem digit_error (big : 120000000 ≤ t) :
    4*(((t^19710000:ℕ):ℝ)*digitPrecision t+digitPrecision t) ≤ (tower t 25779999)⁻¹ := by
  have tp : (8:ℝ) ≤ t := by exact_mod_cast (by omega : 8 ≤ t)
  have one : (1:ℝ) ≤ (t:ℝ)^19710000 := one_le_pow₀ (by linarith)
  rw [Nat.cast_pow,←add_one_mul,←mul_assoc,digitPrecision]
  apply charge_step (i:=25779999) (by omega)
  refine le_trans (b := (t:ℝ)^(19710000+1)) ?_ (digit_polynomial big (by decide) (by decide))
  rw [pow_succ' (t:ℝ) 19710000]
  have a := mul_le_mul_of_nonneg_right tp (by positivity : 0 ≤ (t:ℝ)^19710000)
  linarith only [one,a]

theorem digit_errors (big : 120000000 ≤ t) :
    ((t^19710000:ℕ):ℝ)*(↑(t^19710000:ℕ)*(↑(t^19710000:ℕ)*digitPrecision t+digitPrecision t)) ≤
      1/1000 := by
  let u := (t:ℝ)^19710000
  have tp : (2000:ℝ) ≤ t := by exact_mod_cast (by omega : 2000 ≤ t)
  have one : (1:ℝ) ≤ u := one_le_pow₀ (by linarith)
  simp only [Nat.cast_pow]
  change u*(u*(u*digitPrecision t+digitPrecision t)) ≤ _
  have e : 1000*(u+1) ≤ (t:ℝ)^19710001 := by
    rw [pow_succ' (t:ℝ) 19710000]
    have a := mul_le_mul_of_nonneg_right tp (by positivity : 0 ≤ u)
    change 1000*(u+1) ≤ (t:ℝ)*u
    linarith only [one,a]
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 1000)]
  rw [show 1000*(u*(u*(u*digitPrecision t+digitPrecision t))) =
      u*u*(1000*(u+1))*(tower t 25780000)⁻¹ by unfold digitPrecision;ring,
    mul_inv_le_iff₀ (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ u*u)).trans ?_
  unfold u
  rw [←pow_add,←pow_add]
  exact digit_polynomial big (by decide) (by decide)

theorem digit_budget (big : 120000000 ≤ t) (low : t^74499000 < d) (dim : d ≤ t^78165500) :
    DigitCost d d (t^19710000) (t^1000) (d/t^25000000) (digitPrecision t) := by
  refine ⟨fun _ x y => ⟨Growth.DigitTest.grade big low dim x y,y⟩,
    (inv_pos.mpr (tower_pos _ _)).le,?_,digit_errors big⟩
  linarith only [(digit_error big).trans (inv_le_one_of_one_le₀ (tower_ge_one _ _))]

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 190000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey

open Front

theorem digit_ceiling (d : ℕ) (big : 6000001 ≤ t) :
    ceilingCost d (t^1000) ≤ tower t 1001 ^ d := by
  have e : Real.exp 1 ≤ (2:ℝ)^2 := by
    have v := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    have w := pow_le_pow_left₀ (Real.exp_pos _).le v 2
    rw [←Real.exp_nat_mul] at w
    norm_num at w
    norm_num
    exact w
  have x : 2*(273282*(d*t^1000)) ≤ t^1001*d := by
    rw [←mul_assoc]
    refine (Nat.mul_le_mul (by omega : 2*273282 ≤ t) (le_refl (d*t^1000))).trans_eq ?_
    rw [mul_left_comm,←pow_succ',mul_comm d]
  unfold ceilingCost tower
  rw [show 273282*(↑(d*t^1000):ℝ) = (↑(273282*(d*t^1000):ℕ):ℝ) by norm_cast,←Real.exp_one_pow]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le e _).trans ?_
  rw [←pow_mul,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) x

theorem digit_signal (big : 120000000 ≤ t) (d : ℕ) :
    digitLoss d (t^19710000) (t^1000) (d/t^25000000) (digitPrecision t) ≤
      invPower (t^27) 11^(d*(t^27)^10000) := by
  have B : 6000001 ≤ t := by omega
  have p : 0 < digitPrecision t := inv_pos.mpr (tower_pos _ _)
  have c : 0 ≤ ceilingCost d (t^1000) := (Real.exp_pos _).le
  have a : 0 < invPower (t^27) 11 := inv_pos.mpr (power_pos
    (B.trans (Nat.le_self_pow (by decide) _)) _)
  unfold digitLoss
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (digit_error big) _) c).trans ?_
  have u := tower_pos t 25779999
  rw [inv_pow,mul_inv_le_iff₀ (by positivity),←inv_mul_le_iff₀ (by positivity),←inv_pow]
  have v : (invPower (t^27) 11)⁻¹ ≤ tower t 3 := by
    rw [invPower,inv_inv,power,←pow_mul,Nat.cast_pow]
    exact natural_bound B _ (by decide)
  have l : (invPower (t^27) 11)⁻¹ ^ (d*(t^27)^10000) ≤ tower t 270003 ^ d := by
    rw [←pow_mul t 27,mul_comm d,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) v _).trans_eq (tower_raise t 3 270000)) _
  have q := (digit_ceiling d B).trans (pow_le_pow_left₀ (tower_pos _ _).le
    (tower_mono B (by decide : 1001 ≤ 270003)) d)
  refine (mul_le_mul l q c (pow_nonneg (tower_pos _ _).le _)).trans ?_
  rw [←mul_pow]
  refine (pow_le_pow_left₀ (by have := tower_pos t 270003; positivity)
    ((tower_join B 270003).trans (tower_mono B (by decide : 270003+1 ≤ 400000))) d).trans ?_
  rw [tower,tower,←pow_mul,←pow_mul,mul_comm _ d,mul_comm _ (d/t^25000000+1)]
  exact pow_le_pow_right₀ (by norm_num) (Growth.DigitTest.jet_price big d)

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 4000000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front
set_option exponentiation.threshold 4000000000


theorem digit_card [Fintype I] (big : 120000000 ≤ t)
    (s : ScalarList J K) (h : Preserves P J) (f : I → Rot E)
    (c : ∀ i j, Commute J (op ((f i)⁻¹*f j)))
    (count : finrank ℝ E ≤ 2*finrank ℝ P)
    (low : t^74499000 < finrank ℝ E) (dim : finrank ℝ E ≤ t^78165500)
    (all : ∀ i j, i ≠ j → DigitNear P J ((f i)⁻¹*f j) (t^19710000) (digitPrecision t)) :
    Fintype.card I ≤ 2^(finrank ℝ E*t^270108) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have tp : 0 < t := by omega
  have b : 6000001 ≤ t^27 := le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)
  have lim : finrank ℝ E ≤ (t^27)^3000001 := by
    rw [←pow_mul]
    exact dim.trans (Nat.pow_le_pow_right tp (by decide))
  have sz : finrank ℝ ℝ ≤ finrank ℝ E*(t^27)^10000 := by
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (by positivity)
  have deg : 264980*(finrank ℝ E*t^1000) ≤ finrank ℝ E*(t^27)^100 := by
    rw [←pow_mul,mul_left_comm]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_right _ (by omega : 264980 ≤ t)).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right tp (by decide)
  have room : 2+100 ≤ 10000 := by decide
  have sm := filter_small (i:=10) b dp lim sz deg room le_rfl (by omega)
  have price := filter_price b dp lim sz deg room le_rfl (by decide)
  rw [←pow_mul t 27 (10000+4)] at price
  apply le_trans _ price
  apply row_rank f _ sm
  intro W one rows
  obtain ⟨T,mem,diag,_,hit⟩ := digit_matrix s h f c one rows count (digit_budget big low dim)
  exact ⟨T,mem,diag,fun i j ne => (hit i j (all i j ne)).trans (digit_signal big _)⟩

omit [Nontrivial P] in
theorem digit_pigeonhole (big : 120000000 ≤ t)
    (s : ScalarList J K) (h : Preserves P J) (S : Finset I) (f : I → Rot E)
    (c : ∀ i ∈ S, ∀ j ∈ S, Commute J (op ((f i)⁻¹*f j)))
    (count : finrank ℝ E ≤ 2*finrank ℝ P)
    (low : t^74499000 < finrank ℝ E) (dim : finrank ℝ E ≤ t^78165500)
    (large : 2^(finrank ℝ E*t^270108) < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ DigitNear P J ((f i)⁻¹*f j) (t^19710000) (digitPrecision t) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have : Nontrivial P := finrank_pos_iff.mp (show 0 < finrank ℝ P by omega)
  by_contra! all
  have a := digit_card big s h (fun x : S => f x)
    (fun i j => c i i.property j j.property) count low dim
    (fun i j ne => all i i.property j j.property (fun e => ne (Subtype.ext e)))
  rw [Fintype.card_coe] at a
  exact large.not_ge a

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 4000000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front
set_option exponentiation.threshold 4000000000


open Growth.DigitTest ContinuousLinearMap
variable {V : Rot E} {B : ℕ} {ρ : ℝ}

/-- Operator hypotheses at a single common projection. -/
structure DigitData (P : Submodule ℝ E) (J : E →L[ℝ] E) (t : ℕ) (V : Rot E) : Prop where
  moves : Shift P V (digitPrecision t)
  sharp : ∀ i ≤ t^59130001, 1/100 < bias J (V^i) → 1-bias J (V^i) ≤ (1/100)^2
  scalar : ∀ i ≤ t^19710000, 1/100 < bias J (V^i) → ScalarOn P J V i (digitPrecision t)
  rough : ∀ a ≤ t^59130000, bias J (V^a) ≤ 1/100 → bias J ((V^a)^2) ≤ 1/100 →
    component P J V a ≤ invPower t 7300000
  fine : ∀ a ≤ t^39420000, ∀ j, 7068880 ≤ j → j ≤ 19710000 →
    (∑ i ∈ range (t^j), component P J V (a*(i+1))^2) ≤ (t:ℝ)^8505 →
    component P J V a ≤ invPower t (max 10875200 (j+100000))

/-- A high power has index divisible by the first high index, within the tested range. -/
theorem digit_divides (s : ScalarList J K) (rp : 0 < r) (rb : r ≤ B)
    (first : 1/100 < bias J (V^r))
    (early : ∀ j : ℕ, 0 < j → j < r → bias J (V^j) ≤ 1/100)
    (sharp : ∀ i ≤ B, 1/100 < bias J (V^i) → 1-bias J (V^i) ≤ (1/100)^2)
    (i : ℕ) (ib : i ≤ B) (hit : 1/100 < bias J (V^i)) : r ∣ i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases zero : i = 0
    · rw [zero]; exact dvd_zero r
    by_cases lo : i < r
    · exact False.elim (hit.not_ge (early i (by omega) lo))
    have v : 1-bias J ((V^r)⁻¹) ≤ (1/100)^2 := by
      rw [bias_reverse s]
      exact sharp r rb first
    have g := bias_step s (by norm_num) le_rfl (sharp i ib hit) v
    rw [show V^i*(V^r)⁻¹ = V^(i-r) by
      rw [mul_inv_eq_iff_eq_mul,←pow_add,Nat.sub_add_cancel (by omega)]] at g
    have sub := ih (i-r) (by omega) (by omega) g
    rw [←Nat.sub_add_cancel (by omega : r ≤ i)]
    exact dvd_add sub (dvd_refl _)

theorem convert_power (big : 120000000 ≤ t) {x : ℝ} (a : x ≤ invPower t j) :
    (t:ℝ)^j*x ≤ 1 := by
  have tp : 0 < t := by omega
  rw [invPower,power,Nat.cast_pow,←one_div,le_div_iff₀' (by positivity)] at a
  exact a

theorem DigitData.profile (s : ScalarList J K) (big : 120000000 ≤ t)
    (base : divisorBase ≤ t) (w : DigitData P J t V)
    (lo : 0 < r) (hi : r ≤ t^19710000) (first : 1/100 < bias J (V^r))
    (early : ∀ j : ℕ, 0 < j → j < r → bias J (V^j) ≤ 1/100) :
    Profile t r (component P J V) := by
  have tp : 0 < t := by omega
  have rb := hi.trans (Nat.pow_le_pow_right tp (by decide : 19710000 ≤ 59130001))
  refine ⟨base,lo,hi,component_unit s P V,?_,?_⟩
  · intro a ha h
    have q (i : ℕ) (ip : 0 < i) (it : i ≤ 2) : bias J (V^(a*i)) ≤ 1/100 := by
      have e := Nat.mul_le_mul ha (it.trans (by omega : 2 ≤ t))
      rw [←pow_succ] at e
      apply le_of_not_gt
      intro bad
      have dv := (period_test (r:=r) (a:=a) (i:=i) lo).mpr
        (digit_divides s lo rb first early w.sharp _ e bad)
      exact h.not_ge ((Nat.le_of_dvd ip dv).trans it)
    apply convert_power big
    apply w.rough a ha
    · simpa only [mul_one] using q 1 (by decide) (by decide)
    · rw [←pow_mul];exact q _ (by decide) le_rfl
  intro a ha j jl jh _ g
  exact convert_power big (w.fine a ha j jl jh g)

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 4000000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front
set_option exponentiation.threshold 4000000000


open Growth.DigitTest ContinuousLinearMap
variable {V : Rot E} {B : ℕ} {ρ : ℝ}

theorem DigitData.near (s : ScalarList J K) (big : 120000000 ≤ t)
    (base : divisorBase ≤ t) (w : DigitData P J t V)
    (rk : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (small : bias J V ≤ 1/100)
    (hit : Resonance J (t^19710000) V) :
    DigitNear P J V (t^19710000) (digitPrecision t) := by
  let ix := (Icc 1 (t^19710000)).filter (fun i => 1/100 < bias J (V^i))
  have ne : ix.Nonempty := by
    obtain ⟨j,hj,g⟩ := hit
    exact ⟨j,mem_filter.mpr ⟨hj,g⟩⟩
  let r := ix.min' ne
  obtain ⟨hr,h⟩ := mem_filter.mp (show r ∈ ix from min'_mem ix ne)
  obtain ⟨rp,rq⟩ := mem_Icc.mp hr
  have first : 1 < r := lt_of_le_of_ne rp (by
    intro e; rw [←e,pow_one] at h;exact h.not_ge small)
  have early : ∀ j : ℕ, 0 < j → j < r → bias J (V^j) ≤ 1/100 := by
    intro j jp jr
    exact le_of_not_gt fun g => jr.not_ge (min'_le ix j (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨jp,by omega⟩,g⟩))
  have profile := w.profile s big base rp rq h early
  refine ⟨r,first,rq,w.moves,w.scalar _ rq h,component P J V,
    fun _ _ _ => ⟨le_max_left _ _,le_max_right _ _⟩,profile.total ?_⟩
  intro i ip hi
  exact component_half s big rk (early i ip (by omega))

theorem digit_avoids_returns (big : 120000000 ≤ t) (base : divisorBase ≤ t)
    (s : ScalarList J K) (h : Preserves P J) (S : Finset I) (f : I → Rot E)
    (c : ∀ i ∈ S, ∀ j ∈ S, Commute J (op ((f i)⁻¹*f j)))
    (thin : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → bias J ((f i)⁻¹*f j) ≤ 1/100)
    (control : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → DigitData P J t ((f i)⁻¹*f j))
    (rk : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (low : t^74499000 < finrank ℝ E) (dim : finrank ℝ E ≤ t^78165500)
    (large : 2^(finrank ℝ E*t^270108) < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ Resonance J (t^19710000) ((f i)⁻¹*f j) := by
  have count : finrank ℝ E ≤ 2*finrank ℝ P := by
    have w : 2 ≤ t^70000 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) _)
    have o := (Nat.mul_le_mul_left (finrank ℝ Pᗮ) w).trans rk
    have u := P.finrank_add_finrank_orthogonal
    omega
  obtain ⟨i,a,j,b,ne,miss⟩ := digit_pigeonhole big s h S f c count low dim large
  exact ⟨i,a,j,b,ne,fun hit => miss ((control i a j b ne).near s big base rk
    (thin i a j b ne) hit)⟩

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
@[expose] public section
namespace Growth.DigitBudget

def gain (j : Nat) := (30*j - 27188000) / 22 - 65000
def step (k m o w : Nat) : Prop :=
  2*k+1001 ≤ w+m ∧ 2*min k o+1001 ≤ 11000000+m ∧
  4*min k 4617000+3001 ≤ 15150000+m ∧ (m = 0 ∨ 4 ≤ m)

def schedule (o w : Nat) : List Nat → Prop
| k :: m :: l => step k m o w ∧ schedule o w (m::l)
| [k] => k = 0
| [] => False

theorem budget (e j : Nat) (lo : 74499000 < e) (hi : e ≤ 78165500)
    (low : 7068880 ≤ j) (high : j ≤ 19710000) :
    let x := e + 10000 - j
    let g := gain j
    let b := 27180000 - g
    let z := g + 5000
    (x+1)*1090911 ≤ 3000000*26121270 ∧
    (x+1)*4090940 ≤ 3000000*(e+b) ∧ 53000000 ≤ e+b ∧ 3000000 ≤ x ∧
    4 ≤ b ∧ (g+42)*8000 ≤ z*7999 ∧ z+1 ≤ 25885770 ∧ z+(b+4)+1 ≤ 27187900 ∧
    2*(max 10875200 (j+100000))+1 ≤ g+(14600000-4)+2 := by
  dsimp only [gain]
  omega

theorem fixed (e : Nat) (lo : 74499000 < e) (hi : e ≤ 78165500)
    (j g : Nat) (row : (j=20277000 ∧ g=25800000) ∨ (j=19710000 ∧ g=25500000) ∨
      (j=9234000 ∧ g=11000000) ∨ (j=12150000 ∧ g=15150000)) :
    let x := e + 10000 - j
    let b := 27180000 - g
    let z := g + 5000
    (x+1)*1090911 ≤ 3000000*26121270 ∧
    (x+1)*4090940 ≤ 3000000*(e+b) ∧ 53000000 ≤ e+b ∧ 3000000 ≤ x ∧
    4 ≤ b ∧ (g+42)*8000 ≤ z*7999 ∧ z+1 ≤ 25885770 ∧ z+(b+4)+1 ≤ 27187900 := by
  dsimp only
  omega

theorem rebase :
    8*78165500 = 23*27188000 ∧
    3000001*27187999 ≤ 74767000*1090911 ∧
    3000001*101955512 ≤ 74767000*4090936 ∧
    4090941*101955000 ≤ 101955512*4090936 ∧
    4138890*1090911 ≤ 3000000*1505091 ∧
    4138890*4090940 ≤ 3000000*(4138889+1505091+4) ∧
    (4138889+1505091+5)*4090936 ≤ (4138889+1505091)*4090940 ∧
    18*4138889 = 74500002 ∧ 18*1505091 = 27091638 ∧
    74500002+18*1505092+3741504+1 ≤ 78165500+27187900 ∧
    2606*2999941 ≥ 100*78165500 ∧ 2607*5014624 ≤ 100*130800000 ∧
    2607*1013300 ≤ 100*27187999 ∧
    105354013*5014584 ≤ 105353500*5014624 ∧
    2*78165500+28000001 < 8000*23100 ∧ 8002*23100 ≤ 6*78165500 := by decide

theorem late :
    27*450128+1+14600000+1 < 27187900 ∧ 27*450000 = 12150000 ∧
    2*(2*7300000+1000)+1 ≤ 15150000+(14600000-4)+2 ∧
    schedule 6075000 15150000 [14600000,14100000,13100000,11100000,7100000,3500000,0] := by
  simp only [schedule,step]
  decide

def rowConditions (v d r s z b l i : Nat) : Prop :=
  let e := d-26945000
  let u := d-53910000
  74499000 ≤ v ∧ d ≤ 78165500 ∧ 26168770 ≤ s ∧ s - 283000 ≥ 25885770 ∧
  e+26000000 < v ∧ e-300 < 52000000 ∧ r-e+100001 ≤ s ∧
  u+1+(e+50000) < v ∧ 2*e < v+27000000 ∧
  12182000+12212000 ≤ 27187000 ∧ 2*27000001+1500 ≤ 12197000+v ∧
  z*(b-1) ≥ 100*d ∧ (z+1)*3420 < 100*12182000 ∧
  z*518560 ≥ 100*(s-28833) ∧ (z+1)*518560 ≤ 100*(s-10000) ∧
  30*2011799+12166000 < v ∧ d-12165999 ≤ 33*2011799 ∧
  30*488201 > 12166000 ∧ 33*288201 < 12165999 ∧
  27*l ≥ d ∧ 1006791 ≤ l ∧ l < 1006791+2*i ∧ l ≤ 3000001 ∧
  2+250000+751000+19 ≤ 1006791 ∧ 27*751000 = 20277000 ∧
  25000000+1+400000 ≤ 25780000 ∧
  4927500*4 = 19710000 ∧ 5*4927500+1 < 25000000 ∧
  450000+25190000+5 < 27187900

theorem row37 :
    rowConditions 74499000 75420000 74425000 26168770 5041 1496133 2793334 893272 ∧
    27*(893272+2)+1 = 24118399 ∧
    step 24118399 22440000 10138500 25800000 ∧
    22440000 ≤ 25190000 ∧
    schedule 9855000 25500000 [22440000,19390000,13290000,8720000,6450000,3330000,0] := by
  simp only [schedule,step,rowConditions]
  repeat' first | apply And.intro | decide

theorem row38 :
    rowConditions 75419000 76340000 75345000 26168940 5041 1514384 2827408 910309 ∧
    27*(910309+2)+1 = 24578398 ∧
    step 24578398 23360000 10138500 25800000 ∧
    23360000 ≤ 25190000 ∧
    schedule 9855000 25500000 [23360000,21230000,16970000,8720000,6450000,3330000,0] := by
  simp only [schedule,step,rowConditions]
  repeat' first | apply And.intro | decide

theorem row39 :
    rowConditions 76339000 77260000 76265000 26169110 5041 1532634 2861482 927346 ∧
    27*(927346+2)+1 = 25038397 ∧
    step 25038397 24280000 10138500 25800000 ∧
    24280000 ≤ 25190000 ∧
    schedule 9855000 25500000 [24280000,23070000,20650000,15810000,8720000,6450000,3330000,0] := by
  simp only [schedule,step,rowConditions]
  repeat' first | apply And.intro | decide

theorem row40 :
    rowConditions 77259000 78165500 77185000 26183780 5044 1549674 2895019 944115 ∧
    27*(944115+2)+1 = 25491160 ∧
    step 25491160 25190000 10138500 25800000 ∧
    25190000 ≤ 25190000 ∧
    schedule 9855000 25500000 [25190000,24890000,24290000,23090000,20690000,15890000,8720000,6450000,3330000,0] := by
  simp only [schedule,step,rowConditions]
  repeat' first | apply And.intro | decide

end Growth.DigitBudget
end
