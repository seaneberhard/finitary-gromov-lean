/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PowerGap.Cap
public import PowerGap.PilotPrelude
public import PowerGap.RankPacking
public import PowerGap.ShorterPilotTwoAscents
public import PowerGap.ShorterRankStop
public import PowerGap.StrongStages
public import PowerGap.TightRound

/-! Use successive disjoint intervals of word lengths. Each is long enough to pay for its own net entirely from the covering hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter.Pilot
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

theorem no_design (t : ℕ) : ¬ DesignBlock t := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_,_,_,d⟩
  exact two_ascents p d (w := 48649) (by decide) (by decide) (by decide)

/-- An asymmetric packing bound, with no induction on the dimension. -/
theorem projected_packing {T u m : ℕ} (scale : divisorBase ≤ T) (le : T ≤ u)
    (mp : 0 < m) (dim : m ≤ T^300001) :
    CoveredProducts (2^(T^76800)) m (2^(m*u^264899)) (u^564904) := by
  have b : 6000001 ≤ T := divisorBase_start.trans scale
  intro F _ _ _ _ W B
  exact rank_scale mp dim b le
    (no_ready (b.trans le) (scale.trans le) (fun r => no_design u (design_block r))) W B

end Sketch
end BGT.Gap.Power.Rotations.Shorter.Pilot
end

/-! A smaller average gcd loss at an explicit larger starting parameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 25000000

theorem cutoff_exists : ∃ x : ℕ, x = 2^4050 := ⟨_,rfl⟩
def primeCutoff : ℕ := Classical.choose cutoff_exists
theorem primeCutoff_eq : primeCutoff = 2^4050 := Classical.choose_spec cutoff_exists

/-- Keep the very large but explicit threshold out of kernel reduction. -/
theorem base_exists : ∃ x : ℕ, x = 6000001 + 2^primeCutoff := ⟨_,rfl⟩

def divisorBase : ℕ := Classical.choose base_exists

theorem divisorBase_eq : divisorBase = 6000001 + 2^primeCutoff :=
  Classical.choose_spec base_exists

theorem divisorBase_start : 6000001 ≤ divisorBase :=
  divisorBase_eq.symm ▸ Nat.le_add_right _ _

namespace Spectrum

theorem dividend_factor {p : ℕ} (prime : 2 ≤ p) (a : ℕ) :
    (a+1)^4050 ≤ (if p < primeCutoff then 2^48600 else 1) * p^a := by
  split
  · let r := a/4050
    have low : a+1 ≤ 2^12*2^r := by
      have u : a+1 ≤ 4050 * (r+1) := by unfold r; omega
      exact u.trans (Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self (n := r)))
    refine (Nat.pow_le_pow_left low 4050).trans ?_
    rw [mul_pow,← pow_mul,← pow_mul]
    refine Nat.mul_le_mul (by rfl) ?_
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self a 4050)).trans
      (Nat.pow_le_pow_left prime a)
  · rename_i big
    rw [one_mul]
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a) : a+1 ≤ 2^a) 4050).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (primeCutoff_eq.ge.trans (le_of_not_gt big)) _

private theorem count_minor_primes (S : Finset ℕ) (m a : ℕ) :
    (∏ p ∈ S, if p < m then 2^a else (1:ℕ)) ≤ 2^(a*m) := by
  have h : S.filter (· < m) ⊆ range m := by
    intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  rw [← prod_filter,prod_const,← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (by simpa using card_le_card h))

theorem divisor_degree {q : ℕ} (hq : q ≠ 0) :
    q.divisors.card^4050 ≤ 2^(48600*primeCutoff)*q := by
  rw [Nat.card_divisors hq,← prod_pow]
  refine (prod_le_prod (f := fun p => (q.factorization p+1)^4050) (s := q.primeFactors)
      (fun p hp => dividend_factor (Nat.prime_of_mem_primeFactors hp).two_le _)).trans ?_
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hq]
  exact Nat.mul_le_mul_right _ (count_minor_primes q.primeFactors primeCutoff 48600)

theorem divisor_limit {t q r : ℕ} (base : divisorBase ≤ t)
    (hq : 0 < q) (le : r ≤ q) (cap : r ≤ t^68600) :
    r*q.divisors.card ≤ t^201*q := by
  have big := divisorBase_start.trans base
  have scale : 2^primeCutoff ≤ t :=
    (Nat.le_add_left _ 6000001).trans (divisorBase_eq.ge.trans base)
  have c : (2:ℕ)^(48600*primeCutoff) ≤ t^745450 := by
    rw [mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left scale 48600).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply le_of_pow_le_pow_left₀ (by decide : (4050:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ (r*q^4049)*(2^(48600*primeCutoff)*q) := Nat.mul_le_mul (by
      rw [pow_succ' r 4049]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) (divisor_degree hq.ne')
    _ ≤ (t^68600*q^4049)*(t^745450*q) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_right _ c)
    _ = _ := by rw [mul_mul_mul_comm,← pow_add,← pow_succ,← pow_mul]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A common lower cutoff for both packing arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

theorem divisorBase_log : 2^primeCutoff ≤ divisorBase := by
  rw [divisorBase_eq]
  exact Nat.le_add_left _ _

theorem primeCutoff_large : 2^64 ≤ primeCutoff := by
  rw [primeCutoff_eq]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem divisorBase_three : 6000003 ≤ divisorBase :=
  (by decide : 6000003 ≤ (2:ℕ)^24).trans ((Nat.pow_le_pow_right (by decide)
    ((by decide : 24 ≤ (2:ℕ)^64).trans primeCutoff_large)).trans divisorBase_log)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! An independent shorter packing theorem covers all small starting dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

def PilotScale (u : ℕ) :=
  ∀ v ≥ u, ∀ x ≥ v, ∀ m : ℕ, 0 < m → m ≤ v^300001 →
    CoveredProducts (2^(v^76800)) m (2^(m*x^264899)) (x^564904)

variable {u e d i r b B v x y : ℕ}

theorem pilot_scale (base : divisorBase ≤ u) : PilotScale u := by
  have c : Pilot.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Pilot.Sketch.primeCutoff_eq,primeCutoff_eq]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have q : Pilot.Sketch.divisorBase ≤ divisorBase := by
    rw [Pilot.Sketch.divisorBase_eq,divisorBase_eq]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) c) _
  intro v h x hx m mp md
  exact Pilot.Sketch.projected_packing (q.trans (base.trans h)) hx mp md

theorem pilot_compare (up : 0 < u) (top : v^300001 ≤ u^(r+1))
    (line : (r+1)*x ≤ 300001*y) : v^x ≤ u^y := by
  by_contra! h
  have z := Nat.pow_lt_pow_left h (by decide : (300001:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm x,mul_comm y,pow_mul v] at z
  exact z.not_ge ((Nat.pow_le_pow_left top x).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right up line)))

variable {t : ℕ}
theorem pilot_fine (up : 0 < u) (xf : u^r ≤ v^300001)
    (line : x*300001 ≤ r*y) : u^x ≤ v^y := by
  apply (Nat.pow_le_pow_iff_left (by decide : (300001:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm y,pow_mul v]
  exact (Nat.pow_le_pow_right up line).trans
    ((pow_mul u r y).le.trans (Nat.pow_le_pow_left xf y))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Scalar stages for either split threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {n : ℕ}

def blockTrack (t i h : ℕ) := stepError (gap (reservedStages t) (tower t 696050) i) (tower t 696035) h
theorem block_limit (big : 6000001 ≤ t) (i : ℕ) :
    (outer big).δ i*(tower t 696035)^24 ≤ (outer big).τ i := by
  let z := tower t 696050
  let B := tower t 696035
  change gap _ z i*B^24 ≤ cut _ z i
  have zp : 0 < z := tower_pos _ _
  have b : 3 ≤ B := le_trans (by norm_num) (tower_big big 696035 (by decide))
  have fit : 3*B^24 ≤ z := (mul_le_mul_of_nonneg_right b
    (by positivity : 0 ≤ B^24)).trans
      ((pow_succ' B 24).symm.le.trans (tower_raise big (by decide) (by omega)))
  rw [gap_exact zp,mul_right_comm]
  apply mul_le_of_le_one_left (by unfold cut; positivity)
  rw [div_mul_eq_mul_div,div_le_one zp]
  exact fit


theorem block_δ (big : 6000001 ≤ t) (i : ℕ) : 0 < (outer big).δ i := by
  change 0 < gap _ (tower t 696050) i
  have p := tower_pos t 696050
  unfold gap
  positivity

def blockStages (r : ℕ) (big : 6000001 ≤ t) (dim : n ≤ t^3000001) (hi : i < stageCount t) :
    Stages n (t^r) ((outer big).τ i) :=
  scaleStages (pow_pos (by omega : 0 < t) _) (tower_one t 4) (strong_dim big dim 4 (by decide))
    (le_trans (by norm_num) (tower_big big 696035 (by decide)))
    (tower_raise big (by decide) (by omega)) (block_δ big i).le (block_limit big i)
    ((stageCount_range big hi).2.trans (by norm_num))


theorem block_base (big : 6000001 ≤ t) (i h : ℕ) :
    (outer big).δ i ≤ blockTrack t i h :=
  le_mul_of_one_le_right (block_δ big i).le (one_le_pow₀ (one_le_pow₀ (tower_one _ _)))

theorem block_width {ρ : ℝ} (big : 6000001 ≤ t) (hi : i < stageCount t)
    (w : 7/20000 ≤ ρ) {h : ℕ} (low : h ≤ 2) :
    (weak big).ρ 0 + 4*blockTrack t i h + ((2:ℝ)^18)⁻¹ ≤ ρ := by
  have b := tower_big big 696035 (by decide)
  have a := stepError_hold (le_trans (by norm_num) b) (block_δ big i).le (block_limit big i) low
  have l := (stageCount_range big hi).2
  have u : (weak big).ρ 0 = 3/10000 := by
    change widthAt (t^300000) 3 0 = _
    norm_num [widthAt]
  have e : blockTrack t i h ≤ 1/1600000 := by
    change stepError ((outer big).δ i) (tower t 696035) h ≤ _
    linarith only [a.1,a.2,l]
  linarith only [w,u,e]

def adjustedWidth (t i h q : ℕ) : ℝ :=
  16*(q:ℝ)*blockTrack t i h + 2*(((2^(t^2309975):ℕ):ℝ)^100)⁻¹

end BGT.Gap.Power.Rotations.Shorter
end

/-! After a scalar restriction, the discarded corner is affordable at the prescribed rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}


variable {v r h : ℕ}

theorem second_price (big : 6000001 ≤ t) (rank : t^v ≤ d) (lo : 2312996 ≤ v)
    (fit : r+r+1 ≤ v+2309997) (low : h ≤ 2) :
    h*t^4617000+(18+3)*(h*t^r*(h*t^r)) ≤ d*t^2309997 := by
  have tp : 0 < t := by omega
  have first : 2*(h*t^4617000) ≤ t^v*t^2309997 := by
    rw [← mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (by omega : 2*h ≤ t)).trans
      ((pow_succ' t 4617000).symm.le.trans (Nat.pow_le_pow_right tp (by omega)))
  have last : 2*((18+3)*(h*t^r*(h*t^r))) ≤ t^v*t^2309997 := by
    rw [show 2*((18+3)*(h*t^r*(h*t^r))) = (42*h*h)*(t^r*t^r) by ring,
      ← pow_add,← pow_add]
    have b : 42*h*h ≤ t := by
      have u := Nat.mul_le_mul (Nat.mul_le_mul_left 42 low) low
      omega
    exact (Nat.mul_le_mul_right _ b).trans
      ((pow_succ' t _).symm.le.trans (Nat.pow_le_pow_right tp fit))
  exact le_trans (by omega : h*t^4617000+(18+3)*(h*t^r*(h*t^r)) ≤ t^v*t^2309997)
    (Nat.mul_le_mul_right _ rank)

theorem second_room (big : 6000001 ≤ t) (rank : t^v ≤ d) (fit : r < v) :
    3*t^r ≤ d := by
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' t r).symm.le.trans ((Nat.pow_le_pow_right (by omega) fit).trans rank))

theorem second_left (big : 6000001 ≤ t) {n a : ℕ} (rank : t^(a+1) ≤ d) (fit : r < a)
    (low : h ≤ 2) (loss : d ≤ n+h*t^r) : t^a ≤ n := by
  have p : 0 < t := by omega
  have b : h*t^r ≤ t^a :=
    (Nat.mul_le_mul_right _ (low.trans (by omega : 2 ≤ t))).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right p fit))
  have c := power_add (k := a+1) (a := a) (b := a) (by omega : 2 ≤ t)
    (by omega) (by omega)
  omega

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ}
variable [DecidableEq (Rot F)]

theorem SecondBlock.scale (a : SecondBlock big i r ρ s A) (high : t^2312996 < finrank ℝ F) :
    let e := Nat.log t (finrank ℝ F)
    t^e ≤ finrank ℝ F ∧ 2312996 ≤ e ∧ r + 1 < e ∧ r + r + 1 ≤ e + 2309997 := by
  have p : 1 < t := by omega
  have lo := Nat.le_log_of_pow_le p high.le
  have hi := (Nat.log_mono_right (b := t) a.dim).trans_eq (Nat.log_pow p 3000001)
  have pos : 0 < finrank ℝ F := (pow_pos (by omega : 0 < t) _).trans_le a.rank
  rw [a.range]
  exact ⟨Nat.pow_log_le_self _ pos.ne',lo,blockRank_budget lo hi⟩

theorem SecondBlock.room (a : SecondBlock big i r ρ s A) (high : t^2312996 < finrank ℝ F) : 3*t^r ≤ finrank ℝ F := by
  obtain ⟨base,_,low,_⟩ := a.scale high
  exact second_room big base (by omega)

theorem SecondBlock.price (a : SecondBlock big i r ρ s A) (high : t^2312996 < finrank ℝ F) (low : h ≤ 2) :
    h*t^4617000+(18+3)*(h*t^r*(h*t^r)) ≤ finrank ℝ F*t^2309997 := by
  obtain ⟨base,lo,_,fit⟩ := a.scale high
  exact second_price big base lo fit low

theorem SecondBlock.remaining (a : SecondBlock big i r ρ s A) (high : t^2312996 < finrank ℝ F) (low : h ≤ 2)
    (loss : finrank ℝ F ≤ d+h*t^r) :
    t^2309996 ≤ d ∧ t^2312995 ≤ d ∧ t^r ≤ t^(splitSize t d) := by
  obtain ⟨base,lo,small,_⟩ := a.scale high
  have p : 1 < t := by omega
  let e := Nat.log t (finrank ℝ F)
  have z : t^(e-1) ≤ d :=
    second_left big (by rw [show e-1+1 = e by unfold e;omega]; exact base)
      (by unfold e;omega) low loss
  have long : 2312996 ≤ e := Nat.le_log_of_pow_le p high.le
  refine ⟨(Nat.pow_le_pow_right (by omega) (by omega)).trans z,
    (Nat.pow_le_pow_right (by omega) (by omega)).trans z,?_⟩
  rw [a.range,blockRank_agrees lo]
  exact Nat.pow_le_pow_right (by omega) (splitAt_mono (Nat.le_log_of_pow_le p z))

end BGT.Gap.Power.Rotations.Shorter
end

/-! The remaining rotation problem after scalar selection. The original alphabet no longer appears. Every cheap partition has a cell on which all scalar tests apply. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {A : I → Rot F} {B : I → Rot E} {s u : Finset I}
  {J K : E →L[ℝ] E} {w r t i h : ℕ} {ρ τ ε η : ℝ}
  {L R : E →ₗᵢ[ℝ] F} {p : Stages (finrank ℝ F) r τ}

def ScalarCells (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E) (r w : ℕ)
    (τ ε η : ℝ) : Prop :=
  ∀ f : I → ℕ, (s.image f).card ≤ 2^w →
    ∃ u ⊆ s, u.Nonempty ∧ (∀ i ∈ u, ∀ j ∈ u, f i = f j) ∧
      ∀ b ∈ u, Rigid u (fun i => op ((B b)⁻¹*B i)) r τ ∧
        ∀ Y, Controlled u (fun i => (B b)⁻¹*B i) Y ε → Fits Y J K r η

theorem ScalarBlock.cells (a : ScalarBlock s A w ρ p h u B L R J K)
    (stable : NoSplitAfter s A r (3*w) ρ τ) (room : 3*r ≤ finrank ℝ F)
    (ne : u.Nonempty) :
    ScalarCells u B J K r w (τ-4*p.track h) (p.test h) p.error := by
  intro f cost
  obtain ⟨v,sub,d,cheap,c⟩ := select_color f u (fun x => op (A x)) ρ ne
  have use : price u A ρ ≤ 2^w*price v A ρ :=
    cheap.trans (Nat.mul_le_mul_right _ cost)
  exact ⟨v,sub,d,c,fun b hb => ⟨(a.test stable room sub use hb).hard,
    a.scalar v sub use b hb⟩⟩

omit [Finite I] in
theorem ScalarCells.uniform (a : ScalarCells s B J K r w τ ε η) :
    ∃ b ∈ s, Rigid s (fun i => op ((B b)⁻¹*B i)) r τ ∧
      ∀ Y, Controlled s (fun i => (B b)⁻¹*B i) Y ε → Fits Y J K r η := by
  have m : (s.image (fun _ => (0:ℕ))).card ≤ 2^w := by
    exact (card_le_card (show s.image (fun _ => (0:ℕ)) ⊆ {0} from
      fun _ hx => by obtain ⟨_,_,rfl⟩ := mem_image.mp hx; simp)).trans
        ((card_singleton 0).le.trans (one_le_pow₀ (by decide)))
  obtain ⟨u,sub,⟨b,hb⟩,_,ok⟩ := a _ m
  obtain ⟨r',k⟩ := ok b hb
  refine ⟨b,sub hb,fun P test => r' P (fun i hi => test i (sub hi)),fun Y y => ?_⟩
  exact k Y ⟨y.bound,fun i hi => y.fixed _ (sub hi)⟩

structure Ready [DecidableEq (Rot E)] (big : 6000001 ≤ t) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E) : Prop where
  scale : Sketch.divisorBase ≤ t
  index : i < stageCount t
  stage : h ≤ 2
  dim : finrank ℝ E ≤ t^3000001
  rank : t^2309996 ≤ finrank ℝ E
  reserve : t^2312995 ≤ finrank ℝ E
  size : 2^(t^4619994) ≤ price s B ((weak big).ρ 0)
  bits : 2^(finrank ℝ E*t^2309997) ≤ price s B ((weak big).ρ 0)
  units : ScalarList J K
  left : Central s B J
  right : Central s B K
  cells : ScalarCells s B J K (t^(splitSize t (finrank ℝ E))) (t^4617000)
    ((outer big).τ i-4*blockTrack t i h) (blockTrack t i h*tower t 696035) (tower t 4)⁻¹
  cap : ∀ q : ℕ, 2*q ≤ 2^(t^2309975) →
    Cap s B q (2^(t^5313004)) (adjustedWidth t i h q)

def ReadyBlock (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (I E : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : DecidableEq (Rot E)) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E), Ready big i h s B J K

end BGT.Gap.Power.Rotations.Shorter
end

/-! Passing a scalar restriction through the two choices of minimum rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {ρ : ℝ} {r h : ℕ}

omit [Finite I] in
theorem ScalarCells.widen {m k : ℕ} {τ ε η : ℝ} (a : ScalarCells u B J K r m τ ε η)
    (le : r ≤ k) : ScalarCells u B J K k m τ ε η := by
  intro f fee
  obtain ⟨w,sub,ne,c,g⟩ := a f fee
  refine ⟨w,sub,ne,c,fun x hx => ⟨?_,?_⟩⟩
  · intro P p
    exact ((g x hx).1 P p).imp (fun e => e.trans_le le) (fun e => e.trans_le le)
  intro Y y
  obtain ⟨b,c,d,e,z⟩ := (g x hx).2 _ y
  exact ⟨b,c,d,e,z.relax (Nat.mul_le_mul_left _ le) le_rfl⟩

variable {big : 6000001 ≤ t} [DecidableEq (Rot F)]

omit [FiniteDimensional ℝ E] in
theorem SecondBlock.mass (a : SecondBlock big i r ρ s A) (high : t^2312996 < finrank ℝ F)
    (b : Retained s A (t^4617000) ρ (blockStages r big a.dim a.index) h u B L R) :
    2^(finrank ℝ F*t^2309997) ≤ Rotations.price u B ((weak big).ρ 0) := by
  have ne : u.Nonempty := by
    have e := (by positivity : 0 < (2:ℕ)^(2*(finrank ℝ F*t^2309997))).trans_le
      (a.bits.trans b.price_ok)
    exact card_pos.mp ((Nat.pos_of_mul_pos_left e).trans_le (cost_le_card _ _ _))
  have dp := (block_δ big i).le.trans (block_base big i h)
  have wp : 0 ≤ (weak big).ρ 0 := by
    change 0 ≤ widthAt (t^300000) 3 0
    norm_num [widthAt]
  have f := b.track.square_price ne wp dp (block_width big a.index a.width b.stage) b.rank
  have cost := a.bits.trans (b.price_ok.trans (Nat.mul_le_mul_left _ f))
  rw [← mul_assoc (2^(h*t^4617000)),← pow_add] at cost
  apply Nat.le_of_mul_le_mul_left _ (by positivity :
    0 < (2:ℕ)^(h*t^4617000+(18+3)*(h*t^r*(h*t^r))))
  rw [← pow_add]
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) cost
  have k := a.price high b.stage
  omega

omit [Finite I] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Pressure.adjust [DecidableEq (Rot E)] (cap : Pressure big i s A 4)
    (sub : u ⊆ s) (a : Tracks u A B L R (blockTrack t i h))
    (q : ℕ) (len : 2*q ≤ 2^(t^2309975)) : Cap u B q (2^(t^5313004)) (adjustedWidth t i h q) := by
  have p := block_δ big i
  have d := block_base big i h
  refine (cap q len).pullback a sub (p.le.trans d) (by positivity) ?_
  unfold adjustedWidth
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg q : 0 ≤ (q:ℝ)),
    mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) p.le]

end BGT.Gap.Power.Rotations.Shorter
end

/-! One obstruction for the two ranges, with the same cap on relative words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

theorem SecondBlock.ready (a : SecondBlock big i r ρ s A)
    (scale : Sketch.divisorBase ≤ t) : ReadyBlock t := by
  classical
  have tp : 0 < t := by omega
  have high : t^2312996 < finrank ℝ F := (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 2312996 < 2312997)).trans_le a.rank
  obtain ⟨h,E,e₁,e₂,e₃,u,B,L,R,J,K,b⟩ :=
    scalar_block a.stable (a.room high) (blockStages r big a.dim a.index)
  obtain ⟨rank,reserve,allow⟩ := a.remaining high b.stage b.rank
  have out := a.mass high b.toRetained
  have size := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show t^4619994 ≤ finrank ℝ F*t^2309997 from
      (pow_add t 2309997 2309997).le.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right tp (by decide : 2309997 ≤ 2312997)).trans a.rank)))).trans out
  have inc := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  have bits := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ inc)).trans out
  have ne : u.Nonempty := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^4619994)).trans_le
    (size.trans (cost_le_card _ _ _)))
  exact ⟨big,I,E,_,e₁,e₂,e₃,_,i,h,u,B,J,K,scale,a.index,b.stage,inc.trans a.dim,
    rank,reserve,size,bits,b.units,b.left,b.right,(ScalarBlock.cells b a.stable (a.room high) ne).widen allow,
    a.control.adjust b.sub b.track⟩

omit [DecidableEq (Rot F)] in
theorem no_ready {m : ℕ} (big : 6000001 ≤ t) (scale : Sketch.divisorBase ≤ t) (h : ¬ ReadyBlock t) :
    Sketch.RankExpansion (outer big) (t^2307949) t (stageCount t) blockRank (2^(t^2309975)) (t^5313004) m := by
  intro I E f e₁ e₂ e₃ d i s U _ dim _ idx bits dens _ stop
  by_contra! no
  have ctrl : Pressure big i s U 2 := by
    intro q len u sub sep
    exact le_of_not_gt fun large => by
      obtain ⟨X,hx,Y,hy,ne,small⟩ := no q len u sub large
      exact (sep X hx Y hy ne).not_ge small
  have a := rank_stop dim idx bits dens stop ctrl
  exact h (a.ready scale)

end BGT.Gap.Power.Rotations.Shorter
end

/-! Recording a nearly invariant subspace and making all its vectors almost fixed after one restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap Submodule

variable {I F E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U V : Rot E}
  {X : E →L[ℝ] E} {ρ σ τ ε δ : ℝ}

def act (U : Rot E) (X : E →L[ℝ] E) := op U * X * op U⁻¹

theorem act_isometry (U : Rot E) (X Y : E →L[ℝ] E) :
    ‖act U X-act U Y‖ = ‖X-Y‖ := by
  rw [act,act,← sub_mul,← mul_sub,op_right,op_left]

theorem act_mul (U V : Rot E) (X : E →L[ℝ] E) : act (U*V) X = act U (act V X) := by
  rw [act,act,act,map_mul,mul_inv_rev,map_mul]
  simp only [mul_assoc]

theorem comm_relative (U V : Rot E) (X : E →L[ℝ] E) :
    commError X (U⁻¹*V) = ‖act U X-act V X‖ := by
  rw [commError_as_conjugate,← act_isometry U]
  change ‖act U X-act U (act (U⁻¹*V) X)‖ = _
  rw [← act_mul,mul_inv_cancel_left]

theorem act_rebase (W U V : Rot E) (X : E →L[ℝ] E) :
    ‖act (W⁻¹*U) X-act (W⁻¹*V) X‖ = commError X (U⁻¹*V) := by
  rw [act_mul,act_mul,act_isometry,comm_relative]

variable [Finite I] [FiniteDimensional ℝ F] {u s : Finset I} {l w : ℕ}
  {A : I → Rot F} {P : Submodule ℝ F}

theorem record (a : Fixed s A P.starProjection δ) (_dp : 0 ≤ δ)
    (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*(finrank ℝ P)^2 ≤ w) :
    ∃ f : I → ℕ, (s.image f).card ≤ 2^w ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ∀ v : P, ‖A i v - A j v‖ ≤ ε*‖v‖ := by
  let C := fun i => compress P (op (A i))
  have m := unit_family_cost s C (fun _ _ => (compress_le P _).trans (norm_op _)) l
  rw [BGT.Walks.end_dim] at m
  obtain ⟨f,c,h⟩ := realization s C ((2:ℝ)^l)⁻¹
  refine ⟨f,c.trans (m.trans (Nat.pow_le_pow_right (by decide) room)),?_⟩
  intro i hi j hj eq v
  have b := close_in_cell (by positivity) h i hi j hj eq
  have e : ‖(C i v:F) - (C j v:F)‖ ≤ ((2:ℝ)^l)⁻¹*‖v‖ := by
    rw [← Submodule.coe_sub,norm_coe]
    exact ((C i - C j).le_opNorm v).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  refine (three_distances (A i v) (A j v) (C i v:F) (C j v:F)).trans ?_
  exact (add_le_add (add_le_add (compressed_action (a _ hi) v) e)
    (compressed_action (a _ hj) v)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right fit (norm_nonneg v)])

variable [FiniteDimensional ℝ E] {r : ℕ} {B : I → Rot E} {J K : E →L[ℝ] E}

theorem ScalarCells.matrix_space (a : ScalarCells s B J K r w τ ε ρ)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ b ∈ s, Fixed s (fun i => R ((B b)⁻¹*B i)) P.starProjection δ)
    (dp : 0 ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*(finrank ℝ P)^2 ≤ w)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K r ρ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record (fixed z hz) dp fit room
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  have k (y : F) : ‖T y‖ ≤ ‖y‖ :=
    (T.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  refine (ok _ hb).2 _ ⟨(k _).trans norm,fun i hi => ?_⟩
  rw [← act_rebase (B z),← action,← action,← map_sub]
  have ep := le_trans (by positivity) fit
  exact (k _).trans ((h _ (sub hb) _ (sub hi) (same _ hb _ hi) v).trans
    (mul_le_of_le_one_right ep norm))

end BGT.Gap.Power.Rotations.Shorter
end

/-! For each test vector record only its own orbit in the nearly invariant space. The logarithmic cost is linear in the dimension of that space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module ContinuousLinearMap Submodule

variable {I F E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U V : Rot E}
  {X : E →L[ℝ] E} {ρ σ τ ε δ : ℝ}

variable [Finite I] [FiniteDimensional ℝ F] {u s : Finset I} {l w : ℕ}
  {A : I → Rot F} {P : Submodule ℝ F}

theorem record_one (a : Fixed s A P.starProjection δ) (dp : 0 ≤ δ)
    (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ P ≤ w) (v : P) (norm : ‖v‖ ≤ 1) :
    ∃ f : I → ℕ, (s.image f).card ≤ 2^w ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ‖A i v - A j v‖ ≤ ε := by
  let C := fun i => compress P (op (A i)) v
  have b (i : I) : ‖C i‖ ≤ 1 :=
    ((compress P (op (A i))).le_opNorm v).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((compress_le P _).trans (norm_op _))).trans norm)
  have m := unit_family_cost s C (fun i _ => b i) l
  obtain ⟨f,c,h⟩ := realization s C ((2:ℝ)^l)⁻¹
  refine ⟨f,c.trans (m.trans (Nat.pow_le_pow_right (by decide) room)),?_⟩
  intro i hi j hj eq
  have e : ‖(C i:F) - (C j:F)‖ ≤ ((2:ℝ)^l)⁻¹ := by
    rw [← Submodule.coe_sub,norm_coe]
    exact close_in_cell (by positivity) h i hi j hj eq
  refine (three_distances (A i v) (A j v) (C i:F) (C j:F)).trans ?_
  exact (add_le_add (add_le_add (compressed_action (a _ hi) v) e)
    (compressed_action (a _ hj) v)).trans (by
      linarith only [mul_le_of_le_one_right dp norm,fit])

variable [FiniteDimensional ℝ E] {r : ℕ} {B : I → Rot E} {J K : E →L[ℝ] E}

theorem ScalarCells.fixed_vector (a : ScalarCells s B J K r w τ ε ρ)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ b ∈ s, Fixed s (fun i => R ((B b)⁻¹*B i)) P.starProjection δ)
    (dp : 0 ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ P ≤ w)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K r ρ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record_one (fixed z hz) dp fit room v norm
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  have k (y : F) : ‖T y‖ ≤ ‖y‖ :=
    (T.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  refine (ok _ hb).2 _ ⟨(k _).trans norm,fun i hi => ?_⟩
  rw [← act_rebase (B z),← action,← action,← map_sub]
  exact (k _).trans (h _ (sub hb) _ (sub hi) (same _ hb _ hi))

end BGT.Gap.Power.Rotations.Shorter
end

/-! The linear cost of recording a single orbit in the upper spectral subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {t i h m : ℕ} {big : 6000001 ≤ t}

theorem scale_floor (big : 6000001 ≤ t) (i : ℕ) :
    (tower t 2309970)⁻¹ ≤ (outer big).δ i := by
  let z := tower t 696050
  have p : 1 ≤ z := tower_one _ _
  have tp : 1 ≤ t := by omega
  have cheap := stage_total big
  have e : z^(reservedStages t+2) ≤ tower t 2309970 := by
    unfold z tower
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num)
      ((Nat.mul_le_mul_left _ cheap).trans
        ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide))))
  change _ ≤ gap _ z i
  rw [gap,← one_div]
  apply div_le_div₀ (by positivity) _ (by positivity) e
  linarith only [show 1 ≤ z^i from one_le_pow₀ p]

theorem record_cost (big : 6000001 ≤ t) (dim : m ≤ t^890000) :
    (t^2309970+3)*m ≤ t^4617000 := by
  have tp : 0 < t := by omega
  have a : t^2309970+3 ≤ t^2309971 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  refine (Nat.mul_le_mul a dim).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem record_fits (big : 6000001 ≤ t) (i h : ℕ) :
    (tower t 2309970)⁻¹+2*(blockTrack t i h*tower t 696010) ≤
      blockTrack t i h*tower t 696035 := by
  have a := (scale_floor big i).trans (block_base big i h)
  have b : 3*tower t 696010 ≤ tower t 696035 := by
    have e := le_trans (show (3:ℝ) ≤ 80000 by norm_num) (tower_big big 696010 (by decide))
    exact (mul_le_mul_of_nonneg_right e (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have p := (block_δ big i).le.trans (block_base big i h)
  have j := le_mul_of_one_le_right p (tower_one t 696010)
  linarith only [a,j,mul_le_mul_of_nonneg_left b p]

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [DecidableEq (Rot E)] {s : Finset I} {B : I → Rot E}
  {J K : E →L[ℝ] E} {P : Submodule ℝ F}

theorem Ready.matrix_space (a : Ready big i h s B J K)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ U ∈ relatives s B, commError P.starProjection (R U) ≤
      blockTrack t i h*tower t 696010)
    (dim : finrank ℝ P ≤ t^890000)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K (t^(splitSize t (finrank ℝ E))) (tower t 4)⁻¹ :=
  a.cells.fixed_vector R T small action
    (fun b hb x hx => fixed _ (mem_image.mpr ⟨(b,x),mem_product.mpr ⟨hb,hx⟩,rfl⟩))
    (mul_nonneg ((block_δ big i).le.trans (block_base big i h)) (tower_pos _ _).le)
    (record_fits big i h) (record_cost big dim) v norm

end BGT.Gap.Power.Rotations.Shorter
end
