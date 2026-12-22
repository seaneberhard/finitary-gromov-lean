/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalJetSeparation
public import PowerGap.IntervalKernelFlip
public import PowerGap.IntervalScoreOdds
public import PowerGap.IntervalSignedNoise
public import PowerGap.IntervalSpreadRise
public import PowerGap.PilotPrelude

/-! Lengths of successive blocks of words in the packing argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

def stairLength (t q j : ℕ) := t^(742001+j*371001)*(q+1)

theorem stair_le (big : 6000001 ≤ t) (q j : ℕ) :
    1 ≤ stairLength t q j :=
  Nat.mul_pos (pow_pos (by omega : 0 < t) _) (by omega)

theorem stair_length (big : 6000001 ≤ t) (q j : ℕ) :
    (coarseBlock t q+coarseBlock t q)*stairLength t 1 j ≤ stairLength t q (j+1) := by
  have a : (4*q+1+(4*q+1))*(1+1) ≤ t*(q+1) := by
    have f := Nat.mul_le_mul_right (q+1) (by omega : 16 ≤ t)
    omega
  unfold coarseBlock stairLength
  rw [show 742001+(j+1)*371001=742001+j*371001+371000+1 by omega,
    pow_succ t (742001+j*371001+371000),pow_add t (742001+j*371001) 371000]
  calc
    _ = (t^(742001+j*371001)*t^371000)*((4*q+1+(4*q+1))*(1+1)) := by ring
    _ ≤ _ := by rw [mul_assoc (t^(742001+j*371001)*t^371000) t]; exact Nat.mul_le_mul_left _ a

omit [DecidableEq (Rot E)] in
theorem stair_terminal {u : ℕ} (big : 6000001 ≤ t) (small : u ≤ 371000)
    (low : invPower t u ≤ ρ) (high : ρ < invPower t 100)
    (mix : Mixes law (invPower t (u+u))) (q : ℕ) :
    Feasible law q (stairLength t q 0) ρ (invPower t 100) := by
  obtain ⟨r,l,w,s,p,a,b,c,g⟩ := (regular_shell big small low high mix).length
  refine ⟨r,l,w,s,p,a,b,c,le_trans ?_ (Nat.mul_le_mul_right (q+1) g)⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Repeat the fixed decrement, doubling the word block at each change of alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [Finite I] in
theorem stair_amplify {l x w d : ℕ} (big : 6000001 ≤ t)
    (small : 20 ≤ d) (large : d ≤ 59000) (start : j*d+5*d ≤ x)
    (stop : x ≤ j*d+5*d+39) (fit : x+d+10 ≤ w) (last : 11*d+80 ≤ w)
    (span : x ≤ t) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t w))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+5*(j+1))) < s.card) :
    ∃ f ⊆ D^(stairLength t q j), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  induction j generalizing I R S D s q x with
  | zero =>
    rw [Nat.zero_mul] at stop
    exact amplify (invPower_pos big 100) (invPower_pos big x)
      (scale_span big (by decide) span) one sym (stair_le big _ _) diff short
      (fun _ lo hi => stair_terminal big (by omega) lo hi
        (mixes_relax big mix (by omega)) q) sub sep
      ((pack_cost big dp (le_refl (k+5))).trans_lt many)
  | succ j ih =>
    rw [Nat.succ_mul] at start stop
    let y := x-d
    have eq : x = y+d := by unfold y; omega
    let m := coarseBlock t q
    have lm : 2*q+1 ≤ m := block_short big q
    obtain ⟨a,sa,fa,ca⟩ := amplify (invPower_pos big y) (invPower_pos big x)
      (scale_span big (by omega) span) one sym (by omega : 1 ≤ m) diff short
      (fun _ lo hi => stair_shell big (by omega) large rfl eq fit lo hi mix q) sub sep
      ((pack_cost big dp (by omega : k+5*(j+1)+5 ≤ k+5*(j+1+1))).trans_lt many)
    let A := D^(m+m)
    have ha : 1 ∈ A := one_mem_pow one
    have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
    have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
      intro z hz
      rw [show 2*1=1+1 by decide,pow_add,pow_one]
      simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
        (by omega : 2*q ≤ m+m) (short _ hz)) ha
    have sep₂ : Separated id a (invPower t y) := fa
    obtain ⟨f,sf,af,cf⟩ := ih (x := y) (by omega) (by omega) (by omega) (by omega)
      ha ia (relatives_block sym sa) v Subset.rfl sep₂ ca
    refine ⟨f,sf.trans ?_,af,cf⟩
    unfold A
    rw [← pow_mul]
    exact pow_subset_pow_right one (stair_length big q j)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Amplifying separation again after marking the compression. The new law is independent of the pair and the separation scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000


variable [FiniteDimensional ℝ E] {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
  {i h : ℕ} {big : 6000001 ≤ t}

theorem spread_jump {x y : ℕ} (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (one : 1 ∈ H) (sym : H⁻¹ = H) (inside : ∀ j ∈ law.atoms, j.2 ∈ H)
    (inc : S ⊆ H) (diff : relatives S id ⊆ H)
    (sep : Apart S (invPower t x)) (many : 2^(finrank ℝ E*t^2579989) < S.card)
    (small : 800 ≤ x) (large : x ≤ 530000) (eq : y = max 800 (x-(x-12)/3)) :
    ∃ A ⊆ H^(coarseBlock t (2^(t^4))), Apart A (invPower t y) ∧
      2^(finrank ℝ E*t^2579974) < A.card := by
  let := Ready.nontrivial p
  have inv (j) (hj : j ∈ law.atoms) : j.2⁻¹ ∈ H := by
    have e : j.2⁻¹ ∈ H⁻¹ := mem_inv.mpr ⟨_,inside j hj,rfl⟩
    rwa [sym] at e
  let l := 2^(t^4)
  obtain ⟨ν,z,u⟩ := ready_spreading p d one inv
  have short (j) (hj : j ∈ ν.atoms) : j.2 ∈ H^(2*l) := by
    obtain ⟨w,v⟩ := mem_marks.mp (z hj)
    apply pow_subset_pow_right one _ v
    unfold l
    omega
  obtain ⟨A,sub,bound,c⟩ := spread_fibre p d many
  have m : relatives A id ⊆ H := by
    intro U hU
    obtain ⟨⟨v,w⟩,h,rfl⟩ := mem_image.mp hU
    obtain ⟨a,b⟩ := mem_product.mp h
    exact diff (mem_image.mpr ⟨(v,w),mem_product.mpr ⟨sub a,sub b⟩,rfl⟩)
  have rise : ∀ X ∈ relatives A id, ∀ r, ‖vector X‖^2+4*(tower t 3)⁻¹ ≤ r → StepMix ν r X := by
    intro U hU
    obtain ⟨⟨v,w⟩,h,rfl⟩ := mem_image.mp hU
    obtain ⟨a,b⟩ := mem_product.mp h
    exact u _ (inc (sub a)) _ (inc (sub b)) (c _ a _ b)
  have far : Separated id A (invPower t x) :=
    fun _ a _ b => sep _ (sub a) _ (sub b)
  exact amplify_on (invPower_pos big y) (invPower_pos big x)
    (scale_span big (by omega) (by omega)) one sym ((by omega : 1 ≤ 2*l+1).trans (block_short big l))
    m short (fun _ lo hi => spread_rise (d := x-y) big (by omega) (by omega) rfl (by omega)
      lo hi rise (by omega)) Subset.rfl far
    ((pack_cost big finrank_pos (by decide : 2579974+5 ≤ 2579988)).trans_lt bound)

theorem spread_finish {x y : ℕ} (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (one : 1 ∈ H) (sym : H⁻¹ = H) (inside : ∀ j ∈ law.atoms, j.2 ∈ H)
    (inc : S ⊆ H) (diff : relatives S id ⊆ H)
    (sep : Apart S (invPower t x)) (many : 2^(finrank ℝ E*t^2579989) < S.card)
    (small : 800 ≤ x) (large : x ≤ 530000) (eq : y = max 800 (x-(x-12)/3))
    (mix : Mixes law (invPower t (y+y/37+10))) :
    ∃ f ⊆ H^(stairLength t (2^(t^4)) 33), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^2579809) < f.card := by
  let := Ready.nontrivial p
  obtain ⟨a,sa,fa,ca⟩ := spread_jump p d one sym inside inc diff sep many small large eq
  let m := coarseBlock t (2^(t^4))
  have lm : 1 ≤ m := (by omega : 1 ≤ 2*2^(t^4)+1).trans (block_short big _)
  let A := H^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    have g : z.2 ∈ H^1 := by simpa using inside z hz
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one (by omega : 1 ≤ m+m) g) ha
  have sep₂ : Separated id a (invPower t y) := fa
  obtain ⟨f,sf,af,cf⟩ := stair_amplify (d := y/37) (j := 32) (k := 2579809) big
    (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
    finrank_pos ha ia (relatives_block sym sa) v mix Subset.rfl sep₂ ca
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (stair_length big _ 32)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The additional conjugators fit inside the first length in the schedule. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000


theorem spread_length (big : 6000001 ≤ t) (q j : ℕ) :
    (coarseBlock t q+coarseBlock t q)*stairLength t (2^(t^4)) 33 ≤ orbitLength t q j := by
  let k := 742001+34*371001
  let L := 2^(t^4)
  have a : stairLength t L 33 ≤ L*stairLength t 1 33 := by
    unfold stairLength
    rw [mul_left_comm L]
    apply Nat.mul_le_mul_left
    have s : 1 ≤ L := one_le_pow₀ (by decide)
    omega
  refine (Nat.mul_le_mul_left _ a).trans ?_
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ (stair_length big q 33)).trans ?_
  change L*(t^k*(q+1)) ≤ _
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ ?_).trans (orbit_floor t q j)
  have room : k ≤ t^2 := (by decide : k ≤ 6000001^2).trans (Nat.pow_le_pow_left big 2)
  refine (Nat.mul_le_mul_left L (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k)).trans ?_
  unfold L
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have span : t*k ≤ t^3 := (Nat.mul_le_mul_left _ room).trans_eq (pow_succ' t 2).symm
  exact (Nat.add_le_add_left span _).trans (power_add (by omega) (by decide) (by decide))

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Five intermediate scales suffice when the error exponent exceeds eleven fifths of the input separation exponent by twenty. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [Finite I] in
theorem short_amplify {l x : ℕ} (big : 6000001 ≤ t) (small : 800 ≤ x)
    (large : x ≤ 590000) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t (x+x/40+10)))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+180)) < s.card) (j : ℕ) :
    ∃ f ⊆ D^(orbitLength t q j), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  obtain ⟨f,sf,af,cf⟩ := stair_amplify (d := x/40) (j := 35) (k := k) big
    (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
    dp one sym diff short mix sub sep many
  exact ⟨f,sf.trans (pow_subset_pow_right one (orbit_poly big q j
    (742001+35*371001) (by decide))),af,cf⟩

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A packing at inverse hundredth power resolution, with the same leading exponent in the logarithm of its cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem all_scales (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {a b : ℕ} (size : t^b ≤ finrank ℝ E) (fit : ((splitSize t (finrank ℝ E))+2)+(a+a)<b) :
    Mixes law (invPower t a) := by
  have dim : power t b ≤ dR E := by unfold power dR; exact_mod_cast size
  have rank : dR Q ≤ power t ((splitSize t (finrank ℝ E))+2) := by
    refine le_trans ?_ (power_mono big (by omega : (splitSize t (finrank ℝ E)) ≤ ((splitSize t (finrank ℝ E))+2)))
    unfold power dR; exact_mod_cast d.rank
  apply mixes_of_design p d
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ ((power_pos big _).trans_le dim) (power_pos big _),one_mul]
  have a : 64*(dR Q+1) ≤ 128*power t ((splitSize t (finrank ℝ E))+2) := by linarith only [rank,power_one big ((splitSize t (finrank ℝ E))+2)]
  refine (mul_le_mul_of_nonneg_right a (power_pos big _).le).trans ?_
  rw [mul_assoc,power_mul]
  exact (power_gain big fit (by norm_num)).trans dim

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Two increases followed by the uniform estimates for the remaining scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000


variable [FiniteDimensional ℝ E] {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
  {i h : ℕ} {big : 6000001 ≤ t}
theorem spread_amplify {U w : Finset I} {x y z : ℕ} (p : Ready big i h U R J K) (d : Design law Q q t i h U R J K)
    (small : 1200 ≤ x) (large : x ≤ 210301) (eq : y = x-min 184000 ((x-11)/3))
    (zeq : z = max 800 (y-(y-12)/3)) (mix : Mixes law (invPower t (z+z/37+10)))
    (sub : w ⊆ U) (sep : Separated R w (invPower t x))
    (many : 2^(finrank ℝ E*t^2579995) < w.card) (j : ℕ) :
    ∃ f ⊆ (relatives U R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^2579809) < f.card := by
  let := Ready.nontrivial p
  let D := relatives U R
  have one : 1 ∈ D := Ready.has_one p
  have sym : D⁻¹ = D := relatives_inv _ _
  have short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q) := fun _ => atom_word p d
  obtain ⟨u,inc,bound,frozen⟩ := step_record p sub many
    ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left _ d.rank)) d.stable
  have diff : relatives u R ⊆ D := by
    intro W hw
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨sub (inc ha),sub (inc hb)⟩,rfl⟩
  have apart : Separated R u (invPower t x) :=
    fun a ha b hb => sep a (inc ha) b (inc hb)
  let m := coarseBlock t q
  have lm : 2*q+1 ≤ m := block_short big q
  obtain ⟨a,sa,fa,ca⟩ := amplify_on (invPower_pos big y) (invPower_pos big x)
    (scale_span big (by omega) (by omega)) one sym (by omega : 1 ≤ m) diff short
    (fun _ lo hi => step_rise (d := min 184000 ((x-11)/3)) big (by omega) (by omega) rfl (by omega)
      lo hi p d frozen (by omega)) Subset.rfl apart
    ((pack_cost big finrank_pos (by decide : 2579989+5 ≤ 2579994)).trans_lt bound)
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A := fun z hz =>
    pow_subset_pow_right one (by omega : 2*q ≤ m+m) (short z hz)
  obtain ⟨f,sf,af,cf⟩ := spread_finish p d ha ia v
    (sa.trans (pow_subset_pow_right one (by omega : m ≤ m+m))) (relatives_block sym sa)
    fa ca (by omega) (by omega) zeq mix
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (spread_length big q j)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A second mark on products separates near coincidences without assuming invariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000


variable [FiniteDimensional ℝ E] {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
  {i h : ℕ} {big : 6000001 ≤ t}
theorem spread_mix_room {e x y z : ℕ} (l : 2579995 ≤ e) (u : e ≤ 3000001)
    (a : x = max 1200 ((e-2579995)/2+10))
    (b : y = x-min 184000 ((x-11)/3))
    (c : z = max 800 (y-(y-12)/3)) :
    Rotations.Interval.splitAt e+2+((z+z/37+10)+(z+z/37+10)) < e := by
  have v : x ≤ 210301 := by omega
  have g : (z+z/37+10)+(z+z/37+10) ≤ max 1800 x := by
    clear l u a
    omega
  clear b c v
  apply lt_of_le_of_lt (Nat.add_le_add_left g _)
  unfold Rotations.Interval.splitAt
  split <;> omega

theorem spread_letters (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (j : ℕ) :
    ∃ f ⊆ (relatives s R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^2579809) < f.card := by
  let := Ready.nontrivial p
  obtain ⟨e,sc⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  let x := max 1200 ((e-2579995)/2+10)
  have l := sc.lo
  have h := sc.hi
  have low : 1200 ≤ x := by unfold x; omega
  have high : x ≤ 210301 := by unfold x; omega
  have u : 2*(invPower t x)^2 ≤ invPower t (e+1-2579989) := by
    rw [sq,invPower_mul]
    exact invPower_gain big (by unfold x; omega) (by norm_num)
  obtain ⟨u,ss,large,far⟩ := Ready.scaled_packing (u := e+1-2579989)
    (sc.upto.trans (Nat.pow_le_pow_right (by omega) (by omega))) p (invPower_pos big _) u
  exact spread_amplify p d low (by omega) rfl rfl
    (all_scales p d sc.lower (by rw [sc.split_eq]; exact spread_mix_room l h rfl rfl rfl)) ss far large j


end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Successive short signed products give an alphabet at the required separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem stair_letters (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (j : ℕ) :
    ∃ f ⊆ (relatives S R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^2579809) < f.card := by
  exact spread_letters p d j
end Sampling
end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Translate a cluster of the orbit by the amplified packing to force a uniform variance floor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem coarse_ceiling (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (ep : 0 < ε) (coarse : ε ≤ invPower t 100)
    (fine : 2*fixedFine t ≤ fixedS t) (gap : 4*fixedFine t ≤ ε)
    (size : c.card ≤ 2^k*a.card) (budget : k+1 ≤ finrank ℝ E*t^2579809) :
    ε^2/32 < 1-meanScore a := by
  let := Ready.nontrivial p
  by_contra! high
  obtain ⟨f,sf,large,diam⟩ := half_diameter ne ep high
  obtain ⟨s,ss,ap,more⟩ := stair_letters p d j
  have far : Apart f (fixedS t) := o.apart.restrict (sf.trans sub)
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count (A := id) (ap.mono coarse) far diam fine gap ?_
    intro y hy X hx
    apply o.net.covers
    refine pow_subset_pow_right (Ready.has_one p)
      (show orbitLength t q j+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add]
    exact mul_mem_mul (ss hy) (o.words (sub (sf hx)))
  have z := (cost.trans size).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_succ] at z
  have fp : 0 < f.card := Nat.pos_of_mul_pos_left (ne.card_pos.trans_le large)
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fp).not_ge z

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Iteration inside a fixed separated orbit. The ambient net, dimension, word length and resolution never change. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem score_path_at (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {r₀ : ℕ} (low' : 1 ≤ r₀) (top : r₀ ≤ 2578799)
    (prec : 64*(dR Q+1)*(dR E)⁻¹ ≤ invPower t r₀)
    (o : LargeOrbit (relatives S R) t q j b c) (seed : u ≤ meanScore b)
    (positive : 10*invPower t r₀ ≤ u) (ep : 0 < ε) (tiny : ε ≤ invPower t 100)
    (gap : 4*fixedFine t ≤ ε) (price : c.card ≤ 2^k*b.card)
    (budget : ∀ w ≤ n, charges t k w+1 ≤ finrank ℝ E*t^2579809)
    (vp : 0 ≤ v) (low : v ≤ ε^2/32) (slack : 320000*invPower t r₀ ≤ u*v) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧ u ≤ meanScore f ∧
      ((15999/8000)^n*u)*(1-meanScore f) ≤ meanScore f := by
  induction n with
  | zero =>
    have up := (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (invPower_pos big r₀).le).trans positive
    refine ⟨b,Subset.rfl,o.nonempty (Ready.has_one p),price,seed,?_⟩
    rw [pow_zero,one_mul]
    exact (mul_le_of_le_one_right up (sub_le_self _ (meanScore_nonneg _))).trans seed
  | succ n ih =>
    obtain ⟨a,r,h,z,y,g⟩ := ih (fun w e => budget w (by omega))
    have ce := Sampling.coarse_ceiling p d o r h ep tiny (last_room big (t^32)) gap z (budget n (by omega))
    obtain ⟨f,s,m,l,w⟩ := Design.ascend_at p d low' top prec o r h z (positive.trans y)
    have gain := score_odds (meanScore_nonneg a) (low.trans_lt ce) (meanScore_le m)
      (invPower_pos big _).le y vp slack w g
    refine ⟨f,s.trans r,m,l,gain.1,?_⟩
    rw [pow_succ' (15999/8000:ℝ),mul_assoc _ _ u]
    exact gain.2

theorem score_path (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (seed : u ≤ meanScore b)
    (positive : 10*invPower t 2000 ≤ u) (ep : 0 < ε) (tiny : ε ≤ invPower t 100)
    (gap : 4*fixedFine t ≤ ε) (price : c.card ≤ 2^k*b.card)
    (budget : ∀ w ≤ n, charges t k w+1 ≤ finrank ℝ E*t^2579809)
    (vp : 0 ≤ v) (low : v ≤ ε^2/32) (slack : 320000*invPower t 2000 ≤ u*v) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧ u ≤ meanScore f ∧
      ((15999/8000)^n*u)*(1-meanScore f) ≤ meanScore f :=
  score_path_at p d (by decide) (by decide) (Design.accurate p d) o seed positive ep tiny gap
    price budget vp low slack

theorem score_limit (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (seed : u ≤ meanScore b)
    (positive : 10*invPower t 2000 ≤ u) (ep : 0 < ε) (tiny : ε ≤ invPower t 100)
    (gap : 4*fixedFine t ≤ ε) (price : c.card ≤ 2^k*b.card)
    (budget : ∀ w ≤ n, charges t k w+1 ≤ finrank ℝ E*t^2579809)
    (vp : 0 ≤ v) (low : v ≤ ε^2/32) (slack : 320000*invPower t 2000 ≤ u*v) :
    (15999/8000)^n*(u*v) ≤ 1 := by
  obtain ⟨a,r,h,z,_,g⟩ := score_path p d o seed positive ep tiny gap price budget vp low slack
  have ce := Sampling.coarse_ceiling p d o r h ep tiny (last_room big (t^32)) gap z (budget n le_rfl)
  have up := (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (invPower_pos big 2000).le).trans positive
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (low.trans ce.le) (by positivity)).trans (g.trans (meanScore_le h))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A nonnegative kernel given by squared inner products preserves a common lower bound on projection. No sign condition is imposed on the original pairings. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem paired_sum (f : I → E) (s : Finset I) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪f i,f j⟫ := by
  simp_rw [← inner_sum]
  rw [← sum_inner,real_inner_self_eq_norm_sq]
  positivity

theorem projected_mean (x : I → E) (g : I → F) (v : E) (s : Finset I)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫) :
    ‖v‖^2/4*(∑ i ∈ s, ∑ j ∈ s, ⟪g i,g j⟫^2) ≤
      ∑ i ∈ s, ∑ j ∈ s, ⟪x i,x j⟫*⟪g i,g j⟫^2 := by
  let y := fun i => x i - (1/2:ℝ) • v
  let z := fun i => y i ⊗ₜ[ℝ] (g i ⊗ₜ[ℝ] g i)
  have h := paired_sum z s
  simp only [z,inner_tmul,← sq] at h
  apply sub_nonneg.mp
  simp_rw [Finset.mul_sum,← sum_sub_distrib]
  refine h.trans (sum_le_sum fun i hi => sum_le_sum fun j hj => ?_)
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold y
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (x j) v]
  linarith only [dir i hi,dir j hj]

theorem frame_rank [FiniteDimensional ℝ F] (g : I → F) (s : Finset I)
    (unit : ∀ i ∈ s, ‖g i‖ = 1) :
    (s.card:ℝ)^2 ≤ finrank ℝ F * ∑ i ∈ s, ∑ j ∈ s, ⟪g i,g j⟫^2 := by
  have h := power_rank (stdOrthonormalBasis ℝ F) 1 unit
  simpa only [Sym.card_sym_eq_choose,Fintype.card_fin,Nat.add_sub_cancel,Nat.choose_one_right,mul_one] using h

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Extract many labels above a threshold and group complex phases. The index type of the original finite set can be infinite. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem positive_fraction {f : I → ℝ} (ne : s.Nonempty)
    (pos : 0 < N) (rp : 0 ≤ r) (small : ∀ i ∈ s, f i ≤ 1)
    (high : r+(N:ℝ)⁻¹ ≤ 𝔼 i ∈ s, f i) :
    ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*u.card ∧ ∀ i ∈ u, r ≤ f i := by
  classical
  let u := s.filter fun i => r ≤ f i
  have z := sum_le_sum (s := s) (f := f)
    (g := fun i => r + if r ≤ f i then (1:ℝ) else 0) (by
      intro i hi
      split_ifs with h
      · exact (small i hi).trans (le_add_of_nonneg_left rp)
      rw [add_zero]; exact (not_le.mp h).le)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,← card_mul_expect] at z
  have t : (s.card:ℝ)*(N:ℝ)⁻¹ ≤ u.card := by
    change (s.card:ℝ) * _ ≤ _ + (u.card:ℝ) at z
    linarith only [z,mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) s.card)]
  rw [← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr pos),mul_comm] at t
  have h : s.card ≤ N*u.card := by exact_mod_cast t
  exact ⟨u,filter_subset _ _,card_pos.mp (Nat.pos_of_mul_pos_left
    (ne.card_pos.trans_le h)),h,fun _ l => (mem_filter.mp l).2⟩

theorem complex_cell (ne : s.Nonempty) (f : I → ℂ) (bd : ∀ i ∈ s, ‖f i‖ ≤ 1) (l : ℕ) :
    ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ 2^((l+3)*2)*u.card ∧
      ∀ i ∈ u, ∀ j ∈ u, ‖f i-f j‖ ≤ ((2:ℝ)^l)⁻¹ := by
  classical
  let Z := fun _ : ↥s => (0:ℝ)
  have cost := unit_family_cost s.attach (fun x => f x.val)
    (fun x _ => bd _ x.property) l
  rw [Complex.finrank_real_complex] at cost
  have n : s.attach.Nonempty := card_pos.mp (by rw [card_attach]; exact ne.card_pos)
  obtain ⟨a,_,good,price,agree⟩ := select_data n (by positivity) cost Z (-1)
  have cheap := (card_le_cost (s := s.attach) (A := Z)
    (ρ := -1) (fun _ _ _ _ _ => by unfold Z; norm_num)).trans
      (price.trans (Nat.mul_le_mul_left _ (cost_le_card _ _ _)))
  refine ⟨a.image Subtype.val,?_,good.image _,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  · rw [card_image_of_injective _ Subtype.val_injective]
    rwa [card_attach] at cheap
  intro i hi j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  exact agree k hk m hm

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Select a row and then many columns in that row while retaining positive scores. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem rich_row (ne : s.Nonempty) (r : ℝ) (f : I → I → ℝ)
    (high : r*(s.card:ℝ)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, f i j) :
    ∃ i ∈ s, r ≤ 𝔼 j ∈ s, f i j := by
  apply exists_le_of_le_expect ne
  have p := Nat.cast_pos (α := ℝ) |>.mpr ne.card_pos
  apply le_of_mul_le_mul_left _ p
  apply le_of_mul_le_mul_left _ p
  rw [card_mul_expect,Finset.mul_sum]
  simp_rw [card_mul_expect]
  exact le_trans (le_of_eq (by ring)) high

theorem many_projections (ne : s.Nonempty) (pos : 0 < N)
    (r0 : 0 ≤ r) (small : ∀ i ∈ s, ∀ j ∈ s, ⟪x i,x j⟫ ≤ 1)
    (mean : r*2*(s.card:ℝ)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪x i,x j⟫)
    (eps : (N:ℝ)⁻¹ ≤ r) :
    ∃ i ∈ s, ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*u.card ∧ ∀ j ∈ u, r ≤ ⟪x i,x j⟫ := by
  obtain ⟨i,hi,h⟩ := rich_row ne _ _ mean
  exact ⟨i,hi,positive_fraction ne pos r0 (small i hi)
    ((by linarith only [eps] : r+(N:ℝ)⁻¹ ≤ r*2).trans h)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
