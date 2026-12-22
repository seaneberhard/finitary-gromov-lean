/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotCircleKernel
public import PowerGap.PilotPrelude

/-! A long string of almost maximal moments forces all but a few phases into one short arc. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Average over anchors. The same exceptional set works for every pair of retained indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {H : ℕ} {ε : ℝ}

theorem common_arc [Nonempty B] (z : B → ℂ) (u : ∀ i, ‖z i‖ = 1) (pos : 0 < H)
    (h : ∀ j < H, Fintype.card B - ‖∑ i, (z i)^j‖ ≤ Fintype.card B * ε^2) :
    ∃ s : Finset B, (s.card : ℝ) ≤ 4 * Fintype.card B * ε^2 ∧
      ∀ i ∉ s, ∀ j ∉ s, ‖z i - z j‖ ≤ 8/H := by
  have v : ∑ i, ∑ l, deficit H (z i) (z l) ≤
      ∑ _ : B, (H:ℝ)*(2*Fintype.card B*ε^2) := by
    refine (total_deficit z u h).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty v
  let s := univ.filter fun j => 4/H < ‖z i - z j‖
  have ok (j : B) (n : j ∉ s) : ‖z i - z j‖ ≤ 4/H :=
    le_of_not_gt fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩)
  refine ⟨s,?_,?_⟩
  · have t : ∑ _l ∈ s, (H : ℝ)/2 ≤ ∑ l, deficit H (z i) (z l) := by
      refine (sum_le_sum (fun l hl => deficit_far (u i) (u l) pos
        (mem_filter.mp hl).2)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ s)
        (fun l _ _ => deficit_nonneg (u i) (u l) H)
    rw [sum_const,nsmul_eq_mul] at t
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < H by positivity)
    linarith only [t,hi]
  intro j hj l hl
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z i) _).trans ?_
  rw [norm_sub_rev (z j)]
  exact (add_le_add (ok j hj) (ok l hl)).trans_eq (by ring)

theorem adequate_arc [Nonempty B] (z : B → ℂ) (u : ∀ i, ‖z i‖ = 1) (pos : 0 < H)
    (h : ∀ j < H, Fintype.card B - ‖∑ i, (z i)^j‖ ≤ Fintype.card B * ε^2)
    {k : ℕ} (low : 64*k*ε^2 ≤ 1) :
    ∃ s : Finset B, 16*k*s.card ≤ Fintype.card B ∧
      ∀ i ∉ s, ∀ j ∉ s, ‖z i - z j‖ ≤ 8/H := by
  obtain ⟨s,hc,hp⟩ := common_arc z u pos h
  refine ⟨s,?_,hp⟩
  suffices 16 * (k:ℝ) * s.card ≤ Fintype.card B by exact_mod_cast this
  have e := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 16*(k:ℝ))
  have g := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) (Fintype.card B))
  linarith only [e,g]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A simultaneous finite sampling lemma with an entropy allowance. All estimates here are counts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {N : ℕ}

theorem moment_bad (s : Finset B) (low : 8*s.card ≤ Fintype.card B) (n : ℕ) :
    8^n * ∑ p : Fin n → B, (2:ℕ)^((univ.filter fun i => p i ∈ s).card) ≤
      (9 * Fintype.card B)^n := by
  let w (b : B) := if b ∈ s then 2 else (1:ℕ)
  have point (p : Fin n → B) :
      2^((univ.filter fun i => p i ∈ s).card) = ∏ i, w (p i) := by
    simp [w,prod_ite]
  have cost : 8 * ∑ b, w b ≤ 9 * Fintype.card B := by
    have e (b : B) : w b = 1 + if b ∈ s then 1 else 0 := by
      by_cases h : b ∈ s <;> simp [w,h]
    simp only [e, sum_add_distrib]
    rw [sum_ite, sum_const_zero, add_zero]
    simpa using (show 8 * (Fintype.card B + s.card) ≤ 9 * Fintype.card B by omega)
  simp_rw [point]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => B) (fun _ x => w x),
    prod_const,card_univ,Fintype.card_fin,← mul_pow]
  exact Nat.pow_le_pow_left cost _

theorem simultaneous [Nonempty B] (s : A → Finset B)
    (low : ∀ a, 8*(s a).card ≤ Fintype.card B) (size : Fintype.card A ≤ 2^N) :
    ∃ p : Fin (8*N) → B, ∀ a,
      (univ.filter fun i => p i ∈ s a).card ≤ 4*N := by
  let w (p : Fin (8*N) → B) (a : A) := 2 ^ (univ.filter fun i => p i ∈ s a).card
  have cost : ∑ p, ∑ a, w p a ≤ ∑ _p : Fin (8*N) → B, (2:ℕ)^(4*N) := by
    apply le_of_mul_le_mul_left _ (show 0 < (8:ℕ)^(8*N) by positivity)
    rw [sum_comm,mul_sum]
    refine (sum_le_sum (fun a _ => moment_bad (s a) (low a) (8*N))).trans ?_
    rw [sum_const,card_univ,smul_eq_mul,sum_const,card_univ,smul_eq_mul,
      Fintype.card_fun,Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ size).trans ?_
    calc
      _ = (2*9^8)^N * Fintype.card B^(8*N) := by
        rw [mul_pow 9,← mul_assoc, pow_mul 9, ← mul_pow]
      _ ≤ (8^8*2^4)^N * Fintype.card B^(8*N) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [mul_pow,← pow_mul,← pow_mul]; ac_rfl
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty cost
  refine ⟨p,fun a => le_of_not_gt fun neg => ?_⟩
  have e : w p a ≤ ∑ x, w p x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) neg).not_ge (e.trans hp)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A tuple misses a large set or visits an exceptional set with small probability. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {A B : Type} [Fintype A] [Fintype B] {k : ℕ}

def misses (k : ℕ) (s : Finset B) : Finset (Fin k → B) :=
  Fintype.piFinset fun _ => sᶜ

def visit (k : ℕ) (s : Finset B) : Finset (Fin k → B) :=
  univ.biUnion fun j : Fin k => Fintype.piFinset fun i => if i = j then s else univ

theorem misses_size (k : ℕ) (s : Finset B) :
    (misses k s).card = (Fintype.card B - s.card)^k := by
  simp [misses,Fintype.card_piFinset,card_compl]

theorem visit_size (k : ℕ) (s : Finset B) :
    (visit k s).card ≤ k * (s.card * Fintype.card B^(k-1)) := by
  refine card_biUnion_le.trans ?_
  have size (j : Fin k) :
      (Fintype.piFinset (fun i : Fin k => if i = j then s else univ)).card =
        s.card * Fintype.card B^(k-1) := by
    rw [Fintype.card_piFinset]
    have a : (univ.filter fun x => x = j) = ({j} : Finset (Fin k)) := by ext; simp
    have b : (univ.filter fun x => ¬x = j) = ({j} : Finset (Fin k))ᶜ := by ext; simp
    simp only [apply_ite Finset.card,prod_ite,a,b,prod_const,card_compl,card_singleton,
      pow_one,card_univ,Fintype.card_fin]
  simp [size]

theorem visits {s : Finset B} {u : Fin k → B} (i : Fin k) (h : u i ∈ s) :
    u ∈ visit k s := by
  refine mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro j
  by_cases e : j = i
  · simpa [e] using h
  simp [e]

theorem does_hit {s : Finset B} {u : Fin k → B} (h : u ∉ misses k s) :
    ∃ i, u i ∈ s := by
  by_contra! f
  exact h (Fintype.mem_piFinset.mpr fun i => mem_compl.mpr (f i))

def tests (k : ℕ) (s : Finset B) (a : A → Finset B) :=
  visit k s ∪ univ.biUnion fun i => misses k (a i)

theorem tests_small (s : Finset B) (a : A → Finset B) (pos : 0 < k)
    (tiny : 16 * k * s.card ≤ Fintype.card B)
    (rate : ∀ i, 16 * Fintype.card A * (Fintype.card B - (a i).card)^k ≤ Fintype.card B^k) :
    8 * (tests k s a).card ≤ Fintype.card (Fin k → B) := by
  let bad := fun i => misses k (a i)
  let d := Fintype.card B
  have u : 16 * (visit k s).card ≤ d^k := by
    refine (Nat.mul_le_mul_left 16 (visit_size k s)).trans ?_
    calc
      _ = 16 * k * s.card * d^(k-1) := by dsimp [d]; ac_rfl
      _ ≤ d * d^(k-1) := Nat.mul_le_mul_right _ tiny
      _ = d^k := by rw [← pow_succ', Nat.sub_add_cancel pos]
  have v : 16 * (univ.biUnion bad).card ≤ d^k := by
    by_cases q : Fintype.card A = 0
    · have : IsEmpty A := Fintype.card_eq_zero_iff.mp q
      simp
    apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero q)
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)).trans ?_
    rw [← mul_assoc,mul_comm (Fintype.card A),mul_sum]
    refine (sum_le_sum (fun i _ => (show 16 * Fintype.card A * (bad i).card ≤ d^k by
      rw [show (bad i).card = _ from misses_size k _]
      exact rate i))).trans ?_
    simp
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul_left 8 (card_union_le (visit k s) (univ.biUnion bad))).trans
    (by dsimp [d] at u v; omega)

set_option exponentiation.threshold 1500000

theorem sampling_rate {t n x m : ℕ} (big : 6000001 ≤ t) (large : n ≤ 32*x)
    (cap : m ≤ t^13062) :
    16*m*(n-x)^(32*t^4) ≤ n^(32*t^4) := by
  have tp : 0 < t := by omega
  have a : 32*(n-x) ≤ 31*n := by omega
  have b : 2*(n-x)^32 ≤ n^32 := by
    apply le_of_mul_le_mul_left _ (show 0 < (31:ℕ)^32 by positivity)
    rw [← mul_assoc, ← mul_pow]
    refine (Nat.mul_le_mul_right _ (by decide : 31^32*2 ≤ (32:ℕ)^32)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left a _
  have c : 16*m ≤ 2^(t^4) := by
    refine (Nat.mul_le_mul (by omega : 16 ≤ t) cap).trans ?_
    rw [← pow_succ']
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_succ' t 3]
    exact Nat.mul_le_mul_left _ ((by omega : 13062+1 ≤ t).trans (Nat.le_self_pow (by decide) t))
  refine (Nat.mul_le_mul_right _ c).trans ?_
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left b _

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One collection of index tuples suffices simultaneously for all lists of eigenvalues and permutations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {A B : Type} [Fintype A] [Fintype B] {t k N : ℕ}

def width (t : ℕ) := 32*t^4

def Adequate (A : Type) [Fintype A] (p : Fin (8*N) → Fin (width t) → B) : Prop :=
  ∀ (s : Finset B) (a : A → Finset B), 16 * width t * s.card ≤ Fintype.card B →
    (∀ i, Fintype.card B ≤ 32*(a i).card) →
    ∃ U : Finset (Fin (8*N)), 4*N ≤ U.card ∧
      ∀ v ∈ U, (∀ i, p v i ∉ s) ∧ ∀ j, ∃ i, p v i ∈ a j

set_option exponentiation.threshold 1500000

theorem universal [Nonempty B] (big : 6000001 ≤ t)
    (cap : Fintype.card A ≤ t^13062)
    (size : Fintype.card B * (1+Fintype.card A) ≤ N) :
    ∃ p : Fin (8*N) → Fin (width t) → B, Adequate A p := by
  let C := Finset B × (A → Finset B)
  let ok (c : C) := 16 * width t * c.1.card ≤ Fintype.card B ∧
    ∀ i, Fintype.card B ≤ 32*(c.2 i).card
  let bad (c : C) : Finset (Fin (width t) → B) :=
    if ok c then tests (width t) c.1 c.2 else ∅
  have rate (c : C) : 8 * (bad c).card ≤ Fintype.card (Fin (width t) → B) := by
    by_cases h : ok c
    · rw [show bad c = _ from ite_eq_left h]
      exact tests_small c.1 c.2 (Nat.mul_pos (by decide) (pow_pos (by omega) _))
        h.1 (fun i => sampling_rate big (h.2 i) cap)
    simp [bad,h]
  have sz : Fintype.card C ≤ 2^N := by
    unfold C
    rw [Fintype.card_prod,
      Fintype.card_fun,Fintype.card_finset,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [mul_add,mul_one] at size; exact size)
  obtain ⟨p,hp⟩ := simultaneous bad rate sz
  refine ⟨p,?_⟩
  intro s a tiny large
  let c : C := (s,a)
  have lo := hp c
  let U := (univ.filter fun i => p i ∈ bad c)ᶜ
  refine ⟨U,by unfold U; rw [card_compl,Fintype.card_fin]; exact (show 4*N ≤ 8*N-4*N by omega).trans (Nat.sub_le_sub_left lo _),?_⟩
  intro v hv
  have h : p v ∉ bad c := fun e => mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [show bad c = tests (width t) s a from ite_eq_left (show ok c from ⟨tiny,large⟩)] at h
  exact ⟨fun i hi => h (mem_union.mpr (Or.inl (visits i hi))),
    fun j => does_hit fun e => h (mem_union.mpr
      (Or.inr (mem_biUnion.mpr ⟨j,mem_univ _,e⟩)))⟩

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Small first moment on the circle forces two substantial and uniformly separated sets of indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B]

theorem real_part (f : B → ℝ) (unit : ∀ i, |f i| ≤ 1)
    (small : |∑ i, f i| ≤ Fintype.card B / (100:ℝ))
    (big : (Fintype.card B : ℝ) / 2 ≤ ∑ i, (f i)^2) :
    Fintype.card B ≤ 32 * (univ.filter fun i => 1/8 ≤ f i).card := by
  have pt (i : B) : (f i)^2 + f i ≤ 1/4 + if 1/8 ≤ f i then 2 else 0 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (unit i)
    split_ifs with h
    · nlinarith
    nlinarith
  have e := sum_le_sum (s := univ) (fun i _ => pt i)
  rw [sum_add_distrib,sum_add_distrib,sum_ite,sum_const_zero,add_zero,
    sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at e
  suffices (Fintype.card B : ℝ) ≤ 32 * (univ.filter fun i => 1/8 ≤ f i).card by
    exact_mod_cast this
  linarith only [e,big,(abs_le.mp small).1, Nat.cast_nonneg (α := ℝ) (Fintype.card B)]

theorem real_parts (z : B → ℂ) (f : B → ℝ) (unit : ∀ i, |f i| ≤ 1)
    (small : |∑ i, f i| ≤ Fintype.card B / (100:ℝ))
    (big : (Fintype.card B : ℝ) / 2 ≤ ∑ i, (f i)^2)
    (lip : ∀ i j, f i - f j ≤ ‖z i - z j‖) :
    ∃ s : Bool → Finset B, (∀ q, Fintype.card B ≤ 32*(s q).card) ∧
      ∀ i ∈ s true, ∀ j ∈ s false, 1/4 ≤ ‖z i - z j‖ := by
  refine ⟨fun q => if q then univ.filter (fun i => 1/8 ≤ f i)
    else univ.filter (fun i => 1/8 ≤ -f i),?_,?_⟩
  · rintro (_|_)
    · exact real_part (fun i => -f i) (by simpa using unit) (by simpa using small) (by simpa using big)
    exact real_part f unit small big
  intro i hi j hj
  simp at hi hj
  linarith only [hi,hj,lip i j]

theorem circle_parts (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1)
    (small : ‖∑ i, z i‖ ≤ Fintype.card B / (100:ℝ)) :
    ∃ s : Bool → Finset B, (∀ q, Fintype.card B ≤ 32*(s q).card) ∧
      ∀ i ∈ s true, ∀ j ∈ s false, 1/4 ≤ ‖z i - z j‖ := by
  have e : (∑ i, (z i).re^2) + (∑ i, (z i).im^2) = Fintype.card B := by
    rw [← sum_add_distrib]
    have pt (i : B) : (z i).re^2 + (z i).im^2 = 1 := by
      rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,unit,one_pow]
    simp [pt]
  by_cases h : (Fintype.card B : ℝ)/2 ≤ ∑ i, (z i).re^2
  · refine real_parts z (fun i => (z i).re)
      (fun i => (Complex.abs_re_le_norm _).trans (unit i).le) ?_ h ?_
    · rw [← Complex.re_sum]
      exact (Complex.abs_re_le_norm _).trans small
    intro i j
    rw [← Complex.sub_re]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  refine real_parts z (fun i => (z i).im)
    (fun i => (Complex.abs_im_le_norm _).trans (unit i).le) ?_ (by linarith) ?_
  · rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans small
  intro i j
  rw [← Complex.sub_im]
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A good tuple has an approximate common order and a visible separation at every smaller positive power. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B C : Type} [Fintype B] {H M N t r : ℕ} {ε : ℝ}

structure Good (H r : ℕ) (z : C → ℂ) : Prop where
  pos : 0 < r
  unit : ∀ i, ‖z i‖ = 1
  top : ∀ i, ‖(z i)^r - 1‖ ≤ 8/H
  earlier : ∀ j, 0 < j → j < r → ∃ i, 1/8 ≤ ‖(z i)^j - 1‖

def ratios (z : B → ℂ) (a : C) (p : C → B) : C → ℂ :=
  fun i => z (p i) * conj (z (p a))

omit [Fintype B] in
theorem ratios_unit (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1) (a : C) (p : C → B) (i : C) :
    ‖ratios z a p i‖ = 1 :=
  unit_mul (unit _) (unit _)

omit [Fintype B] in
theorem ratios_power (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1)
    (a : C) (p : C → B) (i : C) (j : ℕ) :
    ‖(ratios z a p i)^j - 1‖ = ‖(z (p i))^j - (z (p a))^j‖ := by
  rw [ratios,mul_pow,← map_pow,shift (by rw [norm_pow,unit,one_pow])]

theorem tests_of_moments (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1)
    (small : ∀ j, 0 < j → j < r → ‖∑ i, (z i)^j‖ ≤ Fintype.card B / (100:ℝ)) (M : ℕ) :
    ∃ s : Fin M × Bool → Finset B, (∀ q, Fintype.card B ≤ 32*(s q).card) ∧
      ∀ j : Fin M, j.val+1 < r →
        ∀ i ∈ s (j,true), ∀ l ∈ s (j,false), 1/4 ≤ ‖(z i)^(j.val+1)-(z l)^(j.val+1)‖ := by
  have e (j : Fin M) : ∃ a : Bool → Finset B, (∀ q, Fintype.card B ≤ 32*(a q).card) ∧
      (j.val+1 < r → ∀ i ∈ a true, ∀ l ∈ a false,
         1/4 ≤ ‖(z i)^(j.val+1)-(z l)^(j.val+1)‖) := by
    by_cases h : j.val+1 < r
    · obtain ⟨s,g,f⟩ := circle_parts (fun i => (z i)^(j.val+1))
        (by intro i; rw [norm_pow,unit,one_pow]) (small _ (by omega) h)
      exact ⟨s,g,fun _ => f⟩
    exact ⟨fun _ => univ,by intro; rw [card_univ]; omega,fun b => (h b).elim⟩
  choose a g f using e
  exact ⟨fun q => a q.1 q.2,fun q => g _ _,f⟩

omit [Fintype B] in
theorem Good.of_hits {a : C} {p : C → B} {z : B → ℂ} (unit : ∀ i, ‖z i‖ = 1)
    (pos : 0 < r) (size : r ≤ M) (s : Fin M × Bool → Finset B)
    (sep : ∀ j : Fin M, j.val+1 < r →
      ∀ i ∈ s (j,true), ∀ l ∈ s (j,false), 1/4 ≤ ‖(z i)^(j.val+1)-(z l)^(j.val+1)‖)
    (hit : ∀ q, ∃ i, p i ∈ s q)
    (arc : ∀ i j, ‖(z (p i))^r-(z (p j))^r‖ ≤ 8/H) : Good H r (ratios z a p) := by
  refine ⟨pos,ratios_unit z unit a p,?_,?_⟩
  · intro i
    rw [ratios_power z unit]
    exact arc i a
  rintro (_|j) jp hj
  · omega
  let b : Fin M := ⟨j,by omega⟩
  obtain ⟨i,hi⟩ := hit (b,true)
  obtain ⟨l,hl⟩ := hit (b,false)
  have e : 1/4 ≤ ‖(z (p i))^(j+1)-(z (p l))^(j+1)‖ := sep b hj _ hi _ hl
  by_contra! h
  simp_rw [ratios_power z unit] at h
  have g := e.trans (norm_sub_le_norm_sub_add_norm_sub _ ((z (p a))^(j+1)) _)
  rw [norm_sub_rev ((z (p a))^(j+1))] at g
  linarith only [g,h i,h l]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Finite entropy of separated tuples on the torus by rounding both real coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {C : Type} {M : ℕ} {x y : ℝ} {z w : ℂ}

def binNum (M : ℕ) (x : ℝ) := ⌊(x+1)*(128*M)⌋₊

theorem bin_small (u : |x| ≤ 1) (M : ℕ) : binNum M x < 256*M+1 := by
  have a : 0 ≤ x+1 := by linarith [(abs_le.mp u).1]
  apply (Nat.floor_lt (mul_nonneg a (by positivity : (0:ℝ) ≤ 128*M))).mpr
  push_cast
  nlinarith only [(abs_le.mp u).2,Nat.cast_nonneg (α := ℝ) M]

theorem bin_close (u : |x| ≤ 1) (v : |y| ≤ 1) (e : binNum M x = binNum M y) :
    128*(M:ℝ)*|x-y| < 1 := by
  have low (z : ℝ) (h : |z| ≤ 1) :
      (binNum M z : ℝ) ≤ (z+1)*(128*M) :=
    Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp h).1]) (by positivity))
  have high (z : ℝ) : (z+1)*(128*M) < (binNum M z : ℝ)+1 := Nat.lt_floor_add_one _
  have a := low x u
  have b := high x
  rw [e] at a b
  rw [← abs_of_nonneg (show 0 ≤ (128:ℝ)*M by positivity),← abs_mul,abs_lt]
  constructor <;> linarith only [a,b,low y v,high y]

def encode (M : ℕ) (x : C → ℂ) (i : C) := (binNum M (x i).re,binNum M (x i).im)

def Apart (M : ℕ) (x y : C → ℂ) := ∃ i, 1 ≤ 32 * (M:ℝ) * ‖x i-y i‖

instance : Std.Symm (Apart (C := C) M) where
  symm _ _ h := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,by rwa [norm_sub_rev]⟩

theorem encode_close (u : ‖z‖ = 1) (v : ‖w‖ = 1)
    (r : binNum M z.re = binNum M w.re) (i : binNum M z.im = binNum M w.im) :
    32 * (M:ℝ)*‖z-w‖ < 1 := by
  have a := bin_close ((Complex.abs_re_le_norm _).trans u.le)
    ((Complex.abs_re_le_norm _).trans v.le) r
  have b := bin_close ((Complex.abs_im_le_norm _).trans u.le)
    ((Complex.abs_im_le_norm _).trans v.le) i
  have c := Complex.norm_le_abs_re_add_abs_im (z-w)
  rw [Complex.sub_re,Complex.sub_im] at c
  linarith only [a,b,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) M)]

def binCount (M k : ℕ) := ((256*M+1)*(256*M+1))^k

theorem count_bins [Fintype C] (S : Finset (C → ℂ)) (u : ∀ x ∈ S, ∀ i, ‖x i‖ = 1)
    (sep : (S : Set (C → ℂ)).Pairwise (Apart M)) :
    S.card ≤ binCount M (Fintype.card C) := by
  let a := range (256*M+1)
  let T := Fintype.piFinset (fun _ : C => a ×ˢ a)
  have h : T.card = binCount M (Fintype.card C) := by
    simp [T,Fintype.card_piFinset,a,binCount]
  rw [← h]
  apply card_le_card_of_injOn (encode M)
  · intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_product.mpr ⟨mem_range.mpr (bin_small ((Complex.abs_re_le_norm _).trans
      (u x hx i).le) _),mem_range.mpr (bin_small ((Complex.abs_im_le_norm _).trans
      (u x hx i).le) _)⟩
  intro x hx y hy e
  by_contra ne
  obtain ⟨i,g⟩ := sep hx hy ne
  exact g.not_gt (encode_close (u x hx i) (u y hy i)
    (congrArg Prod.fst (congrFun e i)) (congrArg Prod.snd (congrFun e i)))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A maximal separated set of approximate order tuples includes the identity. Its covering radius improves by the gap between orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {C : Type} {M H r l : ℕ} {x y : C → ℂ}

theorem Good.separate (p : Good H r x) (q : Good H l y) (a : r < l) (b : r ≤ M)
    (h : 128 ≤ H) : Apart M x y := by
  obtain ⟨i,hi⟩ := q.earlier r p.pos a
  have u := powers_lip (p.unit i).le (q.unit i).le r
  have g := (norm_sub_le_norm_sub_add_norm_sub ((y i)^r) ((x i)^r) 1)
  rw [norm_sub_rev ((y i)^r) ((x i)^r)] at g
  have d : 8/(H:ℝ) ≤ 1/16 := by
    have hp : (128:ℝ) ≤ H := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith : (0:ℝ) < H)]
    linarith
  refine ⟨i,?_⟩
  linarith only [hi,g,p.top i,d,u,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr b) (norm_nonneg (x i-y i))]

theorem Good.near (p : Good H r x) (q : Good H l y) (a : r ≤ M) (b : l ≤ M)
    (h : 128 ≤ H) (close : ¬ Apart M x y) : ∀ i, ‖x i-y i‖ ≤ 32/H := by
  have e : r = l := le_antisymm (le_of_not_gt fun v =>
    close (Std.Symm.symm _ _ (q.separate p v b h)))
    (le_of_not_gt fun v => close (p.separate q v a h))
  subst l
  intro i
  have d : (r:ℝ)*‖x i-y i‖ ≤ 1/2 := by
    have v : 32*(M:ℝ)*‖x i-y i‖ < 1 := lt_of_not_ge (fun w => close ⟨i,w⟩)
    linarith only [v,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr a) (norm_nonneg (x i-y i))]
  have g := (norm_sub_le_norm_sub_add_norm_sub ((x i)^r) 1 ((y i)^r))
  rw [norm_sub_rev 1] at g
  have t := g.trans (add_le_add (p.top i) (q.top i))
  refine (invert_power (p.unit i) (q.unit i) p.pos d).trans ?_
  exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem good_one (H : ℕ) : Good H 1 (1 : C → ℂ) := by
  refine ⟨by decide,by simp,?_,by intro j p q; omega⟩
  intro i
  simp
  positivity

structure Centers (H M : ℕ) (S : Finset (C → ℂ)) : Prop where
  one : 1 ∈ S
  valid : ∀ x ∈ S, ∃ r, r ≤ M ∧ Good H r x
  apart : (S : Set (C → ℂ)).Pairwise (Apart M)

theorem Centers.unit {S : Finset (C → ℂ)} (p : Centers H M S) (x : C → ℂ)
    (hx : x ∈ S) (i : C) : ‖x i‖ = 1 := by
  obtain ⟨_,_,g⟩ := p.valid x hx
  exact g.unit i

variable [Fintype C]

theorem Centers.bound {S : Finset (C → ℂ)} (p : Centers H M S) :
    S.card ≤ binCount M (Fintype.card C) :=
  count_bins S p.unit p.apart

theorem get_centers (C : Type) [Fintype C] (h : 128 ≤ H) (m : 0 < M) :
    ∃ S : Finset (C → ℂ), Centers H M S ∧
      ∀ r, 2 ≤ r → r ≤ M → ∀ x, Good H r x →
        ∃ y ∈ S, y ≠ 1 ∧ ∀ i, ‖x i-y i‖ ≤ 32/H := by
  let P (n : ℕ) := ∃ S : Finset (C → ℂ), Centers H M S ∧ S.card = n
  have a : Centers H M ({1} : Finset (C → ℂ)) := by
    refine ⟨by simp,?_,by simp⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨1,m,good_one _⟩
  obtain ⟨S,p,card⟩ := Nat.findGreatest_spec (P := P) a.bound ⟨_,a,rfl⟩
  refine ⟨S,p,?_⟩
  intro r rlow rhi x gx
  have ext : ∃ y ∈ S, ¬ Apart M x y := by
    by_contra! fail
    have n : x ∉ S := by
      intro hx
      obtain ⟨i,e⟩ := fail x hx
      norm_num at e
    have q : Centers H M (insert x S) := by
      refine ⟨mem_insert_of_mem p.one,?_,?_⟩
      · intro z hz
        rcases mem_insert.mp hz with eq|u
        · subst z; exact ⟨r,rhi,gx⟩
        exact p.valid z u
      rw [coe_insert]
      exact p.apart.insert_of_symm (fun y hy _ => fail y hy)
    have g := Nat.le_findGreatest (P := P) q.bound ⟨_,q,rfl⟩
    rw [card_insert_of_notMem n,← card] at g
    omega
  obtain ⟨y,hy,cl⟩ := ext
  obtain ⟨l,le,gy⟩ := p.valid y hy
  refine ⟨y,hy,?_,gx.near gy rhi le h cl⟩
  rintro rfl
  exact cl (Std.Symm.symm _ _ ((good_one H).separate gx (by omega) m h))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Tensor geometric kernels at length linear in the order bound distinguish all selected centers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {C : Type} [Fintype C] {x y z : C → ℂ} {M m L : ℕ}

def kernel (L m : ℕ) (z x : C → ℂ) : ℂ :=
  (∏ i, axis L (x i * conj (z i)))^m

theorem kernel_one (lp : 0 < L) (a : ∀ i, ‖x i‖ = 1) (m : ℕ) :
    kernel L m x x = 1 := by
  simp [kernel,self (a _),axis_one lp]

theorem kernel_bound (lp : 0 < L) (u : ∀ i, ‖z i‖ = 1) (a : ∀ i, ‖x i‖ = 1)
    (m : ℕ) : ‖kernel L m z x‖ ≤ 1 := by
  rw [kernel,norm_pow]
  exact pow_le_one₀ (norm_nonneg _)
    (product_bound _ (fun i => axis_bound lp (unit_mul (a i) (u i))) _)

theorem kernel_small (p : 0 < M) (u : ∀ i, ‖z i‖ = 1) (a : ∀ i, ‖x i‖ = 1)
    (h : Apart M x z) (m : ℕ) :
    ‖kernel (128*M) m z x‖ ≤ (1/2:ℝ)^m := by
  obtain ⟨i,hi⟩ := h
  have lp : 0 < 128*M := by positivity
  have e : ‖axis (128*M) (x i*conj (z i))‖ ≤ 1/2 := by
    apply axis_small lp (unit_mul (a i) (u i))
    rw [shift (u i)]
    push_cast
    linarith only [hi]
  rw [kernel,norm_pow,← mul_prod_erase _ _ (mem_univ i),norm_mul]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_right (norm_nonneg _)
    (product_bound _ (fun j => axis_bound lp (unit_mul (a j) (u j))) _)).trans e) _

theorem kernel_lip (lp : 0 < L) (u : ∀ i, ‖z i‖ = 1)
    (a : ∀ i, ‖x i‖ = 1) (b : ∀ i, ‖y i‖ = 1)
    {d : ℝ} (h : ∀ i, ‖x i-y i‖ ≤ d) (m : ℕ) :
    ‖kernel L m z x - kernel L m z y‖ ≤ m * (Fintype.card C * (L*d)) := by
  let f := fun w : C → ℂ => fun i => axis L (w i*conj (z i))
  have s (i : C) : ‖f x i‖ ≤ 1 := axis_bound lp (unit_mul (a i) (u i))
  have t (i : C) : ‖f y i‖ ≤ 1 := axis_bound lp (unit_mul (b i) (u i))
  have e (i : C) : ‖f x i-f y i‖ ≤ L*d := by
    refine (axis_lip lp (unit_mul (a i) (u i)) (unit_mul (b i) (u i))).trans ?_
    rw [← sub_mul,norm_mul,Complex.norm_conj,u i,mul_one]
    exact mul_le_mul_of_nonneg_left (h i) (by positivity)
  refine (powers_lip (product_bound _ s univ) (product_bound _ t univ) m).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [card_univ] using product_lip _ _ s t e univ

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Finite interpolation by a nearly diagonal matrix with control of the sum of absolute coefficients. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {D : Type} [Fintype D] {A : D → D → ℂ} {δ : ℝ}

def evalMatrix (A : D → D → ℂ) : (D → ℂ) →ₗ[ℂ] (D → ℂ) where
  toFun c b := ∑ a, c a * A a b
  map_add' c d := by ext1 b; simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' r c := by ext1 b; simp [mul_assoc,mul_sum]

theorem eval_close (diag : ∀ i, A i i = 1) (off : ∀ i j, i ≠ j → ‖A i j‖ ≤ δ)
    (dn : 0 ≤ δ) (c : D → ℂ) :
    (∑ b, ‖c b‖) ≤ (∑ b, ‖evalMatrix A c b‖) +
      (∑ b, ‖c b‖) * (Fintype.card D * δ) := by
  have step (b : D) : ‖c b‖ ≤ ‖evalMatrix A c b‖ + ∑ a, ‖c a‖*δ := by
    have e : c b - evalMatrix A c b =
        ∑ a, ((if a = b then c a else 0) - c a*A a b) := by
      rw [sum_sub_distrib]
      simp [evalMatrix]
    refine (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans ?_))
    rw [e]
    refine norm_sum_le_of_le _ ?_
    intro a _
    by_cases h : a = b
    · subst a
      simp [diag,mul_nonneg (norm_nonneg _) dn]
    rw [ite_eq_right h,zero_sub,norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_left (off a b h) (norm_nonneg _)
  refine (sum_le_sum (s := univ) (fun b _ => step b)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul]
  ring

theorem eval_injective (diag : ∀ i, A i i = 1) (off : ∀ i j, i ≠ j → ‖A i j‖ ≤ δ)
    (dn : 0 ≤ δ) (small : Fintype.card D * δ < 1) :
    Function.Injective (evalMatrix A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have h := eval_close diag off dn c
  simp only [hc,Pi.zero_apply,norm_zero,sum_const_zero,zero_add] at h
  have zero : (∑ i, ‖c i‖) ≤ 0 := le_of_not_gt fun p =>
    (mul_lt_of_lt_one_right p small).not_ge h
  ext1 i
  exact norm_le_zero_iff.mp ((single_le_sum (fun _ _ => norm_nonneg _) (mem_univ i)).trans zero)

theorem interpolate (diag : ∀ i, A i i = 1) (off : ∀ i j, i ≠ j → ‖A i j‖ ≤ δ)
    (dn : 0 ≤ δ) (a : D) {b : ℝ} (bp : 0 < b) (small : b*(Fintype.card D * δ) ≤ b-1) :
    ∃ c : D → ℂ, (∑ i, ‖c i‖) ≤ b ∧
      ∀ j, ∑ i, c i * A i j = if j = a then 1 else 0 := by
  have d : Fintype.card D * δ < 1 := by
    apply lt_of_mul_lt_mul_left _ bp.le
    linarith only [small]
  have f := LinearMap.injective_iff_surjective.mp (eval_injective diag off dn d)
  obtain ⟨c,hc⟩ := f (fun j => if j = a then 1 else 0)
  refine ⟨c,?_,fun j => congrFun hc j⟩
  have h := eval_close diag off dn c
  rw [hc] at h
  have e : ∑ i : D, ‖if i = a then (1:ℂ) else 0‖ = 1 := by simp [apply_ite norm]
  rw [e] at h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr d)
  linarith only [h,small]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A single polynomial detects all short orders on tuples, including approximate roots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {C : Type} [Fintype C] {M m H : ℕ} {b : ℝ}

def interpolateAt (M m : ℕ) {S : Finset (C → ℂ)} (c : S → ℂ) (x : C → ℂ) : ℂ :=
  ∑ z : S, c z * kernel (128*M) m z.val x

structure Interpolator (M m H : ℕ) (b : ℝ) (C : Type) [Fintype C] where
  S : Finset (C → ℂ)
  c : S → ℂ
  mass : (∑ z, ‖c z‖) ≤ b
  centers : Centers H M S
  length : 0 < M
  one : interpolateAt M m c 1 = 1
  vanish : ∀ r, 2 ≤ r → r ≤ M → ∀ x, Good H r x →
    ∃ y ∈ S, interpolateAt M m c y = 0 ∧ ∀ i, ‖x i-y i‖ ≤ 32/H

theorem interpolator_exists (C : Type) [Fintype C] (h : 128 ≤ H) (p : 0 < M)
    (bp : 0 < b) (small : b * (binCount M (Fintype.card C) * (1/2:ℝ)^m) ≤ b-1) :
    Nonempty (Interpolator M m H b C) := by
  obtain ⟨S,v,cover⟩ := get_centers C h p
  let K := fun i j : S => kernel (128*M) m i.val j.val
  have diag (i : S) : K i i = 1 :=
    kernel_one (by positivity) (v.unit _ i.property) _
  have off (i j : S) (ne : i ≠ j) : ‖K i j‖ ≤ (1/2:ℝ)^m :=
    kernel_small p (v.unit _ i.property) (v.unit _ j.property)
      (v.apart j.property i.property (fun e => ne (Subtype.ext e.symm))) m
  let a : S := ⟨1,v.one⟩
  have cap : b * (Fintype.card S * (1/2:ℝ)^m) ≤ b-1 := by
    rw [Fintype.card_coe]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr v.bound) (by positivity)) bp.le).trans small
  obtain ⟨c,mass,test⟩ := interpolate diag off (by positivity) a bp cap
  refine ⟨⟨S,c,mass,v,p,?_,?_⟩⟩
  · exact (test a).trans (ite_eq_left rfl)
  intro r lo hi x gx
  obtain ⟨y,hy,ne,g⟩ := cover r lo hi x gx
  refine ⟨y,hy,?_,g⟩
  exact (test ⟨y,hy⟩).trans (ite_eq_right (fun e => ne (congrArg Subtype.val e)))

namespace Interpolator

variable (f : Interpolator M m H b C)

def eval (x : C → ℂ) := interpolateAt M m f.c x

theorem exact_one : f.eval 1 = 1 := f.one

theorem bound (x : C → ℂ) (unit : ∀ i, ‖x i‖ = 1) : ‖f.eval x‖ ≤ b := by
  have lp : 0 < 128*M := Nat.mul_pos (by decide) f.length
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans f.mass)
  intro z _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (kernel_bound lp
    (f.centers.unit _ z.property) unit m)

theorem close {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ M) {x : C → ℂ} (g : Good H r x) :
    ‖f.eval x‖ ≤ b * (m * (Fintype.card C * (((128*M:ℕ):ℝ)*(32/H)))) := by
  obtain ⟨y,hy,e,d⟩ := f.vanish r lo hi x g
  have lp : 0 < 128*M := Nat.mul_pos (by decide) f.length
  change ‖interpolateAt M m f.c x‖ ≤ _
  rw [← sub_zero (interpolateAt M m f.c x),← e,interpolateAt,interpolateAt,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right f.mass (by positivity))
  rw [sum_mul]
  refine sum_le_sum ?_
  intro z _
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (kernel_lip lp (f.centers.unit _ z.property)
    g.unit (f.centers.unit _ hy) d m) (norm_nonneg _)

end Interpolator

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
