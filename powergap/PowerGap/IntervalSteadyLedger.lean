/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalGramBulk
public import PowerGap.PilotPrelude

/-! Deletion identities for subsets carrying one distinguished position. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

omit [Fintype I] in
theorem mark_pos (i : I) {f : Finset I → ℝ} (n : ∀ S, 0 ≤ f S) (S : Finset I) :
    0 ≤ mark i f S := by
  simp only [mark,omitOne]
  split
  · exact le_rfl
  exact n _

omit [Fintype I] in
theorem surplus_pos {f : Finset I → ℝ} (n : ∀ S, 0 ≤ f S) (S : Finset I) :
    0 ≤ surplus f S := by
  unfold surplus
  split
  · exact le_rfl
  exact n _

theorem faces_insert (q : Finset D) (T : (I → D) → ℝ) (hi : i ∉ B) :
    faces q T (insert i B) =
      pureCut q B T + down (fun _ => mark i (values q T)) B := by
  rw [faces,sum_insert hi,erase_insert hi,down]
  refine congrArg (pureCut q B T + ·) (sum_congr rfl fun j hj => ?_)
  have h : j ≠ i := fun e => hi (e ▸ hj)
  rw [mark,omitOne,ite_eq_right (fun a => hi (mem_of_mem_erase a)),erase_insert_of_ne h.symm]
  rfl

theorem mark_zero [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (hi : 1 ≤ H) (i : I) :
    mark i (values q T) ∅ ≤ 64*(finrank ℝ E:ℝ)⁻¹ + 2*ε := by
  have y := rule s pos g (show (insert i (∅ : Finset I)).card ≤ H by simpa)
    (mem_insert_self _ _)
  rw [faces_insert q T (notMem_empty i),erase_insert (notMem_empty i)] at y
  simp only [mark,omitOne,values,notMem_empty,ite_false,incident,down,sum_empty,
    show (insert i (∅ : Finset I)).card = 1 by simp,Nat.cast_one] at y ⊢
  linarith only [y,mul_le_mul_of_nonneg_left (cut_small q ∅ norm)
    (by positivity : 0 ≤ (finrank ℝ E:ℝ)⁻¹)]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! At a distinguished slot keep the actual subset size in the deletion cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

theorem incident_omit_pos (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E)
    (q : Finset D) (T : (I → D) → ℝ) (i : I) (S : Finset I) :
    0 ≤ omitOne i (incident b J K q T i) S := by
  unfold omitOne
  split
  · exact le_rfl
  exact incident_pos _ _ _ _ _ _ _

theorem branch [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (i : I) (B : Finset I) :
    surplus (mark i (values q T)) B ≤
      256*(((B.card:ℝ)+1)*omitOne i (incident b J K q T i) B) +
      32*(finrank ℝ E:ℝ)⁻¹*(down (fun _ => mark i (values q T)) B +
        2*(((B.card:ℝ)+1)*surplus (values q T) B)) + dust H B := by
  have p := values_pos q T
  have y := mark_pos i p
  have z := surplus_pos p B
  have w := incident_omit_pos b J K q T i B
  have n : 0 ≤ down (fun _ => mark i (values q T)) B := sum_nonneg fun _ _ => y _
  have nn : 0 ≤ 256*(((B.card:ℝ)+1)*omitOne i (incident b J K q T i) B) +
      32*(finrank ℝ E:ℝ)⁻¹*(down (fun _ => mark i (values q T)) B +
        2*(((B.card:ℝ)+1)*surplus (values q T) B)) := by positivity
  by_cases e : B = ∅
  · rw [surplus,ite_eq_left e]
    exact add_nonneg nn (dust_pos _ _)
  rw [surplus,ite_eq_right e,mark,omitOne]
  by_cases h : i ∈ B
  · rw [ite_eq_left h]
    exact add_nonneg nn (dust_pos _ _)
  rw [ite_eq_right h]
  by_cases m : B.card < H
  · have a : (insert i B).card ≤ H := by rw [card_insert_of_notMem h]; omega
    have r := rule_sharp s pos g a (mem_insert_self _ _)
    rw [faces_insert q T h,erase_insert h,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one] at r
    rw [omitOne,ite_eq_right h,surplus,ite_eq_right e,values,values]
    have b₁ := mul_nonneg (by positivity : 0 ≤ (finrank ℝ E:ℝ)⁻¹)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) (cut_nonneg q B T))
    linarith only [r,dust_low B err,b₁]
  exact (cut_small q _ norm).trans ((dust_high (le_of_not_gt m)).trans (le_add_of_nonneg_left nn))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The generating function for arbitrary subsets is close to its constant term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

def ordinaryCost (β d j : ℝ) := 4096*j*β^2 + 64*d⁻¹*β*j

theorem ordinary [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E) (p : 0 ≤ β) :
    weight β (surplus (values q T)) ≤
      ordinaryCost β (finrank ℝ E) (Fintype.card I) * weight β (values q T) +
      weight β (dust (I := I) H) := by
  have a := weight_le p (average_bulk s pos g norm err)
  rw [weight_add,weight_add,weight_mul,weight_mul] at a
  have y := weight_double p (basic_fee b s pos q T ord)
  have z := weight_faces p q T
  refine a.trans (add_le_add
    ((add_le_add (mul_le_mul_of_nonneg_left y (by positivity))
      (mul_le_mul_of_nonneg_left z (by positivity))).trans ?_) le_rfl)
  unfold ordinaryCost
  exact le_of_eq (by ring)

theorem center_cost {x a c e : ℝ} (p : 0 ≤ c) (z : c ≤ 1/2) (h : e ≤ 1/2)
    (y : a ≤ 1) (u : x - a ≤ c*x + e) :
    x ≤ 3 ∧ x - a ≤ 3*c + e := by
  have w : x ≤ 3 := by
    by_contra! m
    linarith only [u,y,h,m,mul_le_mul_of_nonneg_right z (by linarith only [m] : 0 ≤ x)]
  exact ⟨w,by linarith only [u,mul_le_mul_of_nonneg_left w p]⟩

theorem ordinary_small [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E) (p : 0 ≤ β)
    (small : ordinaryCost β (finrank ℝ E) (Fintype.card I) ≤ 1/2)
    (tiny : weight β (dust (I := I) H) ≤ 1/2) :
    weight β (values q T) ≤ 3 ∧ weight β (surplus (values q T)) ≤
      3*ordinaryCost β (finrank ℝ E) (Fintype.card I) + weight β (dust (I := I) H) := by
  have a := ordinary s pos g norm err ord p
  rw [weight_surplus] at a ⊢
  exact center_cost (by unfold ordinaryCost; positivity) small tiny (cut_small q ∅ norm) a

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Summing the marked recursion. A change of weight pays the factor for the number of partners. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

theorem marked_sum [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    {r : ℝ} (fee : Fee b J K q T i r) (p : 0 ≤ β) :
    weight β (surplus (mark i (values q T))) ≤
      256*(2*β*(r*weight (2*β) (values q T))) +
      32*(finrank ℝ E:ℝ)⁻¹*(β*((Fintype.card I:ℝ)*weight β (mark i (values q T))) +
        2*weight (2*β) (surplus (values q T))) + weight β (dust (I := I) H) := by
  have a := weight_le p (branch s pos g norm err i)
  rw [weight_add,weight_add,weight_mul,weight_mul,weight_add,weight_mul] at a
  have w := (weight_card p (incident_omit_pos b J K q T i)).trans
    (weight_incident (by positivity : 0 ≤ 2*β) fee)
  have v := weight_card p (surplus_pos (values_pos q T))
  have z := down_const p (mark_pos i (values_pos q T))
  exact a.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left w (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add z (mul_le_mul_of_nonneg_left v (by norm_num)))
      (by positivity))) le_rfl)

omit [DecidableEq I] in
theorem weight_dust_le (H : ℕ) (p : 0 ≤ β) :
    weight β (dust (I := I) H) ≤ weight (2*β) (dust (I := I) H) := by
  have w : β ≤ 2*β := by linarith
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ p w S.card) (dust_pos _ _)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Elementary bounds for closing the two generating-function inequalities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

structure Ledger (H : ℕ) (β d j r η : ℝ) : Prop where
  level : 1 ≤ H
  base : 0 ≤ β
  size : 1 ≤ d
  count : 0 ≤ j
  tiny : η ≤ 1/1000000
  pairs : j*β^2 ≤ η
  cross : j*β*d⁻¹ ≤ η
  harmonic : β*(r+j)^2*d⁻¹ ≤ η

variable {d j r η : ℝ}

theorem Ledger.positive (c : Ledger H β d j r η) : 0 ≤ η :=
  le_trans (by have := c.count; positivity) c.pairs

theorem Ledger.cost (c : Ledger H β d j r η) :
    ordinaryCost (2*β) d j ≤ 17000*η := by
  unfold ordinaryCost
  linarith only [c.pairs,c.cross,c.positive]

theorem Ledger.price (c : Ledger H β d j r η) :
    ordinaryCost (2*β) d j ≤ 1/2 := by
  linarith only [c.cost,c.tiny]

theorem Ledger.joint (c : Ledger H β d j r η) : β*j*d⁻¹ ≤ η := by
  rw [mul_comm β]
  exact c.cross

theorem Ledger.reduce (c : Ledger H β d j r η)
    {a a₀ x y e w : ℝ} (n : 0 ≤ a) (small : d*e ≤ η)
    (all : x ≤ 3) (extra : y ≤ 51001*η) (empty : a₀ ≤ 64*d⁻¹ + w)
    (start : d*w ≤ 1)
    (ineq : a ≤ 256*(2*β*(4*((r+j)*d⁻¹)^2*x)) +
      32*d⁻¹*(β*(j*(a+a₀)) + 2*y) + e) :
    d*a ≤ 10000000*η := by
  have pos := zero_lt_one.trans_le c.size
  have p := c.base
  have q := c.count
  have z := c.positive
  have cheap := mul_le_mul_of_nonneg_left all
    (by positivity : 0 ≤ 2048*β*((r+j)*d⁻¹)^2)
  have step : a ≤ 6144*β*((r+j)*d⁻¹)^2 +
      32*d⁻¹*(β*(j*(a+a₀)) + 2*y) + e := by linarith only [ineq,cheap]
  have m := mul_le_mul_of_nonneg_left step pos.le
  have g : d*d⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
  have h : d*d⁻¹^2 = d⁻¹ := by rw [sq,← mul_assoc,g,one_mul]
  have pay : β*j*a ≤ d*a/64 := by
    have f : β*j*d⁻¹ ≤ 1/64 := by linarith only [c.joint,c.tiny]
    have w := mul_le_mul_of_nonneg_right f (mul_nonneg pos.le n)
    rw [show β*j*d⁻¹*(d*a) = β*j*a by rw [mul_assoc,inv_mul_cancel_left₀ pos.ne']] at w
    linarith only [w]
  have fr : β*j*a₀ ≤ 65*η := by
    have g₀ : w ≤ d⁻¹ := by
      rw [← one_div,le_div_iff₀ pos,mul_comm]
      exact start
    linarith only [c.joint,mul_le_mul_of_nonneg_left
      (empty.trans (add_le_add le_rfl g₀)) (by positivity : 0 ≤ β*j)]
  have cover : d*a ≤ 6144*(β*(r+j)^2*d⁻¹) + 32*(β*j*a+β*j*a₀+2*y) + d*e := by
    refine m.trans_eq ?_
    rw [mul_add,mul_add,← mul_assoc d,← mul_assoc d,mul_pow]
    ring_nf
    grind
  linarith only [pay,fr,cover,small,extra,c.harmonic,z]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Absorb a numerical coefficient in one power of the scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

set_option exponentiation.threshold 25000000
variable {t d j k l m a : ℕ}

theorem coeff (big : 6000001 ≤ t) {c : ℝ} (h : c ≤ 6000001)
    (w : l < m) : c*power t l ≤ power t m := by
  refine (mul_le_mul_of_nonneg_right (h.trans (power_big big 1 le_rfl)) (power_pos big _).le).trans ?_
  rw [power_mul]
  exact power_mono big (by omega)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The cost of testing up to a variable order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 25000000
variable {t d j k l m a u : ℕ}

theorem tier_ceiling (big : 6000001 ≤ t) (slots : (j:ℝ) ≤ 2*power t l)
    (fit : l < (u-1) + m) :
    (j:ℝ)*(2/power t m) ≤ power t (u-1) := by
  rw [← mul_div_assoc,div_le_iff₀ (power_pos big _),power_mul]
  linarith only [slots,coeff big (by norm_num : (4:ℝ) ≤ 6000001) fit]

theorem tier_pair (big : 6000001 ≤ t) (slots : (j:ℝ) ≤ 2*power t l)
    (fit : l+1500 < m+m) :
    (j:ℝ)*(2/power t m)^2 ≤ (power t 1500)⁻¹ := by
  rw [div_pow,← mul_div_assoc,← one_div,div_le_div_iff₀ (pow_pos (power_pos big _) _)
    (power_pos big _),one_mul,sq (power t m),power_mul]
  have g := coeff big (by norm_num : (8:ℝ) ≤ 6000001) fit
  rw [← power_mul] at g
  have w := mul_le_mul_of_nonneg_left slots (power_pos big 1500).le
  linarith only [g,w]

theorem tier_cross (big : 6000001 ≤ t) (slots : (j:ℝ) ≤ 2*power t l)
    (dim : power t k ≤ (d:ℝ)) (fit : l+1500 < m+k) :
    (j:ℝ)*(2/power t m)*(d:ℝ)⁻¹ ≤ (power t 1500)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  rw [← mul_div_assoc,← div_eq_mul_inv,div_div,← one_div]
  have g := coeff big (by norm_num : (4:ℝ) ≤ 6000001) fit
  rw [← power_mul,← power_mul] at g
  have w := mul_le_mul_of_nonneg_left slots (power_pos big 1500).le
  have z := mul_le_mul_of_nonneg_left dim (power_pos big m).le
  rw [div_le_div_iff₀ (mul_pos (power_pos big _) p) (power_pos big _)]
  linarith only [g,w,z]

theorem tier_harmonic (big : 6000001 ≤ t) {r : ℝ} (pr : 0 ≤ r)
    (slots : r+j ≤ 8*power t a) (dim : power t k ≤ (d:ℝ)) (fit : a+a+1500 < m+k) :
    (2/power t m)*(r+j)^2*(d:ℝ)⁻¹ ≤ (power t 1500)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  rw [div_mul_eq_mul_div,← div_eq_mul_inv,div_div,← one_div,
    div_le_div_iff₀ (mul_pos (power_pos big _) p) (power_pos big _)]
  have g := coeff big (by norm_num : (128:ℝ) ≤ 6000001) fit
  rw [← power_mul,← power_mul,← power_mul] at g
  have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) slots 2) (power_pos big 1500).le
  have z := mul_le_mul_of_nonneg_left dim (power_pos big m).le
  linarith only [g,w,z]


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The same harmonic saving on all remainders after a diagonal restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 25000000
variable {t d j k l m a u : ℕ}

theorem empty_cost (big : 6000001 ≤ t) {r : ℝ} (pr : 0 ≤ r)
    (slots : r+j ≤ 8*power t a) (rank : r ≤ 4*power t a)
    (dim : power t k ≤ (d:ℝ)) (fit : a+a+(a+a)+530 < m+k+(k+k)) :
    (2/power t m)*(r+j)^2*(d:ℝ)⁻¹*(10*r*(d:ℝ)⁻¹)^2 ≤ (power t 530)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  have f := power_pos big m
  have g := power_pos big 530
  have w := coeff big (by norm_num : (204800:ℝ) ≤ 6000001) fit
  simp only [← power_mul] at w
  have x := mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (by positivity) slots 2)
    (pow_le_pow_left₀ pr rank 2) (by positivity) (by positivity)) g.le
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (power_pos big k).le dim 3) f.le
  field_simp
  linarith only [w,x,z]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The weighted variance estimate for a tested tensor which is harmonic in one slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

theorem close [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (harm : HarmAt b J K T i)
    {η : ℝ} (c : Ledger H β (finrank ℝ E) (Fintype.card I) qᶜ.card η)
    (low : (finrank ℝ E:ℝ)*(2*ε) ≤ 1)
    (tail : (finrank ℝ E:ℝ)*weight (2*β) (dust (I := I) H) ≤ η) :
    (finrank ℝ E:ℝ) * weight β (surplus (mark i (values q T))) ≤ 10000000*η := by
  have p := c.base
  have np : 0 ≤ 2*β := by positivity
  have e := (le_mul_of_one_le_left (weight_pos np (dust_pos (I := I) H)) c.size).trans tail
  obtain ⟨x,y⟩ := ordinary_small s pos g norm err ord np c.price
    (e.trans (c.tiny.trans (by norm_num)))
  have v := marked_sum s pos g norm err (harmonic_fee s pos h harm) p
  have w := (mul_le_mul_of_nonneg_left (weight_dust_le (I := I) H p)
    (Nat.cast_nonneg (finrank ℝ E))).trans tail
  apply c.reduce (weight_pos p (surplus_pos (mark_pos i (values_pos q T)))) w x
    (y.trans (by linarith only [c.cost,e])) (mark_zero s pos g norm c.level i) low
  rw [weight_surplus,sub_add_cancel] at *
  exact v

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An exponential moment estimate for the tail of the weighted sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

set_option exponentiation.threshold 25000000
variable {t d j k l m a : ℕ}

theorem absorb_exp (p : 0 ≤ β) (k : ℕ) (cost : (j:ℝ)*β ≤ k) :
    (2*(2*β)+1)^j ≤ ((2:ℝ)^k)^8 := by
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (2*(2*β))) j).trans ?_
  rw [← Real.exp_nat_mul]
  have m : (j:ℝ)*(2*(2*β)) ≤ ((k*4:ℕ):ℝ)*1 := by push_cast; linarith only [cost]
  refine (Real.exp_le_exp.mpr m).trans ?_
  rw [Real.exp_nat_mul]
  have a : Real.exp 1 ≤ 2^2 := by
    have w := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at w
    rw [show (1:ℝ) = (2:ℕ)*(1/2:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (w.trans (by norm_num)) _
  refine (pow_le_pow_left₀ (Real.exp_pos _).le a (k*4)).trans ?_
  rw [← pow_mul,← pow_mul,show 2*(k*4) = k*8 by ring]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The total tail of the weighted recursion at a variable cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 25000000
variable {t d j k l m a u : ℕ}

omit [DecidableEq I] in
theorem tier_tail (lo : 3 ≤ u) (big : 6000001 ≤ t) (dim : d ≤ t^3000001)
    (p : 0 ≤ β) (cost : (Fintype.card I:ℝ)*β ≤ power t (u-1)) :
    (d:ℝ)*weight (2*β) (dust (I := I) (t^u)) ≤ (power t 1500)⁻¹ := by
  rw [weight_dust,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (power_pos big _),one_mul]
  have f := absorb_exp p (t^(u-1)) cost
  have e : power t 1500 ≤ tower t (u-1) :=
    strong_dim big (Nat.pow_le_pow_right (by omega) (by omega)) _ (by omega)
  have w := strong_dim big dim (u-1) (by omega)
  refine (mul_le_mul (mul_le_mul w f (by positivity) (tower_pos _ _).le)
    e (power_pos big _).le (mul_nonneg (tower_pos _ _).le (pow_nonneg (tower_pos _ _).le 8))).trans ?_
  change tower t (u-1) * (tower t (u-1))^8 * tower t (u-1) ≤ tower t u
  rw [← pow_succ',← pow_succ]
  exact tower_raise big (by omega) (by omega)

theorem tier_dust (lo : 3 ≤ u) (hi : u ≤ 159050) (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    2*(tower t 159100)⁻¹ ≤ ((2:ℝ)^(t^u))⁻¹ ∧ (d:ℝ)*(2*(tower t 159100)⁻¹) ≤ 1 := by
  have m : 2 ≤ tower t u := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big _ (by omega))
  have a : 2*(tower t 159100)⁻¹ ≤ (tower t u)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right m (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by omega) (by omega)))
  exact ⟨a,(mul_le_mul (strong_dim big dim u (by omega)) a
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) (tower_pos _ _).le).trans_eq
      (mul_inv_cancel₀ (tower_pos _ _).ne')⟩


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Restrict the distinguished index at no loss in the complementary trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

def slotGate (w : Finset D) (i : I) (T : (I → D) → ℝ) (x : I → D) :=
  gate w (x i)*T x

omit [Fintype I] in
theorem mask_trace (w : Finset D) (M : D → D → ℝ) {j : I} (hj : j ≠ i) :
    compress (clipped w M) i j T = compress (clipped w M) i j (slotGate w i T) := by
  ext x
  change traceAt _ _ _ _ _ / _ = traceAt _ _ _ _ _ / _
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro z _
  by_cases h : a ∈ w <;> simp [slotGate,clipped,gate,h,Function.update_of_ne hj.symm]

theorem substitute_fee (W : (I → D) → ℝ) [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    {u : ℝ} (w : Finset D) (price : ∀ v, area (clipped w (colours b J K v)) ≤ u)
    (eq : ∀ j, j ≠ i → ∀ B v,
      pureCut q B (compress (clipped q (colours b J K v)) i j T) =
      pureCut q B (compress (clipped w (colours b J K v)) i j W)) :
    ∀ B, up (owed b J K q T i) B ≤ 4*(u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B W := by
  intro B
  by_cases h : i ∈ B
  · have z : up (owed b J K q T i) B = 0 :=
      sum_eq_zero fun j _ => by rw [owed,ite_eq_left (mem_insert_of_mem h)]
    rw [z]
    exact mul_nonneg (by positivity) (cut_nonneg _ _ _)
  let a : Vacant B := ⟨i,h⟩
  have v (k : UnitIndex J K) :
      ∑ j ∈ univ.erase a,
        pureCut q B (compress (clipped q (colours b J K k)) i j.val T) ≤
          (u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B W := by
    apply le_trans _ (vacant_frame q B W a _ (by positivity) (price k) (clip_cost b s pos k w))
    exact (sum_congr rfl fun j hj => eq j.val (fun e => (mem_erase.mp hj).1 (Subtype.ext e)) B k).le
  have r := sum_le_sum (s := univ) (fun k _ => v k)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at r
  rw [up_owed b J K q T a,mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_right (small_colours J K)
    (mul_nonneg (sq_nonneg _) (cut_nonneg _ _ _)))


theorem masked_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (g : HarmAt b J K T i) (B : Finset I) :
    up (owed b J K q T i) B ≤
      4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B (slotGate qᶜ i T) := by
  rw [add_mul]
  refine substitute_fee _ s pos qᶜ (fun v => clip_area b s pos v qᶜ) ?_ B
  intro j hj S v
  rw [cancel_blocks s h v i j T (g j hj v),cut_neg,mask_trace qᶜ _ hj]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Split off the empty remainder before estimating the marked recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

theorem steady_sum [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    {r w : ℝ} (fee : weight (2*β) (omitOne i (incident b J K q T i)) ≤ 2*β*(r*w)) (p : 0 ≤ β) :
    weight β (surplus (mark i (values q T))) ≤
      256*(2*β*(r*w)) +
      32*(finrank ℝ E:ℝ)⁻¹*(β*((Fintype.card I:ℝ)*weight β (mark i (values q T))) +
        2*weight (2*β) (surplus (values q T))) + weight β (dust (I := I) H) := by
  have a := weight_le p (branch s pos g norm err i)
  rw [weight_add,weight_add,weight_mul,weight_mul,weight_add,weight_mul] at a
  have w := (weight_card p (incident_omit_pos b J K q T i)).trans
    fee
  have v := weight_card p (surplus_pos (values_pos q T))
  have z := down_const p (mark_pos i (values_pos q T))
  exact a.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left w (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add z (mul_le_mul_of_nonneg_left v (by norm_num)))
      (by positivity))) le_rfl)


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Pay the harmonic term after separating the empty remainder. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {H : ℕ} {β d j r η : ℝ}

theorem Ledger.steady (c : Ledger H β d j 0 η)
    {a a₀ x y e w : ℝ} (n : 0 ≤ a) (small : d*e ≤ η)
    {δ : ℝ} (ud : η ≤ δ) (paid : β*(r+j)^2*d⁻¹*x ≤ 3*δ) (extra : y ≤ 51001*η) (empty : a₀ ≤ 64*d⁻¹ + w)
    (start : d*w ≤ 1)
    (ineq : a ≤ 256*(2*β*(4*((r+j)*d⁻¹)^2*x)) +
      32*d⁻¹*(β*(j*(a+a₀)) + 2*y) + e) :
    d*a ≤ 10000000*δ := by
  have pos := zero_lt_one.trans_le c.size
  have p := c.base
  have q := c.count
  have z := c.positive
  have m := mul_le_mul_of_nonneg_left ineq pos.le
  have g : d*d⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
  have h : d*d⁻¹^2 = d⁻¹ := by rw [sq,← mul_assoc,g,one_mul]
  have pay : β*j*a ≤ d*a/64 := by
    have f : β*j*d⁻¹ ≤ 1/64 := by linarith only [c.joint,c.tiny]
    have w := mul_le_mul_of_nonneg_right f (mul_nonneg pos.le n)
    rw [show β*j*d⁻¹*(d*a) = β*j*a by rw [mul_assoc,inv_mul_cancel_left₀ pos.ne']] at w
    linarith only [w]
  have fr : β*j*a₀ ≤ 65*η := by
    have g₀ : w ≤ d⁻¹ := by
      rw [← one_div,le_div_iff₀ pos,mul_comm]
      exact start
    linarith only [c.joint,mul_le_mul_of_nonneg_left
      (empty.trans (add_le_add le_rfl g₀)) (by positivity : 0 ≤ β*j)]
  have cover : d*a ≤ 2048*(β*(r+j)^2*d⁻¹*x) + 32*(β*j*a+β*j*a₀+2*y) + d*e := by
    refine m.trans_eq ?_
    rw [mul_add,mul_add,← mul_assoc d,← mul_assoc d,mul_pow]
    ring_nf
    grind
  linarith only [pay,fr,cover,small,extra,paid,z,ud]


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
