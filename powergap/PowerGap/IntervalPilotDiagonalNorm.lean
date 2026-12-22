/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotGramDisplacement
public import PowerGap.IntervalPilotGramTail
public import PowerGap.IntervalPilotGramWeight
public import PowerGap.IntervalPilotTierFit
public import PowerGap.IntervalPilotTierSchedule
public import PowerGap.PilotPrelude

/-! The same harmonic saving on all remainders after a diagonal restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 1200000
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The weighted variance estimate for a tested tensor which is harmonic in one slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An exponential moment estimate for the tail of the weighted sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

set_option exponentiation.threshold 1200000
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The total tail of the weighted recursion at a variable cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 1500000
variable {t d j k l m a u : ℕ}

omit [DecidableEq I] in
theorem tier_tail (lo : 3 ≤ u) (big : 6000001 ≤ t) (dim : d ≤ t^300001)
    (p : 0 ≤ β) (cost : (Fintype.card I:ℝ)*β ≤ power t (u-1)) :
    (d:ℝ)*weight (2*β) (dust (I := I) (t^u)) ≤ (power t 1500)⁻¹ := by
  rw [weight_dust,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (power_pos big _),one_mul]
  have f := absorb_exp p (t^(u-1)) cost
  have e : power t 1500 ≤ tower t (u-1) :=
    projected_dim big (Nat.pow_le_pow_right (by omega) (by omega)) _ (by omega)
  have w := projected_dim big dim (u-1) (by omega)
  refine (mul_le_mul (mul_le_mul w f (by positivity) (tower_pos _ _).le)
    e (power_pos big _).le (mul_nonneg (tower_pos _ _).le (pow_nonneg (tower_pos _ _).le 8))).trans ?_
  change tower t (u-1) * (tower t (u-1))^8 * tower t (u-1) ≤ tower t u
  rw [← pow_succ',← pow_succ]
  exact tower_raise big (by omega) (by omega)

theorem tier_dust (lo : 3 ≤ u) (hi : u ≤ 9050) (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    2*(tower t 9100)⁻¹ ≤ ((2:ℝ)^(t^u))⁻¹ ∧ (d:ℝ)*(2*(tower t 9100)⁻¹) ≤ 1 := by
  have m : 2 ≤ tower t u := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big _ (by omega))
  have a : 2*(tower t 9100)⁻¹ ≤ (tower t u)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right m (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by omega) (by omega)))
  exact ⟨a,(mul_le_mul (projected_dim big dim u (by omega)) a
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) (tower_pos _ _).le).trans_eq
      (mul_inv_cancel₀ (tower_pos _ _).ne')⟩


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Restrict the distinguished index at no loss in the complementary trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Split off the empty remainder before estimating the marked recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Pay the harmonic term after separating the empty remainder. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A diagonal restriction keeps the ordinary slots and fills the missing ones with one exceptional coordinate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

structure DiagonalLift (I W D : Type) where
  inc : I → W
  inj : Injective inc
  fill : D → (I → D) → (W → D)
  keep : ∀ a x l, fill a x (inc l) = x l
  rest : ∀ k, (∃ l, inc l = k) ∨ (∀ a x, fill a x k = a)

namespace DiagonalLift

variable (f : DiagonalLift I W D)

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] in
theorem injective (a : D) : Injective (f.fill a) := by
  intro x y h
  funext l
  rw [← f.keep a x l, ← f.keep a y l,h]

omit [Fintype I] [Fintype W] [Fintype D] [DecidableEq D] in
theorem update_fill (a : D) (x : I → D) (i : I) (d : D) :
    f.fill a (update x i d) = update (f.fill a x) (f.inc i) d := by
  funext k
  rcases f.rest k with ⟨l,rfl⟩|h
  · by_cases e : l = i
    · subst l; rw [f.keep,update_self,update_self]
    rw [f.keep,update_of_ne e,update_of_ne (f.inj.ne e),f.keep]
  by_cases e : k = f.inc i
  · rw [e,f.keep,update_self,update_self]
  rw [update_of_ne e,h,h]

end DiagonalLift

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Omit a specified row and the corresponding column, keeping their two entries equal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

variable {s : Finset I}

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem peel_old (hi : i ∈ s) (a : D) (x : ↥(s.erase i) → D) (l : ↥(s.erase i)) :
    (peel D hi).symm (a,x) (rr hi l).val = x l :=
  congrArg (fun p => p.2 l) ((peel D hi).apply_symm_apply (a,x))

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem peel_new (hi : i ∈ s) (a : D) (x : ↥(s.erase i) → D) :
    (peel D hi).symm (a,x) ⟨i,hi⟩ = a :=
  congrArg Prod.fst ((peel D hi).apply_symm_apply (a,x))

def diagonalRows (D : Type) (hi : i ∈ s) :
    DiagonalLift (↥(s.erase i) ⊕ ↥(s.erase i)) (s ⊕ s) D where
  inc := Sum.map (fun l => (rr hi l).val) (fun l => (rr hi l).val)
  inj := by
    have p : Injective fun l => (rr hi l).val := Subtype.val_injective.comp (rr hi).injective
    rintro (l|l) (m|m) e <;> simp only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
      Sum.inr.injEq,reduceCtorEq] at e ⊢ <;> exact p e
  fill a x := Sum.elim ((peel D hi).symm (a,x ∘ Sum.inl))
                        ((peel D hi).symm (a,x ∘ Sum.inr))
  keep := by
    rintro a x (l|l)
    · exact peel_old hi a (x ∘ Sum.inl) l
    exact peel_old hi a (x ∘ Sum.inr) l
  rest := by
    rintro (l|l)
    · by_cases e : l = ⟨i,hi⟩
      · subst l; exact Or.inr fun a x => peel_new hi a (x ∘ Sum.inl)
      exact Or.inl ⟨.inl ((rr hi).symm ⟨l,e⟩),rfl⟩
    by_cases e : l = ⟨i,hi⟩
    · subst l; exact Or.inr fun a x => peel_new hi a (x ∘ Sum.inr)
    exact Or.inl ⟨.inr ((rr hi).symm ⟨l,e⟩),rfl⟩

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A coefficient independent of two specified slots is represented on the remaining tensor factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

omit [DecidableEq D] in
theorem ignored_tail [Nonempty D] (j : {a // a ≠ i}) (X : (I → D) → ℝ)
    (h : Ignores i X) (k : Ignores j.val X) :
    ∃ Y : Tail j D, ∀ x, deep j Y x = X x := by
  classical
  let a : D := Classical.choice ‹Nonempty D›
  let extend (z : {m : {l // l ≠ i} // m ≠ j} → D) (l : I) :=
    if p : l = i then a else if r : (⟨l,p⟩ : {l // l ≠ i}) = j then a else z ⟨⟨l,p⟩,r⟩
  let g z := X (extend z)
  refine ⟨vector (tails j D) g,fun x => ?_⟩
  let z : {m : {l // l ≠ i} // m ≠ j} → D := fun l => x l.val.val
  have e : extend z = update (update x i a) j.val a := by
    funext l
    by_cases u : l = i
    · subst l; simp [extend, update_of_ne j.prop.symm]
    by_cases v : l = j.val
    · subst l; simp [extend,j.prop]
    have r : (⟨l,u⟩ : {l // l ≠ i}) ≠ j := fun eq => v (congrArg Subtype.val eq)
    simp [extend,u,r,update_of_ne v,z]
  change ⟪vector _ g,tails j D z⟫ = _
  rw [vector_at]
  unfold g
  rw [e,k,h]

omit [DecidableEq D] in
theorem DiagonalLift.restrict_tail [Nonempty D] (f : DiagonalLift I W D)
    (a : D) (j : {l // l ≠ i}) (X : Tail (⟨f.inc j.val,f.inj.ne j.prop⟩ :
      {l // l ≠ f.inc i}) D) :
    ∃ Y : Tail j D, ∀ x, deep j Y x =
      deep (⟨f.inc j.val,f.inj.ne j.prop⟩ : {l // l ≠ f.inc i}) X (f.fill a x) := by
  let v : {l // l ≠ f.inc i} := ⟨f.inc j.val,f.inj.ne j.prop⟩
  obtain ⟨h,k⟩ := deep_ignores v X
  refine ignored_tail j (fun x => deep v X (f.fill a x)) ?_ ?_
  · intro x d
    simp only [f.update_fill]
    exact h _ _
  intro x d
  simp only [f.update_fill]
  exact k _ _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A pair linking a retained coordinate to an exceptional one vanishes after the ordinary projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

set_option maxHeartbeats 700000 in
theorem DiagonalLift.slice_piece [Nonempty D] (f : DiagonalLift I W D)
    (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (a : D) (bad : a ∉ q)
    (p : {l // l ≠ f.inc i} × UnitIndex J K) (X : Tail p.1 D) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x * entries b (f.inc i)
          (insertPair b (tails (f.inc i) D) p.1 (unitTensor J K p.2) X) (f.fill a x) := by
  rcases p with ⟨⟨l,hl⟩,v⟩
  rcases f.rest l with ⟨r,rfl⟩|g
  · let j : {l // l ≠ i} := ⟨r,fun e => hl (congrArg f.inc e)⟩
    obtain ⟨Y,y⟩ := f.restrict_tail a j X
    refine ⟨_,insert_mem b (tails i D) j v (trim q j Y),fun x => ?_⟩
    rw [masked_entry h,trim_entry s h,insert_coordinates,insert_coordinates,term,term,y,
      f.keep,f.keep]
  refine ⟨0,(inserts b (tails i D) J K).zero_mem,fun x => ?_⟩
  have e0 : entries b i (firstOp (forbidden J K Q)ᗮ.starProjection 0) x = 0 := by rw [masked_entry h]; simp [entries]
  rw [e0]
  change (0:ℝ) = mask q x * entries b (f.inc i) (insertPair b (tails (f.inc i) D) (⟨l,hl⟩ : {k // k ≠ f.inc i})
    (unitTensor J K v) X) (f.fill a x)
  rw [insert_coordinates,term,f.keep,g a x,mask_first q i x]
  by_cases e : x i ∈ q
  · rw [block_entry s h v e bad,zero_mul,mul_zero]
  simp [gate,e]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The sum of diagonal restrictions of pair insertions is a projected sum of pair insertions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

namespace DiagonalLift

variable (f : DiagonalLift I W D)

def contract (q : Finset D) (T : (W → D) → ℝ) (x : I → D) :=
  ∑ a ∈ qᶜ, T (f.fill a x)

theorem slice [Nonempty D] (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (a : D) (bad : a ∉ q) (H : E ⊗[ℝ] Tail (f.inc i) D)
    (u : H ∈ inserts b (tails (f.inc i) D) J K) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x*entries b (f.inc i) H (f.fill a x) := by
  obtain ⟨X,rfl⟩ := u
  choose Y m r using (fun p => f.slice_piece s h a bad p (X p))
  refine ⟨∑ p, Y p,Submodule.sum_mem _ (fun p _ => m p),fun x => ?_⟩
  rw [masked_entry h]
  simp_rw [masked_entry h] at r
  simp only [entries_sum,assemble,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  exact sum_congr rfl fun p _ => r p x

theorem contracted [Nonempty D] (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (H : E ⊗[ℝ] Tail (f.inc i) D)
    (u : H ∈ inserts b (tails (f.inc i) D) J K) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x*f.contract q (entries b (f.inc i) H) x := by
  choose Y m r using (fun a : ↥(qᶜ : Finset D) => f.slice s h a.val (mem_compl.mp a.prop) H u)
  refine ⟨∑ a, Y a,Submodule.sum_mem _ (fun a _ => m a),fun x => ?_⟩
  rw [contract,← sum_attach qᶜ]
  rw [masked_entry h]
  simp_rw [masked_entry h] at r
  simp only [entries_sum,mul_sum,attach_eq_univ]
  exact sum_congr rfl fun p _ => r p x

end DiagonalLift

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The covariance traced against the exceptional projection is the covariance of the restricted tensor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

variable {s : Finset I} {T : (I → D) → ℝ}

omit [Fintype I] [Fintype D] in
theorem gate_move (hi : i ∈ s) (w : Finset D) (T : (I → D) → ℝ)
    (x : ↥(s.erase i) → D) (a : D) (z : Vacant s → D) :
    layout (s.erase i) (slotGate w i T) x ((back D hi).symm (a,z)) =
      gate w a * layout s T ((peel D hi).symm (a,x)) z := by
  rw [move_layout hi,(peel D hi).apply_symm_apply]
  let y := (back D hi).symm (a,z)
  have e := (splitSet (s.erase i) D).apply_symm_apply (x,y)
  have p : (splitSet (s.erase i) D).symm (x,y) i = a :=
    (congrArg (fun v => v.2 ⟨i,notMem_erase _ _⟩) e).trans
      (congrArg Prod.fst ((back D hi).apply_symm_apply (a,z)))
  rw [layout,slotGate]
  rw [show (splitSet (s.erase i) D).symm (x,(back D hi).symm (a,z)) i = a from p]
  rfl

theorem gate_pair (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ)
    (x y : ↥(s.erase i) → D) :
    pair (layout (s.erase i) (slotGate qᶜ i T)) (layout (s.erase i) (slotGate qᶜ i T)) x y =
      ∑ a ∈ qᶜ, pair (layout s T) (layout s T)
        ((peel D hi).symm (a,x)) ((peel D hi).symm (a,y)) := by
  rw [pair,← (back D hi).symm.sum_comp,Fintype.sum_prod_type]
  conv_rhs => rw [show qᶜ = univ.filter (fun a => a ∉ q) from by ext; simp]
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases v : a ∈ q
  · simp [gate_move hi,gate,v]
  simp [gate_move hi,gate,v,pair]

theorem diagonal_reduced (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ) :
    (diagonalRows D hi).contract q (reduced s T) =
      reduced (s.erase i) (slotGate qᶜ i T) := by
  funext x
  exact (gate_pair hi q T (x ∘ Sum.inl) (x ∘ Sum.inr)).symm

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Restricting a tensor to a specified slice does not increase the projected error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

theorem DiagonalLift.slice_point (f : DiagonalLift I W D)
    (h : Aligned b q (forbidden J K Q))
    (T : E ⊗[ℝ] Tail (f.inc i) D) (a : D) (x : I → D) :
    (mask q x * entries b (f.inc i) T (f.fill a x))^2 ≤
      (entries b (f.inc i) (firstOp Qᗮ.starProjection T) (f.fill a x))^2 := by
  by_cases k : x i ∈ q
  · have le : Q ≤ forbidden J K Q := le_trans le_sup_left le_sup_left
    have w : Qᗮ.starProjection (b (x i)) = b (x i) :=
      starProjection_eq_self_iff.mpr (orthogonal_le le (h.left _ k))
    have y (v : E) : ⟪Qᗮ.starProjection v,b (x i)⟫ = ⟪v,Qᗮ.starProjection (b (x i))⟫ :=
      Qᗮ.starProjection_isSymmetric _ _
    rw [entries,entries,first_apply,f.keep,y,w,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (mask_abs _ _))
  rw [mask_first q i,gate,ite_eq_right k,zero_mul,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem DiagonalLift.slice_error (f : DiagonalLift I W D)
    (h : Aligned b q (forbidden J K Q))
    (T : E ⊗[ℝ] Tail (f.inc i) D) (a : D) :
    (∑ x, (mask q x * entries b (f.inc i) T (f.fill a x))^2) ≤
      ‖firstOp Qᗮ.starProjection T‖^2 := by
  rw [← entries_energy b,energy]
  refine (sum_le_sum (fun x _ => f.slice_point h T a x)).trans ?_
  let g y := (entries b (f.inc i) (firstOp Qᗮ.starProjection T) y)^2
  change ∑ x, g (f.fill a x) ≤ ∑ y, g y
  rw [← sum_image (f.injective a).injOn]
  exact sum_le_univ_sum_of_nonneg fun y => sq_nonneg _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
