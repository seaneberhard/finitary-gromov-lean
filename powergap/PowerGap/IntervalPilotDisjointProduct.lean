/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotBalancedPieces
public import PowerGap.IntervalPilotFifthRemainder
public import PowerGap.IntervalPilotIncidentPurity
public import PowerGap.IntervalPilotMeetingPairs
public import PowerGap.IntervalPilotResponse
public import PowerGap.IntervalPilotScaledOverlap
public import PowerGap.IntervalPilotTransposeBlocks
public import PowerGap.PilotPrelude

/-! Use the incident covariance bound for the term with two active slots. -/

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
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

theorem incident_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    {θ₀ : ℝ} (tp : 0 ≤ θ) (raise : θ ≤ θ₀)
    (fit₁ : 100000*(Fintype.card I:ℝ)^5 ≤ (finrank ℝ E:ℝ)^4*θ₀^5)
    {w c : ℝ} (wp : 0 ≤ w) (cp : 0 ≤ c) (f₀ : 2*θ ≤ w^2)
    (fit₀ : (Fintype.card I:ℝ)^5*(2*θ)^4 ≤ c^5)
    (fit₂ : 100000*((Fintype.card I:ℝ)^2)^5 ≤ (finrank ℝ E:ℝ)^4*c^5)
    (fit₃ : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E)
    {q : ℝ} (fit₄ : 100*(Fintype.card I:ℝ)^6 ≤ (finrank ℝ E:ℝ)*q^2)
    (lo : (Fintype.card I:ℝ) ≤ q) (mid : w*(Fintype.card I:ℝ)^2 ≤ q)
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(10^20*(2*θ₀)+100*θ₀) +
      (2 / (Fintype.card M:ℝ))^2*(10^20*(10^20*1+100*c)+100*c) +
      (2 / (Fintype.card M:ℝ))^3*(7*q) +
      (2 / (Fintype.card M:ℝ))^4*(5*(Fintype.card I:ℝ)^3) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^5) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have hi := tp.trans raise
  have s := purity_one_fifth b norm
    (fun i => (cap i).trans (mul_le_mul_of_nonneg_left raise (by norm_num))) (by positivity) hi
    (fifth_room (by positivity) dp (norm_nonneg _) flat fit₁)
  have t := purity_two_incident b norm cap cp fit₀
    (fifth_room (sq_nonneg _) dp (norm_nonneg _) flat fit₂)
  have g := triple_adjusted b norm cap dp flat (by positivity) wp f₀
    (le_trans (by positivity) lo) fit₄ lo mid
  have r := purity_four_estimate b norm dp flat fit₃
  have q := fifth_variance M norm s t g r size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Isolate orders one through five before bounding the geometric tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

def sixTailCost (β : ℝ) (k : ℕ) := if 6 ≤ k then β^k else 0

theorem six_tail_total (n : ℕ) {β : ℝ} (p : 0 ≤ β) (s : (n : ℝ)*β ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • sixTailCost β k ≤ 2*((n:ℝ)*β)^6 := by
  match n with
  | 0 => simp [sixTailCost]
  | 1 => simp [sixTailCost,sum_range_succ]; positivity
  | 2 => simp [sixTailCost,sum_range_succ]; positivity
  | 3 => simp [sixTailCost,sum_range_succ]; positivity
  | 4 => simp [sixTailCost,sum_range_succ]; positivity
  | m+5 =>
    let n := m+5
    have q (k : ℕ) (_ : k ∈ range m) :
        n.choose (k+1+1+1+1+1+1) • sixTailCost β (k+1+1+1+1+1+1) ≤ ((n:ℝ)*β)^6*((n:ℝ)*β)^k := by
      rw [nsmul_eq_mul,sixTailCost,ite_eq_left (by omega),
        ← pow_add,show 6+k = k+1+1+1+1+1+1 by omega,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    have a := sum_le_sum q
    rw [← mul_sum] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound m (by positivity) s) (by positivity))
    rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
    simp only [show sixTailCost β 0 = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1+1+1+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1+1+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1) = 0 by simp [sixTailCost],smul_zero,add_zero]
    exact b.trans_eq (mul_comm _ _)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem six_order_sum (f : Finset I → ℝ) {β : ℝ}
    (p : 0 ≤ β) (fit : (Fintype.card I:ℝ)*β ≤ 1/2)
    (high : ∀ s, 6 ≤ s.card → f s ≤ β^s.card) :
    ∑ s ∈ (univ : Finset I).powerset.erase ∅, f s ≤
      (∑ i : I, f {i}) + (∑ s ∈ (univ : Finset I).powersetCard 2, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 3, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 4, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 5, f s) +
        2*((Fintype.card I:ℝ)*β)^6 := by
  let g := fun s : Finset I => (if s.card = 1 then f s else 0) +
    (if s.card = 2 then f s else 0) + (if s.card = 3 then f s else 0) +
    (if s.card = 4 then f s else 0) + (if s.card = 5 then f s else 0) + sixTailCost β s.card
  have a (s : Finset I) (h : s ∈ univ.powerset.erase ∅) : f s ≤ g s := by
    have k := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
    by_cases t : 6 ≤ s.card
    · simpa [g,sixTailCost,t,show s.card ≠ 1 by omega,show s.card ≠ 2 by omega,show s.card ≠ 3 by omega,
      show s.card ≠ 4 by omega,show s.card ≠ 5 by omega] using high s t
    rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 by omega) with e | e | e | e | e <;> simp [g,sixTailCost,e]
  refine (sum_le_sum a).trans ?_
  rw [sum_erase_eq_sub (by simp),show g ∅ = 0 by simp [g,sixTailCost],sub_zero]
  unfold g
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,order_part,order_part,order_part,order_part,order_part,powersetCard_one,sum_map,
    sum_powerset_apply_card (sixTailCost β),card_univ]
  exact add_le_add le_rfl (six_tail_total _ p fit)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Keep the fifth-order contribution to the variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sixth_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {a b c d e : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (first : ∑ i, purity (splitAt i D) v ≤ a)
    (second : ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤ b)
    (third : ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤ c)
    (four : ∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤ d)
    (five : ∑ s ∈ (univ : Finset I).powersetCard 5, purity (splitSet s D) v ≤ e)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      (2 / Fintype.card M)*a + (2 / (Fintype.card M:ℝ))^2*b + (2 / (Fintype.card M:ℝ))^3*c +
        (2 / (Fintype.card M:ℝ))^4*d + (2 / (Fintype.card M:ℝ))^5*e +
        2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^6 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let β := 2 / (Fintype.card M:ℝ)
  have p : 0 ≤ β := by unfold β; positivity
  refine (six_order_sum _ p fit ?_).trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) le_rfl)
  · intro s _
    refine (second_piece M v s).trans (mul_le_of_le_one_right (pow_nonneg p _) ?_)
    exact (purity_le _ v).trans ((pow_le_pow_left₀
      (sum_nonneg fun _ _ => sq_nonneg _) norm 2).trans_eq (one_pow 2))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left first p)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [piece_one,contract_quad]
    exact (oneK_bound M).control _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left second (sq_nonneg β))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left third (pow_nonneg p 3))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left four (pow_nonneg p 4))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q

  · refine le_trans ?_ (mul_le_mul_of_nonneg_left five (pow_nonneg p 5))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An order k sum has at most k times the number of ordered strings of length k minus one meeting each summand. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

abbrev CutSet (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) := ↥((univ : Finset I).powersetCard (m+1))

def degree_meets (a : CutSet I m) : Finset (CutSet I m) :=
  univ.filter fun b => ¬Disjoint a.val b.val

theorem degree_meets_sym (a b : CutSet I m) : b ∈ degree_meets a ↔ a ∈ degree_meets b := by
  simp only [degree_meets,mem_filter,mem_univ,true_and,disjoint_comm]

theorem degree_far_disjoint {a b : CutSet I m} (h : b ∉ degree_meets a) : Disjoint a.val b.val := by
  simpa [degree_meets] using h

theorem slot_degree_count : Fintype.card (CutSet I m) ≤ Fintype.card I ^ (m+1) := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

theorem degree_meets_count (a : CutSet I m) :
    (degree_meets a).card ≤ (m+1)*Fintype.card I^m := by
  let T := fun i : I => ((univ : Finset I).powersetCard m).image (fun s => insert i s)
  have inc : (degree_meets a).image Subtype.val ⊆ a.val.biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
    have h : (b.val.erase i).card = m := by
      simp only [card_erase_of_mem ib,(mem_powersetCard.mp b.property).2,Nat.add_sub_cancel]
    exact mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨_,mem_powersetCard.mpr
      ⟨subset_univ _,h⟩,insert_erase ib⟩⟩
  have lim (i : I) : (T i).card ≤ Fintype.card I^m := by
    refine card_image_le.trans ?_
    rw [card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun i (_ : i ∈ a.val) => lim i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp a.property).2]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A uniform bound on the sum of the purities at any positive order. -/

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
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

theorem degree_purity (m : ℕ) (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (dp : 0 < (finrank ℝ E:ℝ))
    (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fit : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E) :
    ∑ s ∈ (univ : Finset I).powersetCard (m+1), purity (splitSet s D) v ≤
      ((m:ℝ)+2)*(Fintype.card I:ℝ)^m := by
  let S := (univ : Finset I).powersetCard (m+1)
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (CutSet I m):ℝ) ≤ (Fintype.card I:ℝ)^(m+1) := by
    exact_mod_cast (slot_degree_count (I := I) (m := m))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  have step {j d n : ℝ} (p : 0 < d) (r : 0 ≤ n)
      (u : d*n ≤ 10) (v : 100*j^2 ≤ d) : j^2*(d*n^2) ≤ 1 := by
    apply le_of_mul_le_mul_left _ p
    calc
      d*(j^2*(d*n^2)) = (d*n)^2*j^2 := by ring
      _ ≤ 10^2*j^2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) u 2) (sq_nonneg _)
      _ ≤ _ := by linarith only [v]
  have l : ((Fintype.card I:ℝ)^(m+1))^2*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤
      ((Fintype.card I:ℝ)^m)^2 := by
    rw [pow_succ _ m,mul_pow,mul_assoc]
    exact mul_le_of_le_one_right (sq_nonneg _) (step dp (norm_nonneg _) flat fit)
  have q := overlap_sum_bound (block_family (fun s : CutSet I m => s.val) norm)
    degree_meets degree_meets_count degree_meets_sym (by positivity)
      (show 0 ≤ (Fintype.card I:ℝ)^m by positivity) (h.trans l) (fun _ _ a => pair_cap b v (degree_far_disjoint a))
  push_cast at q
  refine (tested_sum (fun s : CutSet I m => block v s.val) _ (rows_small norm)).trans (q.trans ?_)
  exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Compute the first and second moments of individual color indicators for seven colors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {J : Type} [Fintype J] [DecidableEq J]
  {s t : Finset J} {h : ℕ}

def coloredSeven (s : Finset J) (a : Fin 7) (f : J → Fin 7) : ℝ :=
  if ∀ i ∈ s, f i = a then 1 else 0

def seventhMean (k : ℕ) : ℝ := (1/7:ℝ)^k

theorem seven_union (a : Fin 7) (f : J → Fin 7) :
    coloredSeven s a f * coloredSeven t a f = coloredSeven (s ∪ t) a f := by
  have eq : (∀ i ∈ s ∪ t, f i = a) ↔ (∀ i ∈ s, f i = a) ∧ (∀ i ∈ t, f i = a) := by
    simp only [mem_union]; grind
  simp only [coloredSeven,eq]
  split <;> split <;> simp_all

theorem seven_as_prod (a : Fin 7) (f : J → Fin 7) :
    coloredSeven s a f = ∏ i, if i ∈ s then (if f i = a then (1:ℝ) else 0) else 1 := by
  rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  by_cases z : ∀ i ∈ s, f i = a
  · rw [coloredSeven,ite_eq_left z]
    exact (prod_eq_one (fun i hi => ite_eq_left (z i hi))).symm
  rw [coloredSeven,ite_eq_right z]
  push Not at z
  obtain ⟨i,h,e⟩ := z
  exact (prod_eq_zero h (ite_eq_right e)).symm

theorem seven_mean (s : Finset J) (a : Fin 7) :
    univ.expect (coloredSeven s a) = seventhMean s.card := by
  have eq (i : J) : (univ.expect fun z : Fin 7 =>
      if i ∈ s then (if z = a then (1:ℝ) else 0) else 1) =
      if i ∈ s then (1/7:ℝ) else 1 := by
    by_cases p : i ∈ s
    · simp [p]
    simp [p]
  rw [show coloredSeven s a = fun f => _ from funext (seven_as_prod (s := s) a),
    mean_prod (fun i z => if i ∈ s then (if z = a then (1:ℝ) else 0) else 1)]
  simp_rw [eq]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,seventhMean]

def sevenCov (s t : Finset J) : ℝ :=
  seventhMean (s ∪ t).card-seventhMean s.card*seventhMean t.card

theorem seven_product (s t : Finset J) (a : Fin 7) :
    (univ.expect fun f =>
      (coloredSeven s a f-seventhMean s.card)*(coloredSeven t a f-seventhMean t.card)) = sevenCov s t := by
  simp only [sub_mul,mul_sub,seven_union,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,seven_mean,sevenCov]
  ring

theorem seven_cross (i j : J) (a : Fin 7) :
    (univ.expect fun f : J → Fin 7 =>
      ((if f i = a then (1:ℝ) else 0)-1/7)*((if f j = a then (1:ℝ) else 0)-1/7)) =
        if i = j then 6/49 else 0 := by
  have m := seven_product ({i} : Finset J) {j} a
  have eq (f : J → Fin 7) (i : J) : (∀ j ∈ ({i} : Finset J), f j = a) ↔ f i = a := by simp
  simp only [sevenCov,seventhMean,coloredSeven,eq,card_singleton,pow_one] at m
  rw [m]
  by_cases e : i = j
  · subst j
    norm_num
  rw [card_union_of_disjoint (disjoint_singleton.mpr e),card_singleton,card_singleton,ite_eq_right e]
  norm_num

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Seven random classes have small total variance when the singleton sum is large. -/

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

def sector (f : I → Fin 7) (a : Fin 7) := univ.filter fun i => f i = a

variable [DecidableEq I]
omit [FiniteDimensional ℝ E] in
theorem sector_mean (a : Fin 7) (z : I → E) :
    (univ.expect fun f : I → Fin 7 =>
      ‖(∑ i ∈ sector f a, z i)-(1/7:ℝ) • (∑ i, z i)‖^2) =
      (6/49:ℝ) * ∑ i, ‖z i‖^2 := by
  have eq (f : I → Fin 7) :
      (∑ i ∈ sector f a, z i)-(1/7:ℝ) • (∑ i, z i) =
        ∑ i, ((if f i = a then (1:ℝ) else 0)-1/7) • z i := by
    simp only [sector,sum_filter,sub_smul,sum_sub_distrib,← smul_sum,
      ite_smul,one_smul,zero_smul]
  simp only [eq,← real_inner_self_eq_norm_sq,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,← mul_assoc,expect_sum_comm,← expect_mul,seven_cross,
    ite_mul,zero_mul]
  simp [mul_sum]

omit [FiniteDimensional ℝ E] in
theorem sector_balance (p : PosFamily A θ) (n : ‖x‖ = 1) (cp : 0 ≤ c)
    (e : (∑ i, A i) x = c • x) (large : 10^20*θ ≤ c) :
    ∃ f : I → Fin 7, ∀ a : Fin 7,
      ‖(∑ i ∈ sector f a, A i) x-((1/7:ℝ)*c) • x‖ ≤ c/10^9 := by
  let err (a : Fin 7) (f : I → Fin 7) :=
    ‖(∑ i ∈ sector f a, A i) x-((1/7:ℝ)*c) • x‖^2
  have each (a : Fin 7) : univ.expect (err a) ≤ θ*c := by
    have m := sector_mean a (fun i => A i x)
    simp only [← sum_apply,e,smul_smul] at m
    refine m.le.trans (le_trans ?_ (p.energy n e))
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  obtain ⟨f,a⟩ := mean_witness (fun f => ∑ i, err i f)
  rw [expect_sum_comm] at a
  have z := a.trans (sum_le_sum (s := univ) fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  refine ⟨f,fun i => le_of_sq_le_sq ?_ (by positivity)⟩
  refine (single_le_sum (f := fun b => err b f) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans (z.trans ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right large cp,sq_nonneg c]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Estimate a product of seven operators on a common approximate eigenvector. -/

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem product_close {b : ℝ} (cp : 0 ≤ c) (bp : 0 ≤ b) (bc : b ≤ c)
    (h : ∀ i, ‖A i‖ ≤ c) (one : ∀ i, ‖A i x - b • x‖ ≤ c/10^9)
    (l : List I) :
    ‖(l.map A).prod x - b^l.length • x‖ ≤ l.length * c^l.length / 10^9 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,List.length_cons]
    exact fifth_step cp bp bc (h i) (one i) ih

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem seven_operator (cp : 0 ≤ c) (n : ‖x‖ = 1)
    (h : ∀ i, ‖A i‖ ≤ c) (one : ∀ i, ‖A i x - ((1/7:ℝ)*c) • x‖ ≤ c/10^9)
    (l : List I) (len : l.length = 7) :
    c^7 ≤ 10^8*‖(l.map A).prod‖ := by
  have r := product_close cp (show 0 ≤ (1/7:ℝ)*c by positivity)
    (by linarith only [cp]) h one l
  rw [len] at r
  have v := (norm_le_norm_sub_add (((1/7:ℝ)*c)^7 • x) ((l.map A).prod x)).trans
    (add_le_add (by rw [norm_sub_rev]) ((l.map A).prod.le_opNorm x))
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((1/7:ℝ)*c)^7),n] at v
  norm_num at v r
  linarith only [v,r,pow_nonneg cp 7]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Regroup two independent strings of indices by exchanging the entries in one of two disjoint sets. -/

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
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

omit [Fintype I] [Fintype D] in
theorem exchange_twice (s : Finset I) (x y : I → D) :
    exchange s (exchange s x y) (exchange s y x) = x := by
  funext i
  by_cases h : i ∈ s <;> simp [exchange,h]

def exchangePair (s : Finset I) (D : Type) : (I → D) × (I → D) ≃ (I → D) × (I → D) where
  toFun p := (exchange s p.1 p.2,exchange s p.2 p.1)
  invFun p := (exchange s p.1 p.2,exchange s p.2 p.1)
  left_inv p := by simp only [exchange_twice]
  right_inv p := by simp only [exchange_twice]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem exchange_sum (t : Finset I) (f : (I → D) → (I → D) → E) :
    (∑ z, ∑ w, f z w) =
      ∑ a, ∑ b, f (exchange t a b) (exchange t b a) := by
  have h := (exchangePair t D).sum_comp (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  exact h.symm

omit [Fintype I] [Fintype D] in
theorem exchange_combined (h : Disjoint s t) (x a b : I → D) :
    exchange s (exchange t a b) x = exchange t (exchange (s ∪ t) a x) b ∧
    exchange t (exchange t b a) x = exchange t b (exchange (s ∪ t) a x) ∧
    exchange t (exchange s x (exchange t a b)) (exchange t b a) = exchange (s ∪ t) x a := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> by_cases u : i ∈ t
  all_goals simp [exchange,u]
  exact fun v => False.elim (disjoint_right.mp h u v)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The block kernel of a product on disjoint sets is obtained by multiplying the coefficient matrices and summing redundant indices. -/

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
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

def combineSlots (t : Finset I) (K L : (I → D) → (I → D) → E →L[ℝ] E)
    (x z : I → D) := ∑ b, K (exchange t x b) (exchange t z b) *
      L (exchange t b x) (exchange t b z)

theorem slots_apply (s : Finset I) (K : (I → D) → (I → D) → E →L[ℝ] E)
    (f : Rows (I → D) E) (x : I → D) :
    onSlots s K f x = ∑ z, K (exchange s z x) z (f (exchange s x z)) := rfl

set_option maxHeartbeats 600002 in
theorem slots_mul (h : Disjoint s t) :
    onSlots s K * onSlots t L = onSlots (s ∪ t) (combineSlots t K L) := by
  ext f x
  simp only [mul_apply_eq_comp,slots_apply,map_sum,combineSlots,sum_apply,exchange_outside h.symm]
  rw [exchange_sum t]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  obtain ⟨e,l,m⟩ := exchange_combined h x a b
  rw [e,l,m]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The partial transpose reverses a product whose factors act in disjoint sets of the other positions. -/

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
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

def slotDual (K : (I → D) → (I → D) → E →L[ℝ] E) (x z : I → D) := adjoint (K x z)

theorem dual_slots (s : Finset I) (K : (I → D) → (I → D) → E →L[ℝ] E) :
    Reverses (onSlots s K) (onSlots s (slotDual K)) := by
  intro f g u w
  simp only [PiLp.inner_apply,slots_apply,sum_inner,place_apply,slotDual,map_smul,
    real_inner_smul_left,real_inner_smul_right,adjoint_inner_left]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  rw [real_inner_comm w]

set_option maxHeartbeats 650000 in
theorem dual_mul (h : Disjoint s t) :
    onSlots t (slotDual L) * onSlots s (slotDual K) =
      onSlots (s ∪ t) (slotDual (combineSlots t K L)) := by
  have adj (M N : E →L[ℝ] E) : adjoint (M*N) = adjoint N * adjoint M :=
    adjoint_comp M N
  ext f x
  simp only [mul_apply_eq_comp,slots_apply,map_sum,slotDual,combineSlots,sum_apply,
    exchange_outside h,adj]
  rw [sum_comm,exchange_sum t]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  obtain ⟨e,l,m⟩ := exchange_combined h x a b
  rw [e,l,← exchange_comm h,m]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A bound for the partial transpose is preserved when disjoint marginals are added at the left of a product. -/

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
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

def SuffixBound (s : Finset I) (B : Rows (I → D) E →L[ℝ] Rows (I → D) E) (d : ℝ) :=
  ∀ (r : Finset I) (K : (I → D) → (I → D) → E →L[ℝ] E), Disjoint r s →
    ‖onSlots r K * B‖ ≤ ‖onSlots r (slotDual K)‖*d

theorem SuffixBound.one :
    SuffixBound (∅ : Finset I) (1 : Rows (I → D) E →L[ℝ] Rows (I → D) E) (finrank ℝ E) := by
  intro r K _
  rw [mul_one,mul_comm]
  have h := (dual_slots r K).bound (stdOrthonormalBasis ℝ E)
  simpa using h

theorem dual_marginal (v : (I → D) → E) (t : Finset I) :
    onSlots t (slotDual (fun x z => rankOne ℝ (v x) (v z))) = flippedBlock v t := by
  exact congrArg (onSlots t) (funext fun x => funext fun z => adjoint_rankOne (v x) (v z))

theorem SuffixBound.step (b : SuffixBound s B δ) (dp : 0 ≤ δ) (v : (I → D) → E)
    (a : Disjoint t s) (h : Disjoint r s) (f : Disjoint r t)
    (K : (I → D) → (I → D) → E →L[ℝ] E) :
    ‖onSlots r K * (block v t * B)‖ ≤ ‖onSlots r (slotDual K)‖*(‖mat (raw v)‖*δ) := by
  rw [← mul_assoc,block,slots_mul f]
  refine (b _ _ (disjoint_union_left.mpr ⟨h,a⟩)).trans ?_
  rw [← dual_mul f,dual_marginal,← mul_assoc,mul_comm ‖onSlots r (slotDual K)‖]
  exact mul_le_mul_of_nonneg_right ((norm_mul_le (flippedBlock v t) (onSlots r (slotDual K))).trans
    (mul_le_mul_of_nonneg_right (flipped_cap v t) (norm_nonneg (onSlots r (slotDual K))))) dp

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Add a sum of singleton blocks whose positions avoid those already used in the product. -/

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
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

def singlePart (v : (I → D) → E) (t : Finset I) := ∑ i ∈ t, block v {i}

def stepSize (v : (I → D) → E) := (Fintype.card I:ℝ)*‖mat (raw v)‖

theorem SuffixBound.add (b : SuffixBound s B δ) (dp : 0 ≤ δ) (v : (I → D) → E)
    (a : Disjoint t s) :
    SuffixBound (t ∪ s) (singlePart v t * B) (stepSize v*δ) := by
  intro r K h
  obtain ⟨u,w⟩ := disjoint_union_right.mp h
  rw [singlePart,sum_mul,mul_sum]
  refine (norm_sum_le t (fun i => onSlots r K * (block v {i} * B))).trans ?_
  refine ((sum_le_sum (fun i hi =>
    b.step dp v (disjoint_singleton_left.mpr (disjoint_left.mp a hi)) w
      (disjoint_singleton_right.mpr (disjoint_right.mp u hi)) K)).trans ?_)
  rw [sum_const,nsmul_eq_mul,stepSize]
  have c : (t.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ t
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq (by ring)

theorem SuffixBound.last (b : SuffixBound s B δ) (dp : 0 ≤ δ) (v : (I → D) → E)
    (a : Disjoint t s) :
    ‖singlePart v t * B‖ ≤ stepSize v*δ := by
  rw [singlePart,sum_mul]
  refine (norm_sum_le t (fun i => block v {i} * B)).trans ?_
  refine ((sum_le_sum (fun i hi =>
    b {i} (fun x z => rankOne ℝ (v x) (v z))
      (disjoint_singleton_left.mpr (disjoint_left.mp a hi)))).trans ?_)
  simp only [dual_marginal]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (flipped_cap v {i}) dp)).trans ?_
  rw [sum_const,nsmul_eq_mul,stepSize,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_univ t) (norm_nonneg (mat (raw v)))) dp

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! For any number of disjoint classes the cost of transposition is paid only once. -/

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
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

variable [DecidableEq X] {G : X → Finset I}

omit [Fintype X] [Fintype I] in
theorem class_away (dis : ∀ a b, a ≠ b → Disjoint (G a) (G b)) (a : X) (l : List X)
    (fresh : a ∉ l) : Disjoint (G a) (l.toFinset.biUnion G) := by
  apply disjoint_left.mpr
  intro i p q
  obtain ⟨b,h,r⟩ := mem_biUnion.mp q
  exact disjoint_left.mp (dis a b (fun e => fresh (e.symm ▸ (List.mem_toFinset.mp h)))) p r

omit [Fintype X] in
theorem suffix_disjoint (v : (I → D) → E)
    (dis : ∀ a b, a ≠ b → Disjoint (G a) (G b)) (l : List X) (nd : l.Nodup) :
    SuffixBound (l.toFinset.biUnion G) ((l.map (fun i => singlePart v (G i))).prod)
      (stepSize v ^ l.length * (finrank ℝ E:ℝ)) := by
  induction l with
  | nil => simpa using (SuffixBound.one (I := I) (D := D) (E := E))
  | cons a l ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    have eu : (a::l).toFinset.biUnion G = G a ∪ l.toFinset.biUnion G := by
      ext i
      simp
    rw [eu,List.map_cons,List.prod_cons,List.length_cons,
      pow_succ',mul_assoc]
    exact (ih n).add (by unfold stepSize; positivity) v (class_away dis a l h)

omit [Fintype X] in
theorem disjoint_product (v : (I → D) → E)
    (dis : ∀ a b, a ≠ b → Disjoint (G a) (G b)) (a : X) (l : List X) (nd : (a::l).Nodup) :
    ‖singlePart v (G a) * ((l.map (fun i => singlePart v (G i))).prod)‖ ≤
      stepSize v ^ (l.length + 1)*(finrank ℝ E:ℝ) := by
  obtain ⟨h,n⟩ := List.nodup_cons.mp nd
  rw [pow_succ',mul_assoc]
  exact (suffix_disjoint v dis l n).last (by unfold stepSize; positivity) v
    (class_away dis a l h)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
