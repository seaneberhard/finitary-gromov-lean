/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotBalancedPieces
public import PowerGap.IntervalPilotFifthRemainder
public import PowerGap.IntervalPilotMeetingPairs
public import PowerGap.PilotPrelude

/-! Three separate low-order estimates followed by the geometric tail. -/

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

theorem quartic_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {a b c : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (first : ∑ i, purity (splitAt i D) v ≤ a)
    (second : ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤ b)
    (third : ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤ c)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      (2 / Fintype.card M)*a + (2 / (Fintype.card M:ℝ))^2*b + (2 / (Fintype.card M:ℝ))^3*c +
        2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^4 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let β := 2 / (Fintype.card M:ℝ)
  have p : 0 ≤ β := by unfold β; positivity
  refine (four_order_sum _ p fit ?_).trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl)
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

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Variance after independent signed samples using the first four sums of purities. -/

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

theorem fifth_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {a b c d : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (first : ∑ i, purity (splitAt i D) v ≤ a)
    (second : ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤ b)
    (third : ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤ c)
    (four : ∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤ d)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      (2 / Fintype.card M)*a + (2 / (Fintype.card M:ℝ))^2*b + (2 / (Fintype.card M:ℝ))^3*c +
        (2 / (Fintype.card M:ℝ))^4*d + 2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^5 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let β := 2 / (Fintype.card M:ℝ)
  have p : 0 ≤ β := by unfold β; positivity
  refine (five_order_sum _ p fit ?_).trans (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) le_rfl)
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

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! At most three times the square of the order triples meet a fixed triple. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev SlotTriple (I : Type) [Fintype I] [DecidableEq I] := ↥((univ : Finset I).powersetCard 3)

def triple_meets (a : SlotTriple I) : Finset (SlotTriple I) :=
  univ.filter fun b => ¬Disjoint a.val b.val

theorem triple_meets_sym (a b : SlotTriple I) : b ∈ triple_meets a ↔ a ∈ triple_meets b := by
  simp only [triple_meets,mem_filter,mem_univ,true_and,disjoint_comm]

theorem triple_far_disjoint {a b : SlotTriple I} (h : b ∉ triple_meets a) : Disjoint a.val b.val := by
  simpa [triple_meets] using h

theorem slot_triple_count : Fintype.card (SlotTriple I) ≤ Fintype.card I ^ 3 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

theorem triple_meets_count (a : SlotTriple I) :
    (triple_meets a).card ≤ 3*Fintype.card I^2 := by
  let T := fun i : I => ((univ : Finset I).powersetCard 2).image (fun s => insert i s)
  have inc : (triple_meets a).image Subtype.val ⊆ a.val.biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
    have h : (b.val.erase i).card = 2 := by
      rw [card_erase_of_mem ib,(mem_powersetCard.mp b.property).2]
    exact mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨_,mem_powersetCard.mpr
      ⟨subset_univ _,h⟩,insert_erase ib⟩⟩
  have lim (i : I) : (T i).card ≤ Fintype.card I^2 := by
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

/-! A four-element set meets at most four times the cube of the number of available slots other four-element sets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev SlotQuadruple (I : Type) [Fintype I] [DecidableEq I] := ↥((univ : Finset I).powersetCard 4)

def quadruple_meets (a : SlotQuadruple I) : Finset (SlotQuadruple I) :=
  univ.filter fun b => ¬Disjoint a.val b.val

theorem quadruple_meets_sym (a b : SlotQuadruple I) : b ∈ quadruple_meets a ↔ a ∈ quadruple_meets b := by
  simp only [quadruple_meets,mem_filter,mem_univ,true_and,disjoint_comm]

theorem quadruple_far_disjoint {a b : SlotQuadruple I} (h : b ∉ quadruple_meets a) : Disjoint a.val b.val := by
  simpa [quadruple_meets] using h

theorem slot_quadruple_count : Fintype.card (SlotQuadruple I) ≤ Fintype.card I ^ 4 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

theorem quadruple_meets_count (a : SlotQuadruple I) :
    (quadruple_meets a).card ≤ 4*Fintype.card I^3 := by
  let T := fun i : I => ((univ : Finset I).powersetCard 3).image (fun s => insert i s)
  have inc : (quadruple_meets a).image Subtype.val ⊆ a.val.biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
    have h : (b.val.erase i).card = 3 := by
      rw [card_erase_of_mem ib,(mem_powersetCard.mp b.property).2]
    exact mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨_,mem_powersetCard.mpr
      ⟨subset_univ _,h⟩,insert_erase ib⟩⟩
  have lim (i : I) : (T i).card ≤ Fintype.card I^3 := by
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

/-! All triples together contribute at most four times the square of the order. -/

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

theorem purity_three_total (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^6*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤ δ^2) :
    ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤
      3*(Fintype.card I:ℝ)^2+δ := by
  let S := (univ : Finset I).powersetCard 3
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotTriple I):ℝ) ≤ (Fintype.card I:ℝ)^3 := by
    exact_mod_cast (slot_triple_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  rw [← pow_mul] at h
  have q := overlap_sum_bound (block_family (fun s : SlotTriple I => s.val) norm)
    triple_meets triple_meets_count triple_meets_sym (by positivity) extra (h.trans fit)
    (fun _ _ a => pair_cap b v (triple_far_disjoint a))
  push_cast at q
  exact (tested_sum (fun s : SlotTriple I => block v s.val) _ (rows_small norm)).trans q

theorem purity_three_estimate (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (dp : 0 < (finrank ℝ E:ℝ))
    (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fit : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E) :
    ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤
      4*(Fintype.card I:ℝ)^2 := by
  have h := mul_le_mul_of_nonneg_left
    (square_room dp (norm_nonneg _) flat fit) (sq_nonneg (Fintype.card I:ℝ))
  rw [← mul_assoc,← pow_add,← sq] at h
  refine (purity_three_total b norm (sq_nonneg _) h).trans ?_
  linarith

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bound the fourth order contribution to the variance before using the geometric remainder. -/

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

theorem purity_four_total (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^8*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤ δ^2) :
    ∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤
      4*(Fintype.card I:ℝ)^3+δ := by
  let S := (univ : Finset I).powersetCard 4
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotQuadruple I):ℝ) ≤ (Fintype.card I:ℝ)^4 := by
    exact_mod_cast (slot_quadruple_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  rw [← pow_mul] at h
  have q := overlap_sum_bound (block_family (fun s : SlotQuadruple I => s.val) norm)
    quadruple_meets quadruple_meets_count quadruple_meets_sym (by positivity) extra (h.trans fit)
    (fun _ _ a => pair_cap b v (quadruple_far_disjoint a))
  push_cast at q
  exact (tested_sum (fun s : SlotQuadruple I => block v s.val) _ (rows_small norm)).trans q

theorem purity_four_estimate (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (dp : 0 < (finrank ℝ E:ℝ))
    (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fit : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E) :
    ∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤
      5*(Fintype.card I:ℝ)^3 := by
  have h := mul_le_mul_of_nonneg_left
    (square_room dp (norm_nonneg _) flat fit) (show 0 ≤ (Fintype.card I:ℝ)^4 by positivity)
  rw [← mul_assoc,← pow_add,show (Fintype.card I:ℝ)^4*(Fintype.card I:ℝ)^2 = ((Fintype.card I:ℝ)^3)^2 by ring] at h
  refine (purity_four_total b norm (by positivity) h).trans ?_
  linarith

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use separate estimates for the first two orders before paying for the tail of the sampling variance. -/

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

theorem sharp_square {j d n c : ℝ} (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 100*j^4 ≤ d*c^2) :
    j^4*(d*n^2) ≤ c^2 := by
  apply le_of_mul_le_mul_left _ q
  calc
    d*(j^4*(d*n^2)) = (d*n)^2*j^4 := by ring
    _ ≤ 10^2*j^4 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 2) (by positivity)
    _ ≤ _ := by norm_num; exact fit

theorem sharp_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (tp : 0 ≤ θ)
    (fit₁ : 1000*(Fintype.card I:ℝ)^3 ≤ (finrank ℝ E:ℝ)^2*θ^3)
    {w c : ℝ} (wp : 0 ≤ w) (cp : 0 ≤ c) (f₀ : 2*θ ≤ w^2)
    (fit₂ : 100*(Fintype.card I:ℝ)^4 ≤ (finrank ℝ E:ℝ)*c^2)
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(7*θ) +
      (2 / (Fintype.card M:ℝ))^2*(1+w*(2*(Fintype.card I:ℝ))+c) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^3) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have s := purity_one_total b norm cap (by positivity) tp
    (cubic_room (by positivity) dp (norm_nonneg _) flat fit₁)
  have t := purity_two_sharp b norm cap (by positivity) wp f₀ cp
    (sharp_square dp (norm_nonneg _) flat fit₂)
  have q := ordered_variance M norm (s.trans_eq (by ring : 3*(2*θ)+θ = 7*θ)) t size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Estimate the signed sampling error through order three and the fourth-order tail. -/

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

theorem quartic_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (tp : 0 ≤ θ)
    (fit₁ : 10000*(Fintype.card I:ℝ)^4 ≤ (finrank ℝ E:ℝ)^3*θ^4)
    {w c : ℝ} (wp : 0 ≤ w) (cp : 0 ≤ c) (f₀ : 2*θ ≤ w^2)
    (fit₂ : 100*(Fintype.card I:ℝ)^4 ≤ (finrank ℝ E:ℝ)*c^2)
    (fit₃ : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E)
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(200000010*θ) +
      (2 / (Fintype.card M:ℝ))^2*(1+w*(2*(Fintype.card I:ℝ))+c) +
      (2 / (Fintype.card M:ℝ))^3*(4*(Fintype.card I:ℝ)^2) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^4) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have s := purity_one_quartic b norm cap (by positivity) tp
    (quartic_room dp (norm_nonneg _) flat fit₁)
  have t := purity_two_sharp b norm cap (by positivity) wp f₀ cp
    (sharp_square dp (norm_nonneg _) flat fit₂)
  have g := purity_three_estimate b norm dp flat fit₃
  have q := quartic_variance M norm (s.trans_eq (by ring : 10^8*(2*θ)+10*θ = 200000010*θ)) t g size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Split intersecting pairs into two symmetric classes with different bounds. -/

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

variable [DecidableEq I]

theorem overlap_classes (N M : I → Finset I) {r u : ℕ}
    (card : ∀ i, (N i).card ≤ r) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (small : ∀ i, (M i).card ≤ u) (rev : ∀ i j, j ∈ M i ↔ i ∈ M j)
    (g : I → ℝ) (gp : ∀ i, 0 ≤ g i) (f : I → I → ℝ) (pd : 0 ≤ δ)
    (tp : 0 ≤ θ)
    (near : ∀ i j, 2*f i j ≤ g i+g j)
    (mid : ∀ i j, j ∈ N i → j ∉ M i → 2*f i j ≤ θ*(g i+g j))
    (far : ∀ i j, j ∉ N i → f i j ≤ δ) :
    ∑ i, ∑ j, f i j ≤ (↑u+θ*r)*(∑ i, g i)+(Fintype.card I:ℝ)^2*δ := by
  have a (i j : I) : 2*f i j ≤
      ((if j ∈ M i then g i else 0)+(if i ∈ M j then g j else 0))+
        θ*((if j ∈ N i then g i else 0)+(if i ∈ N j then g j else 0))+2*δ := by
    by_cases e : j ∈ M i
    · simp only [ite_eq_left e,ite_eq_left ((rev i j).mp e)]
      have v : 0 ≤ (if j ∈ N i then g i else 0) := by split <;> simp [gp]
      have w : 0 ≤ (if i ∈ N j then g j else 0) := by split <;> simp [gp]
      linarith only [near i j,pd,mul_nonneg tp (add_nonneg v w)]
    simp only [ite_eq_right e,ite_eq_right (mt (rev i j).mpr e)]
    by_cases h : j ∈ N i
    · simp only [ite_eq_left h,ite_eq_left ((sym i j).mp h)]
      linarith only [mid i j h e,pd]
    simp only [ite_eq_right h,ite_eq_right (mt (sym i j).mpr h)]
    linarith only [far i j h]
  have z := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => a i j
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at z
  have b := nearby_total N card g gp
  have b' := nearby_total M small g gp
  have d : ∑ i, ∑ j, (if i ∈ N j then g j else 0) ≤ (r:ℝ)*∑ j, g j := by
    rw [sum_comm]; exact b
  have d' : ∑ i, ∑ j, (if i ∈ M j then g j else 0) ≤ (u:ℝ)*∑ j, g j := by
    rw [sum_comm]; exact b'
  linarith only [z,b',d',mul_le_mul_of_nonneg_left b tp,mul_le_mul_of_nonneg_left d tp]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Estimate the sum of operators by treating the strong and weak overlaps separately. -/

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

variable [DecidableEq I]

theorem class_bound (p : PosFamily A 1) (N M : I → Finset I) {r u : ℕ}
    (card : ∀ i, (N i).card ≤ r) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (small : ∀ i, (M i).card ≤ u) (rev : ∀ i j, j ∈ M i ↔ i ∈ M j)
    (pd : 0 ≤ δ) (extra : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^2*δ ≤ c^2) (tp : 0 ≤ θ)
    (near : ∀ i j, j ∈ N i → j ∉ M i → ∀ x,
      2*⟪A i x,A j x⟫ ≤ θ*(⟪A i x,x⟫+⟪A j x,x⟫))
    (far : ∀ i j, j ∉ N i → ∀ x, ‖x‖ = 1 → ⟪A i x,A j x⟫ ≤ δ) :
    ‖∑ i, A i‖ ≤ ↑u+θ*r+c := by
  by_contra! h
  obtain ⟨x,one,e⟩ := p.attain h (by positivity)
  have z := overlap_classes N M card sym small rev (fun i => ⟪A i x,x⟫) (fun i => (p i).2.1 x)
    (fun i j => ⟪A i x,A j x⟫) pd tp
    (fun i j => by
      have a := norm_sub_sq_real (A i x) (A j x)
      have b := (p i).2.2 x
      have d := (p j).2.2 x
      linarith only [a,b,d,sq_nonneg ‖A i x-A j x‖])
    (fun i j y n => near i j y n x) (fun i j y => far i j y x one)
  have eq : ∑ i, ∑ j, ⟪A i x,A j x⟫ = ‖∑ i, A i‖^2 := by
    simp only [← inner_sum,← sum_inner,← sum_apply]
    rw [e,real_inner_self_eq_norm_sq,norm_smul,one,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  rw [eq,← sum_inner,← sum_apply,e,real_inner_smul_left,real_inner_self_eq_norm_sq,one,
    one_pow,mul_one] at z
  have qc := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) h
  have f := mul_lt_mul_of_pos_right h (extra.trans_lt qc)
  have g := mul_le_mul_of_nonneg_left qc.le extra
  linarith only [z,fit,f,g]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Only linearly many triples share two or more entries with a fixed triple. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I]

def double_meets (a : SlotTriple I) : Finset (SlotTriple I) :=
  univ.filter fun b => 2 ≤ (a.val ∩ b.val).card

theorem double_meets_sym (a b : SlotTriple I) : b ∈ double_meets a ↔ a ∈ double_meets b := by
  simp only [double_meets,mem_filter,mem_univ,true_and,inter_comm]

theorem simple_meeting {a b : SlotTriple I} (h : b ∈ triple_meets a) (p : b ∉ double_meets a) :
    ∃ i, a.val ∩ b.val = {i} := by
  obtain ⟨i,v,w⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
  have r := card_pos.mpr (show (a.val ∩ b.val).Nonempty from ⟨i,mem_inter.mpr ⟨v,w⟩⟩)
  simp only [double_meets,mem_filter,mem_univ,true_and] at p
  exact card_eq_one.mp (by omega)

theorem double_meets_count (a : SlotTriple I) :
    (double_meets a).card ≤ 3*Fintype.card I := by
  let T := fun s : Finset I => (univ : Finset I).image (fun i => insert i s)
  have inc : (double_meets a).image Subtype.val ⊆ (a.val.powersetCard 2).biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨s,h,e⟩ := exists_subset_card_eq (mem_filter.mp hb).2
    have lef : s ⊆ a.val := h.trans inter_subset_left
    have rig : s ⊆ b.val := h.trans inter_subset_right
    obtain ⟨i,f⟩ := card_eq_one.mp (show (b.val \ s).card = 1 by
      rw [card_sdiff_of_subset rig,(mem_powersetCard.mp b.property).2,e])
    refine mem_biUnion.mpr ⟨_,mem_powersetCard.mpr ⟨lef,e⟩,mem_image.mpr ⟨i,mem_univ _,?_⟩⟩
    rw [← singleton_union,← f,sdiff_union_of_subset rig]
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun i (_ : i ∈ a.val.powersetCard 2) =>
    show (T i).card ≤ Fintype.card I from card_image_le.trans (card_univ.le))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,(mem_powersetCard.mp a.property).2]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Triples meeting in a single slot pay the one-slot estimate. Only linearly many neighbors share a second slot. -/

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

set_option maxHeartbeats 800000 in
theorem purity_three_sharp (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    {w : ℝ} (tp : 0 ≤ θ) (p : 0 ≤ w) (u : θ ≤ w^2) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^6*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤ δ^2) :
    ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤
      3*(Fintype.card I:ℝ)+w*(3*(Fintype.card I:ℝ)^2)+δ := by
  let S := (univ : Finset I).powersetCard 3
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotTriple I):ℝ) ≤ (Fintype.card I:ℝ)^3 := by
    exact_mod_cast (slot_triple_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  rw [← pow_mul] at h
  have q := class_bound (block_family (fun s : SlotTriple I => s.val) norm)
    triple_meets double_meets triple_meets_count triple_meets_sym
    double_meets_count double_meets_sym (by positivity) extra (h.trans fit) p
    (fun i k h n f => by
      obtain ⟨e,r⟩ := simple_meeting h n
      refine crossed_blocks p ?_ f
      rw [r]
      exact (family_test (one_family b cap) e _ (rows_small norm) tp).trans u)
    (fun _ _ a => pair_cap b v (triple_far_disjoint a))
  push_cast at q
  exact (tested_sum (fun s : SlotTriple I => block v s.val) _ (rows_small norm)).trans q

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Uniform fourth-power bound after allowing the ratio of the dimension cap to the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {n d θ : ℝ}

theorem quartic_scale (p : 0 < d) (dim : d ≤ n) :
    n^3*θ^4 ≤ d^3*(θ*samplingScale n d)^4 := by
  have a := samplingScale_one p dim
  have b := pow_le_pow_right₀ a (by decide : 3 ≤ 4)
  have e : d^3*(samplingScale n d)^3 = n^3 := by
    rw [samplingScale,← mul_pow,mul_div_cancel₀ _ p.ne']
  rw [← e,mul_pow θ,mul_right_comm (d^3),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

theorem quartic_inflate {c a b y z w : ℝ} (scale : 1 ≤ c) (bp : 0 ≤ b)
    (yp : 0 ≤ y) (zp : 0 ≤ z) (price : 2*(a*(200000010*θ)+b+y+z) ≤ w) :
    2*(a*(200000010*(θ*c))+b+y+z) ≤ w*c := by
  have g := mul_le_mul_of_nonneg_right price (zero_le_one.trans scale)
  linarith only [g,le_mul_of_one_le_right bp scale,le_mul_of_one_le_right yp scale,
    le_mul_of_one_le_right zp scale]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Pay the ratio of nominal to actual dimension once in each term of the sample variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d n θ a b u v w y z : ℝ}

theorem overlap_scale (p : 0 < d) (dim : d ≤ n) :
    n * v^2 ≤ d * (v * samplingScale n d)^2 := by
  have s := samplingScale_one p dim
  have a : d * samplingScale n d = n := by rw [samplingScale,mul_div_cancel₀ _ p.ne']
  have t : n ≤ d * samplingScale n d ^ 2 :=
    a.ge.trans (mul_le_mul_of_nonneg_left (by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans s) s) p.le)
  rw [mul_pow,mul_left_comm d,mul_comm n]
  exact mul_le_mul_of_nonneg_left t (sq_nonneg _)

theorem overlap_scale_small (p : 1 ≤ c) (h : 2*θ ≤ w^2) :
    2*(θ*c) ≤ (w*c)^2 := by
  rw [← mul_assoc,mul_pow]
  exact mul_le_mul h (by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans p) p)
    (zero_le_one.trans p) (sq_nonneg _)

theorem scale_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (y₀ : 0 ≤ y) (z₀ : 0 ≤ z)
    (h : 2*(a*(200000010*θ)+u*(1+w*b+v)+y+z) ≤ d) :
    2*(a*(200000010*(θ*c))+u*(1+(w*c)*b+v*c)+y+z) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right y₀ p,le_mul_of_one_le_right z₀ p]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
