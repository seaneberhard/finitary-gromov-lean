/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotGramWeight
public import PowerGap.PilotPrelude

/-! One geometric majorant for the accumulated fit error and the entire untested tail. -/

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

def dust (H : ℕ) (S : Finset I) := (2:ℝ)^S.card*(2^H)⁻¹

omit [Fintype I] [DecidableEq I] in
theorem dust_pos (H : ℕ) (S : Finset I) : 0 ≤ dust H S := by
  unfold dust
  positivity

omit [Fintype I] [DecidableEq I] in
theorem dust_low (S : Finset I) (h : u ≤ ((2:ℝ)^H)⁻¹) : u ≤ dust H S :=
  h.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

omit [Fintype I] [DecidableEq I] in
theorem dust_high (h : H ≤ S.card) : 1 ≤ dust H S := by
  rw [dust,← div_eq_mul_inv,one_le_div (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) h

omit [DecidableEq I] in
theorem weight_dust (β : ℝ) (H : ℕ) :
    weight β (dust (I := I) H) = (2*β+1)^(Fintype.card I)*((2:ℝ)^H)⁻¹ := by
  classical
  have w := prod_add (fun _ => 2*β) (fun _ => (1:ℝ)) (univ : Finset I)
  have e : (univ : Finset I).powerset = univ := by ext; simp
  simp only [prod_const,card_univ,one_pow,mul_one,e] at w
  simp only [weight,dust,w,sum_mul,← mul_assoc,← mul_pow,mul_comm β 2]

omit [DecidableEq I] in
theorem weight_card (p : 0 ≤ β) (h : ∀ S, 0 ≤ f S) :
    weight β (fun S => ((S.card:ℝ)+1)*f S) ≤ weight (2*β) f := by
  refine sum_le_sum fun S _ => ?_
  have y : (S.card:ℝ)+1 ≤ 2^S.card := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := S.card)))
  rw [mul_pow,mul_left_comm (β^_),mul_assoc]
  exact mul_le_mul_of_nonneg_right y (mul_nonneg (pow_nonneg p _) (h _))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Weighted deletion of one index and the corresponding sum over vacant indices. -/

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

def down (u : I → Finset I → ℝ) (S : Finset I) := ∑ i ∈ S, u i (S.erase i)

def up (u : I → Finset I → ℝ) (B : Finset I) := ∑ i ∈ Bᶜ, u i B

theorem delete_weight (β : ℝ) (i : I) (f : Finset I → ℝ) :
    weight β (fun S => if i ∈ S then f (S.erase i) else 0) = β*weight β (omitOne i f) := by
  have h (s : Finset I) : omitOne i f s = if i ∉ s then f s else 0 := by
    simp only [omitOne,ite_not]
  simp only [weight,h,mul_ite,mul_zero,mul_sum,← sum_filter]
  refine sum_bij (fun S _ => S.erase i) (fun S _ => mem_filter.mpr
    ⟨mem_univ _,notMem_erase _ _⟩) ?_ ?_ ?_
  · intro S hS B hB e
    rw [← insert_erase (mem_filter.mp hS).2,e,insert_erase (mem_filter.mp hB).2]
  · intro B hB
    exact ⟨insert i B,mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩,
      erase_insert (mem_filter.mp hB).2⟩
  intro S hS
  have x := congrArg Finset.card (insert_erase (mem_filter.mp hS).2)
  rw [card_insert_of_notMem (notMem_erase _ _)] at x
  rw [← x,pow_succ']
  ring

theorem down_weight (β : ℝ) (u : I → Finset I → ℝ) :
    weight β (down u) = β*weight β (up u) := by
  have a : down u = fun S => ∑ i, if i ∈ S then u i (S.erase i) else 0 := by
    funext S
    simp [down]
  have b : up u = fun B => ∑ i, omitOne i (u i) B := by
    funext B
    have h (i) : omitOne i (u i) B = if i ∈ Bᶜ then u i B else 0 := by
      simp only [omitOne,mem_compl,ite_not]
    simp only [up,h,← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [a,b,weight_sum β (fun i S => if i ∈ S then u i (S.erase i) else 0),
    weight_sum β (fun i => omitOne i (u i)),mul_sum]
  exact sum_congr rfl fun i _ => delete_weight β i (u i)

theorem down_const (p : 0 ≤ β) (h : ∀ S, 0 ≤ f S) :
    weight β (down (fun _ => f)) ≤ β*((Fintype.card I:ℝ)*weight β f) := by
  rw [down_weight,← weight_mul β (Fintype.card I) f]
  apply mul_le_mul_of_nonneg_left _ p
  apply weight_le p
  intro S
  simp only [up,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (h _)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Disallow a repeated partner and exclude positions already kept after a double deletion. -/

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

def owed (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i j : I) (B : Finset I) :=
  if i ∈ insert j B then 0 else charge b J K q T B i j

theorem owed_pos (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i j : I) (B : Finset I) : 0 ≤ owed b J K q T i j B := by
  unfold owed
  split
  · exact le_rfl
  exact charge_nonneg _ _ _ _ _ _ _ _

theorem down_owed (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : I) :
    down (owed b J K q T i) = omitOne i (incident b J K q T i) := by
  funext B
  by_cases k : i ∈ B
  · rw [omitOne,ite_eq_left k,down]
    exact sum_eq_zero fun j hj => by rw [owed,insert_erase hj,ite_eq_left k]
  rw [omitOne,ite_eq_right k,down,incident]
  exact sum_congr rfl fun j hj => by rw [owed,insert_erase hj,ite_eq_right k]

theorem outside_erase (i : Vacant B) (f : I → ℝ) :
    ∑ j ∈ Bᶜ.erase i.val, f j = ∑ j ∈ univ.erase i, f j.val := by
  rw [sum_erase_eq_sub (mem_compl.mpr i.prop),sum_erase_eq_sub (mem_univ _)]
  rw [sum_subtype Bᶜ (p := fun j => j ∉ B) (by simp) f]

theorem up_owed (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : Vacant B) :
    up (owed b J K q T i.val) B = ∑ j ∈ univ.erase i, charge b J K q T B i.val j.val := by
  rw [up,← outside_erase i (charge b J K q T B i.val),
    ← sum_erase_add _ _ (mem_compl.mpr i.prop)]
  simp only [owed,mem_insert,i.prop,or_false,ite_true,add_zero]
  exact sum_congr rfl fun j h => by rw [ite_eq_right (Ne.symm (mem_erase.mp h).1)]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A simultaneous bound for the charges at one index, with a saving at a harmonic index. -/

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

def Fee (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : I) (r : ℝ) :=
  ∀ B, up (owed b J K q T i) B ≤ r*pureCut q B T

def HarmAt (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E)
    (T : (I → D) → ℝ) (i : I) :=
  ∀ (j : I), j ≠ i → ∀ v x, traceAt (colours b J K v) i j T x = 0

theorem cut_neg (q : Finset D) (S : Finset I) (T : (I → D) → ℝ) :
    pureCut q S (-T) = pureCut q S T := by
  simp only [pureCut,mass,area,energy,pair,table,layout,Pi.neg_apply,mul_neg,neg_mul,neg_neg]

theorem clip_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    {u : ℝ} (w : Finset D) (price : ∀ v, area (clipped w (colours b J K v)) ≤ u)
    (eq : ∀ j, j ≠ i → ∀ B v,
      pureCut q B (compress (clipped q (colours b J K v)) i j T) =
      pureCut q B (compress (clipped w (colours b J K v)) i j T)) :
    Fee b J K q T i (4*(u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2) := by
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
          (u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B T := by
    apply le_trans _ (vacant_frame q B T a _ (by positivity) (price k) (clip_cost b s pos k w))
    exact (sum_congr rfl fun j hj => eq j.val (fun e => (mem_erase.mp hj).1 (Subtype.ext e)) B k).le
  have r := sum_le_sum (s := univ) (fun k _ => v k)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at r
  rw [up_owed b J K q T a,mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_right (small_colours J K)
    (mul_nonneg (sq_nonneg _) (cut_nonneg _ _ _)))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Frame constants for any distinguished index and for an index satisfying harmonicity. -/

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

theorem basic_fee [Nonempty D] (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (q : Finset D) (T : (I → D) → ℝ)
    (ord : Fintype.card I ≤ finrank ℝ E) (i : I) :
    Fee b J K q T i 16 := by
  have x := clip_fee (b := b) (q := q) (i := i) (T := T) s pos q
    (fun v => clip_one b s pos v q) (fun _ _ _ _ => rfl)
  have k : (Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (Nat.cast_pos.mpr pos)]
    exact_mod_cast ord
  intro B
  apply (x B).trans
  apply mul_le_mul_of_nonneg_right _ (cut_nonneg _ _ _)
  have m := pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) k) 2
  linarith only [m]

theorem harmonic_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (g : HarmAt b J K T i) :
    Fee b J K q T i (4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2) := by
  rw [add_mul]
  refine clip_fee s pos qᶜ (fun v => clip_area b s pos v qᶜ) ?_
  intro j hj B v
  rw [cancel_blocks s h v i j T (g j hj v),cut_neg]

theorem rule_sharp [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (m : S.card ≤ H) (hi : i ∈ S) :
    pureCut q S T ≤ 256*S.card*incident b J K q T i (S.erase i) +
      32*((finrank ℝ E:ℝ)⁻¹*(faces q T S + S.card*pureCut q (S.erase i) T)) + 2*ε := by
  apply absorb_row (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))
    (tested_at g m hi) (total_within b J K q T ⟨i,hi⟩ le_rfl _)
  rw [← mul_assoc]
  exact total_across b s pos q T ⟨i,hi⟩



end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The generating function charges both deletions while paying for only one free position. -/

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

def values (q : Finset D) (T : (I → D) → ℝ) (S : Finset I) := pureCut q S T

theorem values_pos (q : Finset D) (T : (I → D) → ℝ) (S : Finset I) :
    0 ≤ values q T S := cut_nonneg _ _ _

theorem weight_incident {r : ℝ} (p : 0 ≤ β) (h : Fee b J K q T i r) :
    weight β (omitOne i (incident b J K q T i)) ≤ β*(r*weight β (values q T)) := by
  rw [← down_owed,down_weight,← weight_mul β r]
  exact mul_le_mul_of_nonneg_left (weight_le p h) p

theorem weight_double {r : ℝ} (p : 0 ≤ β) (h : ∀ i, Fee b J K q T i r) :
    weight β (down (incident b J K q T)) ≤
      β*((Fintype.card I:ℝ)*(β*(r*weight β (values q T)))) := by
  rw [down_weight]
  apply mul_le_mul_of_nonneg_left _ p
  have w : up (incident b J K q T) = fun S => ∑ i, omitOne i (incident b J K q T i) S := by
    funext S
    have f (i) : omitOne i (incident b J K q T i) S =
        if i ∈ Sᶜ then incident b J K q T i S else 0 := by
      simp only [omitOne,mem_compl,ite_not]
    simp only [up,f,← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [w,weight_sum β (fun i => omitOne i (incident b J K q T i))]
  exact (sum_le_sum fun i _ => weight_incident p (h i)).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul])

theorem weight_faces (p : 0 ≤ β) (q : Finset D) (T : (I → D) → ℝ) :
    weight β (faces q T) ≤ β*((Fintype.card I:ℝ)*weight β (values q T)) :=
  by
    change weight β (down (fun _ => values q T)) ≤ _
    exact down_const (f := values q T) p (values_pos q T)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Average the local contraction estimate over its anchor. The factor counting possible partners then cancels exactly. -/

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

theorem sharp_rule [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (m : S.card ≤ H) (hi : i ∈ S) :
    pureCut q S T ≤ 256*S.card*incident b J K q T i (S.erase i) +
      32*((finrank ℝ E:ℝ)⁻¹*(faces q T S + S.card*pureCut q (S.erase i) T)) + 2*ε := by
  apply absorb_row (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))
    (tested_at g m hi) (total_within b J K q T ⟨i,hi⟩ le_rfl _)
  rw [← mul_assoc]
  exact total_across b s pos q T ⟨i,hi⟩

theorem average_bulk [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (S : Finset I) :
    surplus (values q T) S ≤ 256*down (incident b J K q T) S +
      64*(finrank ℝ E:ℝ)⁻¹*faces q T S + dust H S := by
  have nn : 0 ≤ 256*down (incident b J K q T) S +
      64*(finrank ℝ E:ℝ)⁻¹*faces q T S := add_nonneg
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => incident_pos _ _ _ _ _ _ _))
        (mul_nonneg (by positivity) (faces_pos _ _ _))
  by_cases k : S = ∅
  · rw [surplus,ite_eq_left k]
    exact add_nonneg nn (dust_pos _ _)
  rw [surplus,ite_eq_right k,values]
  by_cases m : S.card ≤ H
  · have h := sum_le_sum (s := S) fun i hi => sharp_rule s pos g m hi
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
    have z : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr k))
    refine le_trans ?_ (add_le_add le_rfl (dust_low S err))
    apply le_of_mul_le_mul_left _ z
    unfold down
    unfold faces at *
    linarith only [h]
  exact (cut_small q S norm).trans ((dust_high (le_of_not_ge m)).trans (le_add_of_nonneg_left nn))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Deletion identities for subsets carrying one distinguished position. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! At a distinguished slot keep the actual subset size in the deletion cost. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The generating function for arbitrary subsets is close to its constant term. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Summing the marked recursion. A change of weight pays the factor for the number of partners. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Elementary bounds for closing the two generating-function inequalities. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Absorb a numerical coefficient in one power of the scale. -/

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

theorem coeff (big : 6000001 ≤ t) {c : ℝ} (h : c ≤ 6000001)
    (w : l < m) : c*power t l ≤ power t m := by
  refine (mul_le_mul_of_nonneg_right (h.trans (power_big big 1 le_rfl)) (power_pos big _).le).trans ?_
  rw [power_mul]
  exact power_mono big (by omega)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The cost of testing up to a variable order. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end
