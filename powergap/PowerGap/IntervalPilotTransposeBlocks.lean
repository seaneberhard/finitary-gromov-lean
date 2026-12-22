/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotResponse
public import PowerGap.Median
public import PowerGap.PilotPrelude

/-! Group the sampled matrix by its second index. Fixing each short list of probes nearly fixes every grouped column. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct

variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

def TracksTest (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (V : Rot E) (ε : ℝ) :=
  ∀ z : I → E, (∀ i, ‖z i‖ ≤ Fintype.card D) →
    ‖V (test b v z)-test b v (fun i => V (z i))‖ ≤ ε*(Fintype.card D : ℝ)^Fintype.card I

theorem grouped (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (u : I → Table M D) :
    sampled u v = ∑ y, test b v (fun i => column b (u i) (y i)) ⊗ₜ[ℝ] v y := by
  simp only [sampled,mix,Fintype.sum_prod_type,pairs,weight,test,column_inner,
    TensorProduct.sum_tmul,smul_tmul']
  rw [sum_comm]

variable [Nonempty M] [Nonempty D] {b : OrthonormalBasis D ℝ E}
  {v : (I → D) → E} {u : I → Table M D}

theorem test_column (norm : ∑ x, ‖v x‖^2 ≤ 1) (dp : 0 ≤ δ)
    (a : TracksTest b v V ε)
    (fix : ∀ i j, ‖V (probe b (u i) j)-probe b (u i) j‖ ≤ δ) (y : I → D) :
    let w := test b v (fun i => column b (u i) (y i))
    ‖V w-w‖ ≤ ε*(Fintype.card D:ℝ)^Fintype.card I +
      Fintype.card (I → D)*(Fintype.card I*δ*(Fintype.card D:ℝ)^Fintype.card I) := by
  let z := fun i => column b (u i) (y i)
  have h (i) : ‖z i‖ ≤ Fintype.card D := column_norm _ _ _
  have k (i) : ‖V (z i)‖ ≤ Fintype.card D := (V.norm_map _).le.trans (h i)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (test b v (fun i => V (z i))) _).trans
    (add_le_add (a z h) (test_change b v norm dp (by positivity) k h
      (fun i => column_change _ _ _ (fix i))))

variable [FiniteDimensional ℝ E]

theorem group_move {X : Type} [Fintype X] {w f : X → E} {r : ℝ}
    (norm : ∑ x, ‖f x‖^2 ≤ 1) (fix : ∀ y, ‖V (w y)-w y‖ ≤ r) :
    let Y := mat (∑ y, w y ⊗ₜ[ℝ] f y)
    ‖op V * Y - Y‖ ≤ Fintype.card X * r := by
  let L : E ⊗[ℝ] E := ∑ y, (V (w y)-w y) ⊗ₜ[ℝ] f y
  have e : op V * mat (∑ y, w y ⊗ₜ[ℝ] f y) - mat (∑ y, w y ⊗ₜ[ℝ] f y) = mat L := by
    simp only [L,map_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    ext z
    change V (mat (w x ⊗ₜ[ℝ] f x) z) - mat (w x ⊗ₜ[ℝ] f x) z =
      mat ((V (w x)-w x) ⊗ₜ[ℝ] f x) z
    simp only [mat_pure,InnerProductSpace.rankOne_apply,map_smul,smul_sub]
  dsimp only
  rw [e]
  refine (mat_op _).trans ((norm_sum_le _ _).trans ?_)
  rw [← card_univ (α := X),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => ?_
  have h : ‖f y‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (single_le_sum (f := fun j => ‖f j‖^2) (fun _ _ => sq_nonneg _) (mem_univ y)).trans norm
  rw [norm_tmul]
  exact (mul_le_of_le_one_right (norm_nonneg _) h).trans (fix y)

theorem sample_move (norm : ∑ x, ‖v x‖^2 ≤ 1) (dp : 0 ≤ δ)
    (a : TracksTest b v V ε)
    (fix : ∀ i j, ‖V (probe b (u i) j)-probe b (u i) j‖ ≤ δ) :
    ‖op V * mat (sampled u v) - mat (sampled u v)‖ ≤
      ((Fintype.card D:ℝ)^Fintype.card I)^2 *
        (ε + (Fintype.card D:ℝ)^Fintype.card I*Fintype.card I*δ) := by
  rw [grouped b]
  refine (group_move norm (test_column norm dp a fix)).trans_eq ?_
  rw [Fintype.card_fun,Nat.cast_pow]
  ring

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Contract the tensor against a product of row lists. Its total squared norm and output covariance are both computed from the row Gram matrices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

def rowEval (v : (I → D) → E) (w : I → M → D → ℝ) (z : I → M) : E :=
  mix (fun x => ∏ i, w i (z i) (x i)) v

def rowGram (w : I → M → D → ℝ) (x y : I → D) :=
  ∏ i, ∑ m, w i m (x i) * w i m (y i)

omit [Fintype D] in
theorem rowGram_sum (w : I → M → D → ℝ) (x y : I → D) :
    ∑ z : I → M, (∏ i, w i (z i) (x i)) * (∏ i, w i (z i) (y i)) = rowGram w x y := by
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i m => w i m (x i) * w i m (y i))).symm

theorem row_energy (v : (I → D) → E) (w : I → M → D → ℝ) :
    ∑ z, ‖rowEval v w z‖^2 = quad (rowGram w) v := by
  simp only [rowEval,mix_sq,quad]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_mul,rowGram_sum]

theorem row_covariance (v : (I → D) → E) (w : I → M → D → ℝ) :
    raw (rowEval v w) = mix (fun p => rowGram w p.1 p.2) (pairs v) := by
  simp only [raw,rowEval,mix,pairs,Fintype.sum_prod_type,sum_tmul]
  simp only [tmul_sum,smul_tmul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← Finset.sum_smul,rowGram_sum]

def basicRow (u : I → Table M D) (i : I) (m : M) (x : D) := signAt (u i) (m,x)

omit [Fintype M] in
theorem basicRow_test (v : (I → D) → E) (b : OrthonormalBasis D ℝ E)
    (u : I → Table M D) (z : I → M) :
    rowEval v (basicRow u) z = test b v (fun i => signedRow b (u i) (z i)) := by
  simp only [rowEval,basicRow,mix,test,row_inner]

theorem basic_covariance [Nonempty M] (v : (I → D) → E) (u : I → Table M D) :
    raw (rowEval v (basicRow u)) = (Fintype.card (I → M):ℝ) • sampled u v := by
  rw [row_covariance]
  simp only [sampled,mix,smul_sum,smul_smul,Fintype.card_fun,Nat.cast_pow]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  simp only [rowGram,basicRow,weight,gram,prod_div_distrib,prod_const,card_univ]
  rw [mul_div_cancel₀ _ (by positivity)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Add all the coordinate vectors to each independent list. Averaging their joint energy costs only (1 + 1/m) per slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

variable [DecidableEq D]

def paddedRow (u : I → Table M D) (i : I) : M ⊕ D → D → ℝ :=
  Sum.elim (basicRow u i) (fun d x => diag d x)

def padEnergy (u : I → Table M D) (v : (I → D) → E) : ℝ :=
  ∑ z, ‖rowEval v (paddedRow u) z‖^2

theorem padEnergy_nonneg (u : I → Table M D) (v : (I → D) → E) :
    0 ≤ padEnergy u v := sum_nonneg fun _ _ => sq_nonneg _

variable [Nonempty M] [DecidableEq M]

omit [DecidableEq M] [Fintype I] [DecidableEq I] in
theorem padded_inner (u : I → Table M D) (i : I) (x y : D) :
    ∑ z, paddedRow u i z x*paddedRow u i z y =
      Fintype.card M * gram (u i) x y + diag x y := by
  rw [Fintype.sum_sum_type,gram,mul_div_cancel₀ _ (by positivity)]
  simp [paddedRow,basicRow,diag,eq_comm]

theorem padded_mean (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (x y : I → D) :
    (univ.expect fun u : I → Table M D => rowGram (paddedRow u) x y) =
      (Fintype.card M+1:ℝ) ^ Fintype.card I * diag x y := by
  simp only [rowGram,padded_inner]
  rw [mean_prod (fun i (w : Table M D) =>
    Fintype.card M * gram w (x i) (y i) + diag (x i) (y i))]
  simp only [expect_add_distrib,← mul_expect,mean_gram,Fintype.expect_const,
    ← add_one_mul,prod_mul_distrib,diag_prod,prod_const,card_univ]

theorem padded_total (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (v : (I → D) → E) :
    (univ.expect fun u : I → Table M D => padEnergy u v) =
      (Fintype.card M+1:ℝ) ^ Fintype.card I * ∑ x, ‖v x‖^2 := by
  simp only [padEnergy,row_energy,quad,expect_sum_comm,← expect_mul,padded_mean, mul_assoc]
  simp [diag,ite_mul,mul_sum]

theorem short_power (n : ℕ) {x : ℝ} (p : 0 ≤ x) (s : (n:ℝ)*x ≤ 1/2) :
    (1+x)^n ≤ 1+2*n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at s ⊢
    have r : (n:ℝ)*x ≤ 1/2 := by linarith
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih r) (by positivity : 0 ≤ 1+x)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right r p]

theorem pad_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} (n : ∑ x, ‖v x‖^2 ≤ 1)
    (fit : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => padEnergy u v) ≤
      2*Fintype.card (I → M) := by
  have a : (Fintype.card I:ℝ)*(1 / Fintype.card M) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans fit
  rw [padded_total,Fintype.card_fun,Nat.cast_pow]
  refine (mul_le_of_le_one_right (by positivity) n).trans ?_
  rw [show (Fintype.card M+1:ℝ) = (1+1/Fintype.card M) * Fintype.card M by
    rw [add_mul,one_mul,one_div,inv_mul_cancel₀ (by positivity)],mul_pow]
  exact mul_le_mul_of_nonneg_right ((short_power _ (by positivity) a).trans
    (by linarith only [a])) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Select the same independent sign lists for the covariance approximation and the padded energy bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

variable [DecidableEq D] {θ : ℝ}

theorem sample_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (small : ∀ i : I, purity (splitAt i D) v ≤ θ)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      ↑(Fintype.card I)*(2 / Fintype.card M)*θ + 2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^2 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let f := due (2 / Fintype.card M : ℝ) θ
  have b (s : Finset I) (h : s ∈ univ.powerset.erase ∅) :
      quad (piece M s) (pairs v) ≤ f s.card :=
    piece_bound _ norm small s (mem_erase.mp h).1
  refine (sum_le_sum b).trans ?_
  rw [sum_erase_eq_sub (by simp),card_empty,show f 0 = 0 by simp [f,due],sub_zero,
    sum_powerset_apply_card f,card_univ]
  exact due_total _ (by positivity) fit θ

theorem joint_budget {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f g : Ω → ℝ) {a b : ℝ} (ap : 0 < a) (bp : 0 < b)
    (fp : ∀ x, 0 ≤ f x) (gp : ∀ x, 0 ≤ g x)
    (s : univ.expect f ≤ a) (t : univ.expect g ≤ b) :
    ∃ x, f x ≤ 2*a ∧ g x ≤ 2*b := by
  obtain ⟨x,h⟩ := mean_witness fun x => b*f x + a*g x
  rw [expect_add_distrib,← mul_expect,← mul_expect] at h
  have u := h.trans (add_le_add (mul_le_mul_of_nonneg_left s bp.le) (mul_le_mul_of_nonneg_left t ap.le))
  exact ⟨x,le_of_mul_le_mul_left (by linarith only [u,mul_nonneg ap.le (gp x)]) bp,
    le_of_mul_le_mul_left (by linarith only [u,mul_nonneg bp.le (fp x)]) ap⟩

theorem joint_lists (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} (n : ∑ x, ‖v x‖^2 ≤ 1)
    (small : ∀ i : I, purity (splitAt i D) v ≤ θ)
    (fit : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a) (c : 2*((Fintype.card I:ℝ)*(2 / Fintype.card M)*θ +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^2) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    ((sample_variance M n small fit).trans (by linarith only [c])) (pad_bound M n fit)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Separate the first two orders in the sampling variance and bound the remaining geometric tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

def orderTailCost (β : ℝ) (k : ℕ) := if 3 ≤ k then β^k else 0

theorem tail_total (n : ℕ) {β : ℝ} (p : 0 ≤ β) (s : (n : ℝ)*β ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • orderTailCost β k ≤ 2*((n:ℝ)*β)^3 := by
  match n with
  | 0 => simp [orderTailCost]
  | 1 => simp [orderTailCost,sum_range_succ]; positivity
  | m+2 =>
    let n := m+2
    have q (k : ℕ) (_ : k ∈ range m) :
        n.choose (k+1+1+1) • orderTailCost β (k+1+1+1) ≤ ((n:ℝ)*β)^3*((n:ℝ)*β)^k := by
      rw [nsmul_eq_mul,orderTailCost,ite_eq_left (by omega),
        ← pow_add,show 3+k = k+1+1+1 by omega,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    have a := sum_le_sum q
    rw [← mul_sum] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound m (by positivity) s) (by positivity))
    rw [sum_range_succ',sum_range_succ',sum_range_succ']
    simp only [show orderTailCost β 0 = 0 by simp [orderTailCost],
      show orderTailCost β (0+1) = 0 by simp [orderTailCost],
      show orderTailCost β (0+1+1) = 0 by simp [orderTailCost],smul_zero,add_zero]
    exact b.trans_eq (mul_comm _ _)

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem order_part (f : Finset I → ℝ) (k : ℕ) :
    ∑ s ∈ (univ : Finset I).powerset, (if s.card = k then f s else 0) =
      ∑ s ∈ (univ : Finset I).powersetCard k, f s := by
  rw [← sum_filter]
  congr 1
  ext
  simp

theorem order_sum (f : Finset I → ℝ) {β : ℝ}
    (p : 0 ≤ β) (fit : (Fintype.card I:ℝ)*β ≤ 1/2)
    (high : ∀ s, 3 ≤ s.card → f s ≤ β^s.card) :
    ∑ s ∈ (univ : Finset I).powerset.erase ∅, f s ≤
      (∑ i : I, f {i}) + (∑ s ∈ (univ : Finset I).powersetCard 2, f s) +
        2*((Fintype.card I:ℝ)*β)^3 := by
  let g := fun s : Finset I => (if s.card = 1 then f s else 0) +
    (if s.card = 2 then f s else 0) + orderTailCost β s.card
  have a (s : Finset I) (h : s ∈ univ.powerset.erase ∅) : f s ≤ g s := by
    have k := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
    by_cases t : 3 ≤ s.card
    · simpa [g,orderTailCost,t,show s.card ≠ 1 by omega,show s.card ≠ 2 by omega] using high s t
    rcases (show s.card = 1 ∨ s.card = 2 by omega) with e | e <;> simp [g,orderTailCost,e]
  refine (sum_le_sum a).trans ?_
  rw [sum_erase_eq_sub (by simp),show g ∅ = 0 by simp [g,orderTailCost],sub_zero]
  unfold g
  rw [sum_add_distrib,sum_add_distrib,order_part,order_part,powersetCard_one,sum_map,
    sum_powerset_apply_card (orderTailCost β),card_univ]
  exact add_le_add le_rfl (tail_total _ p fit)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Exchange the coordinates of two tensor indices. Changes on disjoint sets of slots commute. -/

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

abbrev Rows (X E : Type) [NormedAddCommGroup E] := PiLp 2 (fun _ : X => E)

def exchange (s : Finset I) (x y : I → D) (i : I) : D :=
  if i ∈ s then y i else x i

omit [Fintype D] [Fintype I] in
theorem exchange_same (s : Finset I) (x : I → D) : exchange s x x = x := by
  funext i; simp [exchange]

omit [Fintype D] [Fintype I] in
theorem exchange_outside {s t : Finset I} (h : Disjoint s t) (x y z : I → D) :
    exchange s x (exchange t y z) = exchange s x y := by
  funext i
  by_cases g : i ∈ s
  · simp [exchange,g,disjoint_left.mp h g]
  simp [exchange,g]

omit [Fintype D] [Fintype I] in
theorem exchange_comm {s t : Finset I} (h : Disjoint s t) (x y z : I → D) :
    exchange t (exchange s x y) z = exchange s (exchange t x z) y := by
  funext i
  by_cases g : i ∈ s
  · simp [exchange,g,disjoint_left.mp h g]
  simp [exchange,g]

def Cooperates (s : Finset I) (e : (I → D) ≃ U × V) : Prop :=
  ∀ x y, exchange s x y = e.symm ((e y).1,(e x).2)

omit [Fintype I] [Fintype D] in
theorem split_cooperates (s : Finset I) : Cooperates s (splitSet s D) := by
  intro x y
  apply (splitSet s D).injective
  rw [Equiv.apply_symm_apply]
  ext i
  · change exchange s x y i = y i
    exact ite_eq_left i.property
  · change exchange s x y i = x i
    exact ite_eq_right i.property

omit [Fintype I] [Fintype D] in
theorem single_cooperates (i : I) : Cooperates {i} (splitAt i D) := by
  intro x y
  apply (splitAt i D).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · change exchange {i} x y i = y i
    exact ite_eq_left (mem_singleton_self _)
  · funext j
    change exchange {i} x y j = x j
    exact ite_eq_right (fun h => j.property (mem_singleton.mp h))

omit [Fintype I] [Fintype D] [Fintype U] [Fintype V] in
theorem Cooperates.apply {s : Finset I} {e : (I → D) ≃ U × V} (h : Cooperates s e)
    (a b : U) (c d : V) : exchange s (e.symm (a,c)) (e.symm (b,d)) = e.symm (b,c) := by
  rw [h _ _,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Apply a marginal, or its partial transpose in the first factor, leaving all the other coordinates unchanged. -/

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

def onSlots (s : Finset I) (K : (I → D) → (I → D) → E →L[ℝ] E) :
    Rows (I → D) E →L[ℝ] Rows (I → D) E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => WithLp.toLp 2 fun x => ∑ z, K (exchange s z x) z (f (exchange s x z))
    map_add' := by
      intro f g
      ext x
      change ∑ z, K (exchange s z x) z (f (exchange s x z) + g (exchange s x z)) = _
      simp only [map_add,sum_add_distrib]
      rfl
    map_smul' := by
      intro a f
      ext x
      change ∑ z, K (exchange s z x) z (a • f (exchange s x z)) = _
      simp only [map_smul,← Finset.smul_sum]
      rfl
  }

def block (v : (I → D) → E) (s : Finset I) :=
  onSlots s (fun x z => rankOne ℝ (v x) (v z))

def flippedBlock (v : (I → D) → E) (s : Finset I) :=
  onSlots s (fun x z => rankOne ℝ (v z) (v x))

theorem block_apply (v : (I → D) → E) (s : Finset I) (f : Rows (I → D) E) (x : I → D) :
    block v s f x = ∑ z, ⟪v z,f (exchange s x z)⟫ • v (exchange s z x) := rfl

theorem flippedBlock_apply (v : (I → D) → E) (s : Finset I) (f : Rows (I → D) E) (x : I → D) :
    flippedBlock v s f x = ∑ z, ⟪v (exchange s z x),f (exchange s x z)⟫ • v z := rfl

theorem block_row (h : Cooperates s e) (v : (I → D) → E) (f : Rows (I → D) E) (a : U) (y : V) :
    block v s f (e.symm (a,y)) =
      ∑ b, ∑ z, ⟪v (e.symm (b,z)),f (e.symm (b,y))⟫ • v (e.symm (a,z)) := by
  rw [block_apply,← e.symm.sum_comp,Fintype.sum_prod_type]
  simp only [h.apply]

theorem flipped_row (h : Cooperates s e) (v : (I → D) → E) (f : Rows (I → D) E) (a : U) (y : V) :
    flippedBlock v s f (e.symm (a,y)) =
      ∑ b, ∑ z, ⟪v (e.symm (a,z)),f (e.symm (b,y))⟫ • v (e.symm (b,z)) := by
  rw [flippedBlock_apply,← e.symm.sum_comp,Fintype.sum_prod_type]
  simp only [h.apply]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Choose a unit eigenvector of the sum of positive operators. All estimates below are finite dimensional. -/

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

def PosFamily (A : I → E →L[ℝ] E) (θ : ℝ) : Prop :=
  ∀ i, (A i).toLinearMap.IsSymmetric ∧ (∀ x, 0 ≤ ⟪A i x,x⟫) ∧
    ∀ x, ‖A i x‖^2 ≤ θ*⟪A i x,x⟫

omit [FiniteDimensional ℝ E] in
theorem PosFamily.symm (p : PosFamily A θ) : (∑ i, A i).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪(∑ i, A i) x,y⟫ = ⟪x,(∑ i, A i) y⟫
  simp only [sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun i _ => (p i).1 x y

omit [FiniteDimensional ℝ E] in
theorem PosFamily.energy (p : PosFamily A θ) (h : ‖x‖ = 1)
    (e : (∑ i, A i) x = c • x) : ∑ i, ‖A i x‖^2 ≤ θ*c := by
  have a := sum_le_sum (s := univ) (fun i _ => (p i).2.2 x)
  rwa [← mul_sum,← sum_inner,← sum_apply,e,real_inner_smul_left,
    real_inner_self_eq_norm_sq,h,one_pow,mul_one] at a

theorem PosFamily.attain (p : PosFamily A θ) (high : c < ‖∑ i, A i‖) (cp : 0 ≤ c) :
    ∃ x, ‖x‖ = 1 ∧ (∑ i, A i) x = ‖∑ i, A i‖ • x := by
  let T := ∑ i, A i
  obtain ⟨b,a,z⟩ := exists_diagonal p.symm
  have pos (i) : 0 ≤ a i := by
    have g := sum_nonneg (s := univ) fun j _ => (p j).2.1 (b i)
    rwa [← sum_inner,← sum_apply,z.eval,real_inner_smul_left,
      real_inner_self_eq_norm_sq,b.orthonormal.1,one_pow,mul_one] at g
  have nonempty : (univ : Finset (Fin (finrank ℝ E))).Nonempty := by
    by_contra empty
    exact high.not_ge (signed_diagonal_bound b b _ a z.eval cp fun i =>
      False.elim (empty ⟨i,mem_univ i⟩))
  obtain ⟨i,_,mx⟩ := exists_max_image univ a nonempty
  have ub : ‖T‖ ≤ a i := signed_diagonal_bound b b T a z.eval (pos i) fun j =>
    (abs_of_nonneg (pos j)).le.trans (mx j (mem_univ _))
  have lo := T.le_opNorm (b i)
  change ‖(∑ i, A i) (b i)‖ ≤ ‖T‖ * ‖b i‖ at lo
  rw [z.eval,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos i),b.orthonormal.1,
    mul_one,mul_one] at lo
  exact ⟨b i,b.orthonormal.1 i,by rw [z.eval,show a i = ‖∑ i, A i‖ from le_antisymm lo ub]⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Quadratic forms of covariance operators on column vectors and a test of the operator norm by real bilinear forms. -/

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

theorem raw_at (v : X → E) (x : E) :
    mat (raw v) x = ∑ y, ⟪v y,x⟫ • v y := by
  simp only [raw,map_sum,_root_.sum_apply,mat_pure,rankOne_apply]

theorem raw_energy (v : X → E) (x : E) :
    ⟪mat (raw v) x,x⟫ = ∑ y, ⟪v y,x⟫^2 := by
  rw [raw_at]
  simp only [sum_inner,real_inner_smul_left,sq]

theorem raw_bound (v : X → E) (x : E) (ub : ‖mat (raw v)‖ ≤ δ) :
    ∑ y, ⟪v y,x⟫^2 ≤ δ*‖x‖^2 := by
  rw [← raw_energy]
  refine (real_inner_le_norm _ _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (((mat (raw v)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ub (norm_nonneg _))) (norm_nonneg _)

theorem raw_small (v : X → E) (norm : ∑ x, ‖v x‖^2 ≤ 1) : ‖mat (raw v)‖ ≤ 1 := by
  have t : ‖mat (raw v)‖^2 ≤ ‖mat (raw v)‖ :=
    (pow_le_pow_left₀ (norm_nonneg _) (mat_op _) 2).trans
      ((raw_sq v).trans (mul_le_of_le_one_right (norm_nonneg _) norm))
  nlinarith only [t]

theorem raw_square (v : X → E) (x : E) (ub : ‖mat (raw v)‖ ≤ θ) :
    ‖mat (raw v) x‖^2 ≤ θ*⟪mat (raw v) x,x⟫ := by
  let A := mat (raw v)
  have a : ‖A x‖^2 = ∑ y, ⟪v y,x⟫ * ⟪v y,A x⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold A; rw [raw_at]
    simp only [sum_inner,real_inner_smul_left]
  have c := Finset.sum_mul_sq_le_sq_mul_sq univ (fun y => ⟪v y,x⟫) (fun y => ⟪v y,A x⟫)
  rw [← a] at c
  have b := c.trans (mul_le_mul_of_nonneg_left (raw_bound v (A x) ub)
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← raw_energy] at b
  by_cases z : ‖A x‖^2 = 0
  · change ‖A x‖^2 ≤ _
    rw [z,raw_energy]
    exact mul_nonneg ((norm_nonneg _).trans ub) (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (sq_nonneg ‖A x‖) (Ne.symm z))
  rw [sq (‖A x‖^2),← mul_assoc,mul_comm _ θ] at b
  exact b

omit [FiniteDimensional ℝ E] in
theorem bilinear_cap (A : E →L[ℝ] E) (dp : 0 ≤ δ)
    (b : ∀ f g, 2*⟪A f,g⟫ ≤ δ*(‖f‖^2+‖g‖^2)) : ‖A‖ ≤ δ := by
  refine opNorm_le_of_unit_norm dp fun x one => ?_
  have h := b (‖A x‖ • x) (A x)
  rw [map_smul,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,one,mul_one,
    Real.norm_of_nonneg (norm_nonneg _)] at h
  by_cases z : ‖A x‖ = 0
  · exact z.le.trans dp
  apply le_of_mul_le_mul_right _ (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)) 2)
  linarith only [h]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Write the lifted covariance as a direct sum of copies of the covariance of a flattening. -/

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

def tile (e : X ≃ U × V) (b : OrthonormalBasis U ℝ F) (v : X → E) (y : V) :=
  pack b (fun a => v (e.symm (a,y)))

theorem reframe_pair (e : X ≃ U × V) (b : OrthonormalBasis U ℝ F) (f g : Rows X E) :
    ⟪f,g⟫ = ∑ y, ⟪tile e b f.ofLp y,tile e b g.ofLp y⟫ := by
  simp only [PiLp.inner_apply,tile,pack_inner]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]

theorem reframe_action (h : Cooperates s e) (b : OrthonormalBasis U ℝ F)
    (v : (I → D) → E) (f : Rows (I → D) E) (y : V) :
    tile e b (block v s f).ofLp y =
      mat (raw (tile e b v)) (tile e b f.ofLp y) := by
  rw [raw_at]
  simp only [tile,pack_inner]
  unfold pack
  simp only [block_row h,sum_tmul,smul_tmul',smul_sum,Finset.sum_smul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem block_form (h : Cooperates s e) (b : OrthonormalBasis U ℝ F)
    (v : (I → D) → E) (f g : Rows (I → D) E) :
    ⟪block v s f,g⟫ = ∑ y,
      ⟪mat (raw (tile e b v)) (tile e b f.ofLp y),tile e b g.ofLp y⟫ := by
  rw [reframe_pair e b]
  simp only [reframe_action h b]

theorem block_symm (h : Cooperates s e) (b : OrthonormalBasis U ℝ F)
    (v : (I → D) → E) : (block v s).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪block v s f,g⟫ = ⟪f,block v s g⟫
  rw [block_form h b v f g,reframe_pair e b f (block v s g)]
  simp only [reframe_action h b]
  exact sum_congr rfl fun _ _ => raw_symm _ _ _

theorem block_positive (h : Cooperates s e) (b : OrthonormalBasis U ℝ F)
    (v : (I → D) → E) (f : Rows (I → D) E) : 0 ≤ ⟪block v s f,f⟫ := by
  rw [block_form h b]
  simp only [raw_energy]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem block_square (h : Cooperates s e) (b : OrthonormalBasis U ℝ F)
    (bound : ‖mat (raw (tile e b v))‖ ≤ θ) (f : Rows (I → D) E) :
    ‖block v s f‖^2 ≤ θ*⟪block v s f,f⟫ := by
  rw [← real_inner_self_eq_norm_sq,reframe_pair e b,block_form h b,mul_sum]
  simp only [reframe_action h b]
  refine sum_le_sum fun y _ => ?_
  exact (real_inner_self_eq_norm_sq _).le.trans (raw_square _ (tile e b f.ofLp y) bound)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Identify the purity of a cut with the quadratic form of the lifted covariance. -/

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

theorem tile_total (e : X ≃ U × V) (b : OrthonormalBasis U ℝ F)
    (v : X → E) : ∑ y, ‖tile e b v y‖^2 = ∑ x, ‖v x‖^2 := by
  simp only [tile,pack_norm]
  rw [← e.symm.sum_comp (fun x => ‖v x‖^2),Fintype.sum_prod_type,sum_comm]

omit [Fintype X] in
theorem tile_purity (e : X ≃ U × V) (b : OrthonormalBasis U ℝ F)
    (v : X → E) : purity e v = ‖raw (tile e b v)‖^2 := by
  rw [purity,Fintype.sum_prod_type]
  simp only [← real_inner_self_eq_norm_sq,part,raw,sum_inner,inner_sum,pairs,join,
    inner_tmul,tile,pack_inner,sum_mul_sum]
  exact swap_sums (fun a c z y =>
    ⟪v (e.symm (a,y)),v (e.symm (a,z))⟫ * ⟪v (e.symm (c,y)),v (e.symm (c,z))⟫)

theorem block_purity (h : Cooperates s e) (v : (I → D) → E) :
    purity e v = ⟪block v s (WithLp.toLp 2 v),WithLp.toLp 2 v⟫ := by
  let b := EuclideanSpace.basisFun U ℝ
  rw [block_form h b,tile_purity e b,← real_inner_self_eq_norm_sq,raw_inner]

omit [Fintype X] in
theorem block_family (S : X → Finset I) (norm : ∑ x, ‖v x‖^2 ≤ 1) :
    PosFamily (fun i => block v (S i)) 1 := by
  intro i
  let b := EuclideanSpace.basisFun (↥(S i) → D) ℝ
  have h := split_cooperates (D := D) (S i)
  exact ⟨block_symm h b v,block_positive h b v,
    block_square h b (raw_small _ ((tile_total _ _ _).le.trans norm))⟩

theorem one_family (b : OrthonormalBasis D ℝ E)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ) :
    PosFamily (fun i => block v {i}) θ := by
  intro i
  have h := single_cooperates (D := D) i
  exact ⟨block_symm h b v,block_positive h b v,block_square h b (cap i)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! After partial transposition each marginal has operator norm at most the norm of the first covariance. The estimate is independent of the other slots. -/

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

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem rows_energy (e : X ≃ U × V) (f : Rows X E) :
    ‖f‖^2 = ∑ y, ∑ a, ‖f (e.symm (a,y))‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]

theorem sum_first (e : X ≃ U × V) {v : X → E} (ub : ‖mat (raw v)‖ ≤ δ)
    (f : Rows X E) :
    (∑ y, ∑ a, ∑ b, ∑ z, ⟪v (e.symm (b,z)),f (e.symm (a,y))⟫^2) ≤ δ*‖f‖^2 := by
  rw [rows_energy e,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := raw_bound v (f (e.symm (a,y))) ub
  rwa [← e.symm.sum_comp (fun x => ⟪v x,f (e.symm (a,y))⟫^2),Fintype.sum_prod_type] at h

theorem flipped_norm (h : Cooperates s e) (v : (I → D) → E) :
    ‖flippedBlock v s‖ ≤ ‖mat (raw v)‖ := by
  refine bilinear_cap _ (norm_nonneg _) fun f g => ?_
  rw [PiLp.inner_apply,← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [flipped_row h,sum_inner,real_inner_smul_left]
  have b := sum_first e (v := v) le_rfl f
  conv_lhs at b => arg 2; ext y; rw [sum_comm]
  rw [mul_add]
  refine le_trans ?_ (add_le_add b (sum_first e (v := v) le_rfl g))
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun y _ => sum_le_sum fun a _ => sum_le_sum fun m _ =>
    sum_le_sum fun z _ => by
      nlinarith only [sq_nonneg (⟪v (e.symm (a,z)),f (e.symm (m,y))⟫-
        ⟪v (e.symm (m,z)),g (e.symm (a,y))⟫)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Partial transpose costs at most the dimension in operator norm. Use a coordinate test so no tensor norm comparison is needed. -/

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

def place (f : X → ℝ) (u : E) : Rows X E := WithLp.toLp 2 fun x => f x • u

omit [Fintype X] [FiniteDimensional ℝ E] in
theorem place_apply (f : X → ℝ) (u : E) (x : X) : place f u x = f x • u := rfl

def coord (b : OrthonormalBasis D ℝ E) (F : Rows X E) (i : D) (x : X) := ⟪b i,F x⟫

omit [Fintype X] [FiniteDimensional ℝ E] in
theorem place_expand (b : OrthonormalBasis D ℝ E) (f : Rows X E) :
    (∑ i, place (coord b f i) (b i)) = f := by
  ext x
  simp only [WithLp.ofLp_sum,Finset.sum_apply,place_apply,coord,b.sum_repr']

omit [FiniteDimensional ℝ E] in
theorem place_energy (b : OrthonormalBasis D ℝ E) (f : Rows X E) (j : D) :
    ∑ i, ‖place (coord b f i) (b j)‖^2 = ‖f‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,place_apply,coord,norm_smul,b.orthonormal.1,
    mul_one,Real.norm_eq_abs,sq_abs]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => b.sum_sq_inner_right _

def Reverses (A B : Rows X E →L[ℝ] Rows X E) : Prop :=
  ∀ (f g : X → ℝ) (u w : E), ⟪A (place f u),place g w⟫ = ⟪B (place f w),place g u⟫

omit [FiniteDimensional ℝ E] in
theorem Reverses.bound (b : OrthonormalBasis D ℝ E)
    {A B : Rows X E →L[ℝ] Rows X E} (h : Reverses A B) :
    ‖A‖ ≤ (Fintype.card D:ℝ)*‖B‖ := by
  refine bilinear_cap _ (by positivity) fun f g => ?_
  have pair (x y : Rows X E) : 2*⟪B x,y⟫ ≤ ‖B‖*(‖x‖^2+‖y‖^2) := by
    have z := (real_inner_le_norm _ y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))
    linarith only [z,mul_nonneg (norm_nonneg B) (sq_nonneg (‖x‖-‖y‖))]
  conv_lhs => rw [← place_expand b f,← place_expand b g]
  simp only [map_sum,sum_inner,inner_sum,h _ _ _ _,mul_sum]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => pair _ _).trans ?_
  simp only [mul_add,sum_add_distrib,← mul_sum]
  have a : ∑ i, ∑ j, ‖place (coord b g i) (b j)‖^2 = (Fintype.card D:ℝ)*‖g‖^2 := by
    rw [sum_comm]; simp only [place_energy,sum_const,card_univ,nsmul_eq_mul]
  rw [a]
  simp only [place_energy,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
