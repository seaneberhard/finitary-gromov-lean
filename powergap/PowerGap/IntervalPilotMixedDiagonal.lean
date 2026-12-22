/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Algebra.Algebra.Operations
public import PowerGap.IntervalPilotPowerFilter
public import PowerGap.IntervalPilotRealPhase
public import PowerGap.IntervalPilotRectangularFactors
public import PowerGap.PilotPrelude

/-! Quantitative decay for products and normalized sums of principal minors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {A : Type} {s r : Finset A} {z : A → ℝ}
  {h q m k : ℕ} {a u : ℝ}

theorem peak_product (unit : ∀ i ∈ s, |z i| ≤ 1) (sub : r ⊆ s)
    (small : ∀ i ∈ r, |z i| ≤ a) (many : m ≤ r.card)
    (lo : 0 ≤ a) (hi : a ≤ 1) :
    |∏ i ∈ s, z i| ≤ a^m := by
  rw [← prod_sdiff sub,abs_mul]
  have e : |∏ i ∈ s \ r, z i| ≤ 1 := by
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i hi => unit i (mem_sdiff.mp hi).1)
  have f : |∏ i ∈ r, z i| ≤ a ^ r.card := by
    rw [Finset.abs_prod,← prod_const]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) small
  exact (mul_le_mul e f (abs_nonneg _) (by norm_num)).trans (by
    rw [one_mul]
    exact pow_le_pow_of_le_one lo hi many)

variable [Fintype A]

theorem elem_mean_bound (lim : h ≤ Fintype.card A)
    (all : ∀ s : Finset A, s.card = h → |∏ i ∈ s, z i| ≤ a) :
    |((Fintype.card A).choose h : ℝ)⁻¹*elemSum z h| ≤ a := by
  have d : (0:ℝ) < (Fintype.card A).choose h := by
    exact_mod_cast Nat.choose_pos lim
  rw [abs_mul,abs_of_pos (inv_pos.mpr d),inv_mul_le_iff₀ d,elemSum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have u := sum_le_sum (s := (univ : Finset A).powersetCard h)
    fun s hs => all s (mem_powersetCard.mp hs).2
  simpa only [sum_const,card_powersetCard,card_univ,nsmul_eq_mul] using u

theorem filter_decay (lim : h ≤ Fintype.card A) (unit : ∀ i, |z i| ≤ 1)
    (pos : 0 < q) (bad : Finset A) (size : bad.card + k ≤ h)
    (small : ∀ i ∉ bad, |peakRow q z i| ≤ a) (lo : 0 ≤ a) (hi : a ≤ 1) :
    |powerFilter h q z| ≤ a^k := by
  apply elem_mean_bound lim
  intro s hs
  refine peak_product ?_ (sdiff_subset : s \ bad ⊆ s) ?_ ?_ lo hi
  · intro i _
    rw [peakRow,Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => peak_le pos (unit i) (unit j))
  · exact fun i u => small i (mem_sdiff.mp u).2
  · exact le_trans (by omega : k ≤ s.card - bad.card) (le_card_sdiff _ _)

theorem filter_unit (lim : h ≤ Fintype.card A) (unit : ∀ i, |z i| ≤ 1)
    (pos : 0 < q) : |powerFilter h q z| ≤ 1 := by
  apply elem_mean_bound lim
  intro s _
  rw [Finset.abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [peakRow,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => peak_le pos (unit i) (unit j))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A near coincidence of q-th powers suppresses an entire determinant at many separated arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {A : Type} {s r : Finset A} {z : A → ℝ}
  {h q m k : ℕ} {a u : ℝ}

theorem peak_far {x y : ℝ} (p : 0 < q) (far : u ≤ |x-y|)
    (pos : 0 < u) (near : |turnCos q x-turnCos q y| ≤ a*u) :
    |anglePeak q x y| ≤ a := by
  have d : 1 ≤ (q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast p)
  rw [anglePeak,abs_mul,abs_of_pos (by positivity : 0 < ((q:ℝ)^2)⁻¹)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ d)).trans ?_
  apply le_of_mul_le_mul_right _ pos
  rw [← turnSlope_eq,abs_mul,mul_comm] at near
  exact (mul_le_mul_of_nonneg_left far (abs_nonneg _)).trans near

variable [Fintype A]

theorem pk_row_small (unit : ∀ i, |z i| ≤ 1) (p : 0 < q)
    (pos : 0 < u) (lo : 0 ≤ a) (hi : a ≤ 1)
    (bad : Finset A) (i : A)
    (near : ∀ j ∉ bad, |turnCos q (z i)-turnCos q (z j)| ≤ a*u)
    (sep : m + bad.card ≤ (univ.filter fun j => u ≤ |z i-z j|).card) :
    |peakRow q z i| ≤ a^m := by
  let t := univ.filter fun j => u ≤ |z i-z j|
  have q₀ : m ≤ (t \ bad).card :=
    le_trans (Nat.le_sub_of_add_le sep) (le_card_sdiff _ _)
  have hu : ∀ j ∈ t, u ≤ |z i-z j| := fun j hj => (Finset.mem_filter.mp hj).2
  exact peak_product (fun j _ => peak_le p (unit i) (unit j)) (subset_univ (t \ bad))
    (fun j hj => peak_far p (hu j (Finset.mem_sdiff.mp hj).1) pos
      (near j (mem_sdiff.mp hj).2)) q₀ lo hi

theorem filter_kill (lim : h ≤ Fintype.card A) (unit : ∀ i, |z i| ≤ 1) (p : 0 < q)
    (pos : 0 < u) (lo : 0 ≤ a) (hi : a ≤ 1)
    (bad : Finset A) (few : bad.card + k ≤ h)
    (near : ∀ i ∉ bad, ∀ j ∉ bad, |turnCos q (z i)-turnCos q (z j)| ≤ a*u)
    (sep : ∀ i, m + bad.card ≤ (univ.filter fun j => u ≤ |z i-z j|).card) :
    |powerFilter h q z| ≤ a^(m*k) := by
  rw [pow_mul]
  refine filter_decay lim unit p bad few (fun i good => ?_) (pow_nonneg lo _)
    (pow_le_one₀ lo hi)
  exact pk_row_small unit p pos lo hi bad i (near i good) (sep i)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The eigenvalues of the symmetric part of a rotation evolve by the real Chebyshev recurrence. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

def cosOp (U : Rot E) : E →L[ℝ] E := (2:ℝ)⁻¹ • (op U + op U⁻¹)

theorem cosOp_symm (U : Rot E) : (cosOp U).toLinearMap.IsSymmetric := by
  have e : adjoint (cosOp U) = cosOp U := by
    rw [cosOp,map_smulₛₗ,map_add,counit,counit,starRingEnd_apply,star_trivial]
    change (2:ℝ)⁻¹ • (op U⁻¹+op U⁻¹⁻¹) = _
    rw [inv_inv,add_comm]
  intro x y
  change ⟪cosOp U x,y⟫ = ⟪x,cosOp U y⟫
  rw [← adjoint_inner_left,e]

omit [FiniteDimensional ℝ E] in
theorem cosOp_contract (U : Rot E) : ‖cosOp U‖ ≤ 1 := by
  rw [cosOp,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
  have y := (norm_add_le (op U) (op U⁻¹)).trans (add_le_add (norm_op _) (norm_op _))
  linarith

omit [FiniteDimensional ℝ E] in
theorem cosOp_one : cosOp (1 : Rot E) = 1 := by
  rw [cosOp,inv_one,map_one]
  module

theorem cosOp_trace (U : Rot E) : tau (cosOp U) = tau (op U) := by
  have e : op U⁻¹ = adjoint (op U) := (counit U).symm
  rw [cosOp,e,map_smul,map_add,tau_adj,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
theorem cosOp_rec (U : Rot E) (n : ℕ) :
    cosOp (U^(n+2)) = (2:ℝ) • (cosOp (U^(n+1))*cosOp U) - cosOp (U^n) := by
  have a : U^(n+1)*U⁻¹ = U^n := by rw [pow_succ,mul_inv_cancel_right]
  have d : (U^(n+1))⁻¹*U = (U^n)⁻¹ := by
    rw [pow_succ',mul_inv_rev,inv_mul_cancel_right]
  have e : (U^(n+1))⁻¹*U⁻¹ = (U^(n+2))⁻¹ := by
    rw [← mul_inv_rev,← pow_succ']
  unfold cosOp
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_add,
    ← map_mul,← map_mul,← map_mul,← map_mul,a,d,e,← pow_succ]
  module

omit [FiniteDimensional ℝ E] in
theorem cosOp_eval (g : Diagonal b (cosOp U) z) (n : ℕ) (i : A) :
    cosOp (U^n) (b i) = turnCos n (z i) • b i := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero,cosOp_one,turnCos,one_smul]; rfl
  | one => rw [pow_one,turnCos,g.eval]
  | more n u v =>
    rw [cosOp_rec,sub_apply,smul_apply]
    change (2:ℝ) • cosOp (U^(n+1)) (cosOp U (b i)) - _ = _
    rw [g.eval,map_smul,v,u,turnCos,smul_smul,smul_smul,sub_smul,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem cosOp_unit (g : Diagonal b (cosOp U) z) (i : A) : |z i| ≤ 1 := by
  have e := (cosOp U).le_of_opNorm_le (cosOp_contract U) (b i)
  rwa [g.eval,norm_smul,b.orthonormal.norm_eq_one,mul_one,mul_one,Real.norm_eq_abs] at e

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Averaging a nearly scalar orbit yields one approximate scalar at scale two over the orbit length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

theorem twist_residual (c : X*adjoint X = 1) (le : ‖X‖ ≤ 1) (V : Rot E) (H : ℕ) :
    ‖(op V-X)*twistAverage (adjoint X*op V) H‖ ≤ 2/H := by
  have l : ‖adjoint X*op V‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    rw [adjoint.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_op _)).trans le
  have r : op V-X = X*(adjoint X*op V-1) := by
    rw [mul_sub,← mul_assoc,c,one_mul,mul_one]
  rw [r,mul_assoc]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) le).trans
    (twist_error _ H l))

theorem inverse_residual (c : Commute X (op V)) (e : adjoint X*X = 1)
    (le : ‖X‖ ≤ 1) (Y : E →L[ℝ] E) :
    ‖(op V⁻¹-adjoint X)*Y‖ ≤ ‖(op V-X)*Y‖ := by
  have i : op V⁻¹*X = X*op V⁻¹ := by
    calc
      _ = op V⁻¹*(X*op V)*op V⁻¹ := by
        rw [mul_assoc,mul_assoc,← map_mul op,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [c.eq,← mul_assoc,← map_mul op,inv_mul_cancel,map_one,one_mul]
  have k : op V⁻¹-adjoint X = -(adjoint X*op V⁻¹)*(op V-X) := by
    rw [neg_mul,mul_sub,mul_assoc,mul_assoc,← map_mul op,inv_mul_cancel,map_one,mul_one,
      i,← mul_assoc,e,one_mul,neg_sub]
  rw [k,mul_assoc,neg_mul,norm_neg]
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  refine (norm_mul_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_op _)).trans le

theorem cosine_residual (s : ScalarList J K) (c : Commute J (op V))
    (a : J = 0 → u.im = 0) (b : ‖u‖ = 1) (Y : E →L[ℝ] E) :
    ‖(cosOp V-u.re • (1:E →L[ℝ] E))*Y‖ ≤ ‖(op V-scaleMatrix J u)*Y‖ := by
  let X := scaleMatrix J u
  have q := inverse_residual (scale_central c u) (scale_unit s a b).1
    ((scale_bound (scalar_cases s).1 _).trans_eq b) Y
  have g : cosOp V - u.re • (1:E →L[ℝ] E) =
      (2:ℝ)⁻¹ • ((op V-X)+(op V⁻¹-adjoint X)) := by
    rw [cosOp,sub_add_sub_comm,scale_symmetric s u]
    module
  rw [g,smul_mul_assoc,add_mul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  have t := norm_add_le ((op V-X)*Y) ((op V⁻¹-adjoint X)*Y)
  dsimp [X] at t ⊢
  linarith only [t,q]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The same averaging witness controls the singular values and the real spectrum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

structure FlatMean (V : Rot E) (J : E →L[ℝ] E) (H : ℕ) (ε : ℝ)
    (u : ℂ) (M : E →L[ℝ] E) : Prop where
  unit : ‖u‖ = 1
  close : ‖frame (M-1)‖ ≤ 27*ε
  residual : ‖(op V-scaleMatrix J u)*M‖ ≤ 2/H
  cosine : ‖(cosOp V-u.re • (1:E →L[ℝ] E))*M‖ ≤ 2/H

theorem FlatMean.gram (s : ScalarList J K) (p : FlatMean V J H ε u X) :
    ‖(adjoint (op V-scaleMatrix J u)*(op V-scaleMatrix J u))*X‖ ≤ 4/H := by
  rw [mul_assoc]
  have g : ‖adjoint (op V-scaleMatrix J u)‖ ≤ 2 := by
    rw [adjoint.norm_map]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_op _)
      ((scale_bound (scalar_cases s).1 _).trans_eq p.unit)).trans_eq (by norm_num))
  exact (norm_mul_le _ _).trans ((mul_le_mul g p.residual (norm_nonneg _) (by norm_num)).trans_eq
    (by ring))

theorem flat_mean [Nontrivial E] (s : ScalarList J K) (c : Commute J (op V))
    (f : FlatPowers J V (2*H) ε) (pos : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) :
    ∃ (u : ℂ) (M : E →L[ℝ] E), FlatMean V J H ε u M := by
  obtain ⟨u,b,a,d⟩ := power_phase_approx s f pos nn tiny
  let M := twistAverage (adjoint (scaleMatrix J u)*op V) H
  have e := twist_residual (scale_unit s a b).2
    ((scale_bound (scalar_cases s).1 _).trans_eq b) V H
  refine ⟨u,M,b,?_,e,(cosine_residual s c a b M).trans e⟩
  refine twist_close _ pos _ ?_
  intro i hi
  rw [twist_frame s a b c]
  exact frame_scalar_approx s nn (f i (by omega)) (d i hi.le)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Very few basis vectors can have a large displacement by the averaging operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

def badVectors (b : OrthonormalBasis A ℝ E) (X : E →L[ℝ] E) :=
  univ.filter fun i => 1/2 ≤ ‖(X-1) (b i)‖

theorem frame_basis [Nontrivial E] (b : OrthonormalBasis A ℝ E) (Y : E →L[ℝ] E) :
    (∑ i, ‖Y (b i)‖^2) = dR E * ‖frame Y‖^2 := by
  rw [← vec_scale,vec_square,realTr_basis b]
  apply sum_congr rfl
  intro i _
  change _ = ⟪adjoint Y (Y (b i)),b i⟫
  rw [adjoint_inner_left,real_inner_self_eq_norm_sq]

theorem badVectors_count [Nontrivial E] (b : OrthonormalBasis A ℝ E) (X : E →L[ℝ] E) :
    ((badVectors b X).card:ℝ) ≤ 4*dR E*‖frame (X-1)‖^2 := by
  rw [mul_assoc,← frame_basis b]
  have h : ∑ _ ∈ badVectors b X, (1:ℝ)/4 ≤ ∑ i, ‖(X-1) (b i)‖^2 := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sq_nonneg _)
    intro i hi
    have u := (mem_filter.mp hi).2
    nlinarith only [u]
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h]

theorem flat_bad [Nontrivial E] (p : FlatMean V J H ε u X) (b : OrthonormalBasis A ℝ E) :
    ((badVectors b X).card:ℝ) ≤ 3000 * (dR E*ε^2) := by
  refine (badVectors_count b X).trans ?_
  have a := pow_le_pow_left₀ (norm_nonneg _) p.close 2
  have v := mul_le_mul_of_nonneg_left a (dR_nonneg E)
  linarith only [v,mul_nonneg (dR_nonneg E) (sq_nonneg ε)]

omit [FiniteDimensional ℝ E] in
theorem good_axis {i : A} (good : i ∉ badVectors b X) :
    1/2 ≤ ⟪X (b i), b i⟫ := by
  have h : ‖(X-1) (b i)‖ < 1/2 := by
    exact lt_of_not_ge (fun l => good (mem_filter.mpr ⟨mem_univ i,l⟩))
  have e := real_inner_le_norm (b i) (b i-X (b i))
  rw [norm_sub_rev,inner_sub_right,real_inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one,one_mul,one_pow,real_inner_comm] at e
  change ‖X (b i) - b i‖ < 1/2 at h
  linarith only [e,h]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A rank bound for a real matrix, with no symmetry or positivity requirement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I}

variable [Fintype I]

theorem row_projected_trace (W : Submodule ℝ (EuclideanSpace ℝ I)) (f : I → W) :
    (∑ i, (f i).val i)^2 ≤
      (finrank ℝ W:ℝ) * ∑ i, ∑ j, ((f i).val j)^2 := by
  let b := stdOrthonormalBasis ℝ W
  have di (i : I) :
      ∑ j, (b j).val i * ⟪b j,f i⟫ = (f i).val i := by
    let g := (EuclideanSpace.proj i).comp (W.subtypeL)
    have q := congrArg g (b.sum_repr' (f i))
    rw [map_sum] at q
    simp only [map_smul, smul_eq_mul] at q
    have z (y : W) : g y = y.val i := rfl
    simpa only [z,mul_comm] using q
  have e := sum_mul_sq_le_sq_mul_sq (univ : Finset (I × Fin (finrank ℝ W)))
    (fun x => (b x.2).val x.1) (fun x => ⟪b x.2,f x.1⟫)
  simp only [Fintype.sum_prod_type,di,OrthonormalBasis.sum_sq_inner_right] at e
  have a : (∑ i, ∑ j, ((b j).val i)^2) = (finrank ℝ W:ℝ) := by
    rw [sum_comm]
    simp only [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe,
      OrthonormalBasis.norm_eq_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [a] at e
  simpa only [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe] using e

theorem row_trace (W : Submodule ℝ (I → ℝ)) (f : I → I → ℝ)
    (mem : ∀ i, f i ∈ W) :
    (∑ i, f i i)^2 ≤ (finrank ℝ W:ℝ) * ∑ i, ∑ j, (f i j)^2 := by
  let g := (EuclideanSpace.equiv I ℝ).symm.toLinearEquiv
  let V := W.map g.toLinearMap
  let F (i : I) : V := ⟨g (f i),Submodule.mem_map_of_mem (mem i)⟩
  have h := row_projected_trace V F
  dsimp only [V] at h
  rw [g.finrank_map_eq] at h
  exact h

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A rank argument for labelled unit vectors with an auxiliary, possibly asymmetric kernel. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I}

variable [Fintype I] {W : Submodule ℝ (I → ℝ)} {n : ℕ} {a : ℝ}

theorem row_code (p : HasList W n) (K : I → I → ℝ)
    (mem : ∀ i, K i ∈ W) (diag : ∀ i, K i i = 1)
    (pair : ∀ i j, i ≠ j → (K i j)^2 ≤ a) (ha : 0 ≤ a)
    (small : 2*(n:ℝ)*a ≤ 1) : Fintype.card I ≤ 2*n := by
  have row (i : I) : ∑ j, (K i j)^2 ≤ 1 + (Fintype.card I:ℝ)*a := by
    calc
      _ ≤ ∑ j, ((if j = i then 1 else 0) + a) := by
        apply sum_le_sum
        intro j _
        by_cases h : j = i
        · simpa [h,diag] using ha
        · simpa [h] using pair i j (Ne.symm h)
      _ = _ := by simp [sum_add_distrib]
  have h := row_trace W K mem
  simp only [diag,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have e : (Fintype.card I:ℝ)^2 ≤
      n*((Fintype.card I:ℝ)*(1+(Fintype.card I:ℝ)*a)) := by
    refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact_mod_cast p.bound
    · simpa only [sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (s := (univ : Finset I)) (fun i _ => row i)
  have y := mul_le_mul_of_nonneg_left small (sq_nonneg (Fintype.card I:ℝ))
  have z : (Fintype.card I:ℝ) ≤ 2*(n:ℝ) := by
    by_contra! l
    have hpos : 0 < (Fintype.card I:ℝ) := lt_of_le_of_lt (by positivity) l
    nlinarith only [e,y,mul_lt_mul_of_pos_left l hpos]
  exact_mod_cast z

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem sym_row {A : Type} [Fintype A] (b : OrthonormalBasis A ℝ E)
    (v : I → E) (k : ℕ) :
    ∃ V : Submodule ℝ (I → ℝ), HasList V (Fintype.card (Sym A k)) ∧
         ∀ i, (fun j => ⟪v i,v j⟫^k) ∈ V := by
  let f (a : Sym A k) (i : I) := powers b (v i) a
  refine ⟨Submodule.span ℝ (Set.range f),⟨_,inferInstance,f,rfl,le_rfl⟩,fun i => ?_⟩
  have e : (fun j => ⟪v i,v j⟫^k) = ∑ a, f a i • f a := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,powers_dot]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a,rfl⟩)

omit [FiniteDimensional ℝ E] in
theorem polynomial_code {A : Type} [Fintype A] (b : OrthonormalBasis A ℝ E)
    (v : I → E) (unit : ∀ i, ‖v i‖ = 1) (p : HasList W n) (m k : ℕ)
    (K : I → I → ℝ) (mem : ∀ i, K i ∈ W^m) (diag : ∀ i, K i i = 1)
    (pair : ∀ i j, i ≠ j → |⟪v i, v j⟫^k*K i j| ≤ a^k)
    (small : 2*((Fintype.card (Sym A k):ℝ)*(n:ℝ)^m)*(a^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*(Fintype.card (Sym A k)*n^m) := by
  obtain ⟨T,t,ht⟩ := sym_row b v k
  refine row_code (t.mul (p.pow m)) (fun i j => ⟪v i, v j⟫^k*K i j)
    (fun i => Submodule.mul_mem_mul (ht i) (mem i)) ?_ ?_
    (sq_nonneg (a^k)) (by push_cast; exact small)
  · intro i
    rw [diag,real_inner_self_eq_norm_sq,unit,one_pow,one_pow,mul_one]
  · intro i j h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (pair i j h) _

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! All first degree matrix coefficients in a relative rotation use a common space of dimension at most d squared plus one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {I : Type}

omit [FiniteDimensional ℝ E] in
theorem coordinate_space (f : I → Rot E) (c : OrthonormalBasis A ℝ E) :
    ∃ W : Submodule ℝ (I → ℝ), HasList W ((Fintype.card A)^2 + 1) ∧
    1 ∈ W ∧ ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W := by
  let g : Option (A × A) → I → ℝ := fun a =>
    a.elim 1 fun v i => ⟪op (f i) (c v.1),c v.2⟫
  let W := Submodule.span ℝ (Set.range g)
  refine ⟨W,⟨_,inferInstance,g,rfl,by simp [sq]⟩,Submodule.subset_span ⟨none,rfl⟩,?_⟩
  intro x y
  have col (j : A) : (fun i => ⟪op (f i) (c j),y⟫) ∈ W := by
    have h : (fun i => ⟪op (f i) (c j),y⟫) =
        ∑ k, ⟪c k,y⟫ • g (some (j,k)) := by
      ext i
      rw [Finset.sum_apply,← c.sum_inner_mul_inner]
      apply sum_congr rfl
      intro k _
      exact mul_comm _ _
    rw [h]
    exact W.sum_mem fun k _ => W.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
  have h : (fun i => ⟪op (f i) x,y⟫) =
      ∑ j, ⟪c j,x⟫ • (fun i => ⟪op (f i) (c j),y⟫) := by
    ext i
    rw [Finset.sum_apply]
    conv_lhs => rw [← c.sum_repr' x]
    rw [map_sum,sum_inner]
    simp only [map_smul,real_inner_smul_left,Pi.smul_apply,smul_eq_mul]
  rw [h]
  exact W.sum_mem fun j _ => W.smul_mem _ (col j)

theorem cosine_lift {W : Submodule ℝ (I → ℝ)} (f : I → Rot E)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) (b : I → OrthonormalBasis A ℝ E) (z : I → A → ℝ)
    (d : ∀ i, Diagonal (b i) (cosOp (g⁻¹ * f i)) (z i)) :
    z ∈ liftRows b W := by
  intro x y
  have e (i : I) : specOp (b i) (z i) = cosOp (g⁻¹ * f i) :=
    specOp_ext (d i).eval
  have r (i : I) (x y : E) : ⟪op (g⁻¹ * f i) x,y⟫ = ⟪op (f i) x,op g y⟫ := by
    rw [map_mul,← adjoint_inner_left,counit]
    rfl
  have a (i : I) : ⟪op (g⁻¹ * f i)⁻¹ x,y⟫ = ⟪op (g⁻¹ * f i) y,x⟫ := by
    rw [real_inner_comm x,← adjoint_inner_left,counit]
    rfl
  simp_rw [e,cosOp,smul_apply,real_inner_smul_left,add_apply,inner_add_left,a,r]
  exact W.smul_mem _ (W.add_mem (rows x (op g y)) (rows y (op g x)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The scalar filter on a rotation and the common degree bound for all its translates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

def angleBasis (U : Rot E) := (exists_diagonal (cosOp_symm U)).choose
def angleValues (U : Rot E) := (exists_diagonal (cosOp_symm U)).choose_spec.choose

theorem angle_diag (U : Rot E) : Diagonal (angleBasis U) (cosOp U) (angleValues U) :=
  (exists_diagonal (cosOp_symm U)).choose_spec.choose_spec

theorem angleValues_unit (U : Rot E) (i) : |angleValues U i| ≤ 1 :=
  cosOp_unit (angle_diag U) i

theorem angleValues_one : angleValues (1 : Rot E) = 1 := by
  ext i
  let b := angleBasis (1 : Rot E)
  have c := (angle_diag (1 : Rot E)).eval i
  rw [cosOp_one] at c
  apply smul_left_injective ℝ (b.orthonormal.ne_zero i)
  exact c.symm.trans (one_smul ℝ (b i)).symm

def angleFilter (h q : ℕ) (U : Rot E) := powerFilter h q (angleValues U)

variable {h q : ℕ}

theorem angleFilter_unit (p : 0 < q) (lim : h ≤ finrank ℝ E) (U : Rot E) :
    |angleFilter h q U| ≤ 1 :=
  filter_unit (by rwa [Fintype.card_fin]) (angleValues_unit U) p

theorem angleFilter_one (p : 0 < q) (lim : h ≤ finrank ℝ E) :
    angleFilter h q (1 : Rot E) = 1 := by
  rw [angleFilter,angleValues_one]
  exact filter_one p (by rwa [Fintype.card_fin])

theorem angleFilter_degree {I : Type} {W : Submodule ℝ (I → ℝ)}
    (f : I → Rot E) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) (lim : h ≤ finrank ℝ E) (q : ℕ) :
    (fun i => angleFilter h q (g⁻¹*f i)) ∈ W^((q-1)*finrank ℝ E*h) := by
  have p := cosine_lift f rows g _ _ fun i => angle_diag (g⁻¹*f i)
  have a := filter_degree (stdOrthonormalBasis ℝ E) _ one _ p h q (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The residual bounds each good eigenvalue separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

omit [FiniteDimensional ℝ E] in
theorem eigen_cluster (g : Diagonal b Y z) (c : ℝ) (i : A) (e : i ∉ badVectors b X) :
    |z i-c| ≤ 2*‖(Y-c • (1:E →L[ℝ] E))*X‖ := by
  let T := (Y-c • (1:E →L[ℝ] E))*X
  have a : ⟪T (b i), b i⟫ = (z i-c)*⟪X (b i), b i⟫ := by
    change ⟪Y (X (b i)) - c • X (b i), b i⟫ = _
    have f : ⟪Y (X (b i)), b i⟫ = ⟪X (b i), Y (b i)⟫ := g.symm _ _
    rw [inner_sub_left,f,g.eval,real_inner_smul_right,real_inner_smul_left,sub_mul]
  have h := abs_real_inner_le_norm (T (b i)) (b i)
  have t := T.le_opNorm (b i)
  rw [a,abs_mul,b.orthonormal.norm_eq_one,mul_one] at h
  rw [b.orthonormal.norm_eq_one,mul_one] at t
  have r := mul_le_mul_of_nonneg_left ((good_axis e).trans (le_abs_self _)) (abs_nonneg (z i-c))
  change _ ≤ 2*‖T‖
  linarith only [h,t,r]

theorem cosine_cluster (q : ℕ) (p : FlatMean (V^q) J H ε u X)
    (i) (good : i ∉ badVectors (angleBasis V) X) :
    |turnCos q (angleValues V i) - u.re| ≤ 4/H := by
  have e : Diagonal (angleBasis V) (cosOp (V^q)) (fun j => turnCos q (angleValues V j)) :=
    ⟨cosOp_symm _,cosOp_eval (angle_diag V) q⟩
  exact (eigen_cluster e u.re i good).trans
    ((mul_le_mul_of_nonneg_left p.cosine (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

theorem gram_cluster (g : Diagonal b (adjoint Y*Y) z)
    (i : A) (e : i ∉ badVectors b X) :
    z i ≤ 2*‖(adjoint Y*Y)*X‖ := by
  have h := eigen_cluster g 0 i e
  rw [sub_zero,zero_smul,sub_zero] at h
  exact (le_abs_self _).trans h

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A second moment criterion for spectral spread, uniform in the center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {A : Type} {s r : Finset A} {z : A → ℝ}
  {h q m k : ℕ} {a u : ℝ}

variable [Fintype A] {v c : ℝ}

theorem sparse_distance (z : A → ℝ) (p : 0 ≤ v)
    (second : ∑ i, (z i)^2 ≤ (Fintype.card A:ℝ)*v^2)
    (u c : ℝ) (nn : 0 ≤ u)
    (few : 512*(univ.filter fun i => u ≤ |z i-c|).card ≤ Fintype.card A) :
    ∑ i, |z i-c| ≤ (Fintype.card A:ℝ)*(u+(v+|c|)/16) := by
  let t := univ.filter fun i => u ≤ |z i-c|
  let d := (Fintype.card A:ℝ)
  have a : ∑ i ∈ t, |z i-c|^2 ≤ 2*d*(v^2+|c|^2) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun i _ _ => sq_nonneg _)).trans ?_
    have w := sum_le_sum (s := (univ : Finset A))
      (fun i _ => show |z i-c|^2 ≤ 2*(z i)^2 + 2*c^2 by
        rw [sq_abs]
        nlinarith [sq_nonneg (z i+c)])
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at w
    rw [sq_abs]
    unfold d
    linarith only [w,second]
  have h : (t.card:ℝ)*512 ≤ d := by
    rw [mul_comm]
    unfold d t
    exact_mod_cast few
  have e := sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (fun i => |z i-c|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at e
  have f : ∑ i ∈ t, |z i-c| ≤ d*((v+|c|)/16) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have w : (t.card:ℝ) ≤ d/512 := by linarith
    apply e.trans
    apply (mul_le_mul w a (by positivity) (by positivity)).trans
    have q : v^2+|c|^2 ≤ (v+|c|)^2 := by nlinarith [mul_nonneg p (abs_nonneg c)]
    nlinarith only [mul_le_mul_of_nonneg_left q (sq_nonneg d)]
  have g : ∑ i, |z i-c| ≤ ∑ i, (u + if i ∈ t then |z i-c| else 0) := by
    apply sum_le_sum
    intro i _
    split_ifs with e
    · exact le_add_of_nonneg_left nn
    · have w : ¬ u ≤ |z i-c| := fun h => e (mem_filter.mpr ⟨mem_univ _,h⟩)
      simpa using (not_le.mp w).le
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter] at g
  simp only [filter_mem_eq_inter,univ_inter] at g
  unfold d at f
  linarith only [g,f]

theorem many_distances [Nonempty A] (z : A → ℝ) (p : 0 < v)
    (second : ∑ i, (z i)^2 ≤ (Fintype.card A:ℝ)*v^2)
    (u c : ℝ) (nn : 0 ≤ u) (lo : 100*u ≤ v)
    (test : (Fintype.card A:ℝ) * (v/3-|c|/100) ≤ ∑ i, |z i-c|) :
    Fintype.card A < 512*(univ.filter fun i => u ≤ |z i-c|).card := by
  by_contra! f
  have e := sparse_distance z p.le second u c nn f
  have y : ∑ i, |z i| ≤ (Fintype.card A:ℝ)*v := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset A)
      (fun _ => (1:ℝ)) (fun i => |z i|)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,sq_abs] at h
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left second (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]
  have g := sum_le_sum (s := (univ : Finset A)) fun i _ =>
    show |c| ≤ |z i-c|+|z i| by
      simpa [abs_sub_comm,add_comm] using abs_sub_le c (z i) 0
  rw [sum_const,nsmul_eq_mul,card_univ,sum_add_distrib] at g
  have d : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  linarith only [e,y,g,test,mul_le_mul_of_nonneg_left lo d.le,mul_pos d p]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Testing a diagonal operator against a contraction in the complex scalar trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

omit [FiniteDimensional ℝ E] in
theorem diagonal_realTr (Y : E →L[ℝ] E) (d : ∀ i, X (b i) = z i • b i) :
    |realTr (Y*X)| ≤ ‖Y‖ * ∑ i, |z i| := by
  rw [realTr_basis b,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  change |⟪Y (X (b i)),b i⟫| ≤ _
  rw [d,map_smul,real_inner_smul_left,abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  have e := Y.le_opNorm (b i)
  rw [b.orthonormal.norm_eq_one,mul_one] at e ⊢
  exact e

variable [Nontrivial E]

theorem mixed_diagonal (p : ScalarList J K)
    (V : Rot E) (d : ∀ i, X (b i) = z i • b i) :
    dR E * ‖ctau J (X * op V)‖ ≤ ∑ i, |z i| := by
  let Z := X * op V
  let T := adjoint (scaleMatrix J (ctau J Z))
  have u : ‖op V * T‖ ≤ ‖ctau J Z‖ := by
    apply (norm_mul_le _ _).trans
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans ?_
    unfold T
    rw [adjoint.norm_map]
    exact scale_bound (scalar_cases p).1 _
  have e := diagonal_realTr (op V*T) d
  rw [mul_assoc,realTr_comm,mul_assoc] at e
  have y : realTr (T*Z) = dR E * ‖ctau J Z‖^2 := by
    rw [← trace_pairing,tau_eq,mul_inv_cancel_left₀ (dR_pos (E := E)).ne']
  change |realTr (T*Z)| ≤ _ at e
  rw [y] at e
  change dR E * ‖ctau J Z‖ ≤ _
  rcases eq_or_ne ‖ctau J Z‖ 0 with h|h
  · rw [h,mul_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have w := (le_abs_self _).trans (e.trans (mul_le_mul_of_nonneg_right u
    (sum_nonneg fun _ _ => abs_nonneg _)))
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  linarith only [w]

theorem ctau_mul_cos (p : ScalarList J K) (U : Rot E) (c : ℝ) :
    ctau J ((cosOp U - c • 1)*op U) = (1+rotTrace J (U*U))/2 - c*rotTrace J U := by
  have j : adjoint J = -J := by
    rcases (scalar_cases p).1 with e|e
    · simp [e]
    · exact e.1
  have w : op U⁻¹*op U = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  rw [sub_mul,smul_mul_assoc,one_mul,ctau_sub,cosOp,smul_mul_assoc,add_mul,w,
    ← ctau_one j]
  simp only [rotTrace,map_mul]
  apply Complex.ext
  · simp [ctau_re,map_add,map_smul,smul_eq_mul]
    ring
  · simp [ctau_im,map_add,map_smul,smul_eq_mul,mul_add]
    ring

theorem cosine_square_mean (U : Rot E) :
    ∑ i, (angleValues U i)^2 = dR E*((1+tau (op (U*U)))/2) := by
  let b := angleBasis U
  have e : tau (cosOp (U^2)) = (dR E)⁻¹ * ∑ i, (2*(angleValues U i)^2-1) := by
    rw [tau_eq,realTr_basis b]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold b
    rw [cosOp_eval (angle_diag U),real_inner_smul_left]
    simp [turnCos,(angleBasis U).orthonormal.norm_eq_one]
    ring
  rw [cosOp_trace,sq,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← div_eq_inv_mul,eq_div_iff (dR_pos (E := E)).ne'] at e
  unfold dR at *
  linarith only [e]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
