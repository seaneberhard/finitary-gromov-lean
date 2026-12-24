/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctProjectedSkew

/-! Replacing a letter with its projection in a pair of traces costs the normalized rank loss twice. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

def tracePair (S B M D : E →L[ℝ] E) := tau (adjoint S*M) * tau (B*S*D)

def adjustedPair (S B M D : E →L[ℝ] E) :=
  tracePair S B M D - (dR E)⁻¹ * tau (B * adjoint (M*adjoint S) * S * D)

theorem tracePair_change (x : Thin (S-A) ε) (s : ‖S‖ ≤ 1) (a : ‖A‖ ≤ 1)
    (y : ‖B‖ ≤ 1) (m : ‖M‖ ≤ 1) (d : ‖D‖ ≤ 1) :
    |tracePair S B M D - tracePair A B M D| ≤ 2*ε := by
  have h : |tau (adjoint S*M)-tau (adjoint A*M)| ≤ ε := by
    rw [← map_sub,← sub_mul,← map_sub,tau_comm]
    exact x.adj M m
  have l : |tau (B*S*D)-tau (B*A*D)| ≤ ε := by
    rw [← map_sub,← sub_mul,← mul_sub]
    exact x.sandwich y d
  have aux {u v q r : ℝ} (p : |u-q| ≤ ε) (f : |v-r| ≤ ε) (w : |v| ≤ 1) (z : |q| ≤ 1) :
      |u*v-q*r| ≤ 2*ε := by
    rw [show u*v-q*r = (u-q)*v+q*(v-r) by ring,two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) w).trans p
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) z).trans f
  exact aux h l (trace_small (mul_small y s) d) (trace_small ((adjoint.norm_map _).le.trans a) m)

theorem adjustedPair_change (p : ‖P‖ ≤ 1) (x : Thin (1-P) ε) (s : ‖S‖ ≤ 1)
    (y : ‖B‖ ≤ 1) (m : ‖M‖ ≤ 1) (d : ‖D‖ ≤ 1) :
    |adjustedPair (P*S) B M D - tracePair S B M D| ≤ 2*ε+(dR E)⁻¹ := by
  have q : Thin (S-P*S) ε := by simpa only [sub_mul,one_mul] using x.right s
  have a := mul_small p s
  have f := tracePair_change q s a y m d
  rw [abs_sub_comm] at f
  rw [adjustedPair,sub_right_comm]
  refine (abs_sub _ _).trans (add_le_add f ?_)
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E))]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (dR_nonneg E)) (trace_small
    (mul_small (mul_small y ((adjoint.norm_map _).le.trans
      (mul_small m ((adjoint.norm_map _).le.trans a)))) a) d)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Summing the two skew insertions. The main term factors into two normalized traces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

def skewSumTest (R : Fin 4 → E →L[ℝ] E) (P B M D : E →L[ℝ] E) : ℝ :=
  (-8*(dR E)⁻¹) * ∑ i, ∑ j, tau (B*crossGen (b i) (b j) *
    (M*tiltGen R P (crossGen (b i) (b j))*D))

omit [FiniteDimensional ℝ E] in
theorem interchange_three {T : Type} [Fintype T] (f : I → I → T → ℝ) :
    ∑ i, ∑ j, ∑ r, f i j r = ∑ r, ∑ i, ∑ j, f i j r := by
  rw [sum_comm (f := fun r i => ∑ j, f i j r)]
  exact sum_congr rfl fun i _ => sum_comm

theorem skewSumTest_exact (R : Fin 4 → E →L[ℝ] E) (P B M D : E →L[ℝ] E) :
    skewSumTest b R P B M D = ∑ i, adjustedPair (P*R i) B M D := by
  have e (C : E →L[ℝ] E) :
      tau (B*C*(M*tiltGen R P C*D)) =
      (1/4:ℝ) * ∑ i, tau (B * (C * M *
        (adjoint (P*R i) * C * (P*R i))) * D) := by
    simp only [tiltGen,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]
    simp only [mul_sum,sum_mul,map_sum,mul_assoc]
  unfold skewSumTest
  simp_rw [e]
  simp_rw [← Finset.mul_sum]
  rw [interchange_three,← mul_assoc,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [tau_cross_sum,adjustedPair,tracePair,tau_comm (adjoint _),tau_eq (M * _)]
  ring

theorem skewSumTest_bound (r : ∀ i, ‖R i‖ ≤ 1) (p : Shield Q R P ε)
    (y : ‖B‖ ≤ 1) (m : ‖M‖ ≤ 1) (d : ‖D‖ ≤ 1) :
    |skewSumTest b R P B M D - ∑ i, tracePair (R i) B M D| ≤
      4 * (2*ε+(dR E)⁻¹) := by
  rw [skewSumTest_exact,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    adjustedPair_change p.bound p.trace (r i) y m d).trans_eq (by simp [mul_add]))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The skew sum of differentiated alternating traces approximates the target residual pointwise. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

def localDiff (R : Fin 4 → E →L[ℝ] E) (P B X Y : E →L[ℝ] E) (k : ℕ) (C : E →L[ℝ] E) :=
  tau (B*C*insertions X Y (tiltGen R P C) k)

def fullDiff (R : Fin 4 → E →L[ℝ] E) (P B X Y : E →L[ℝ] E) (k : ℕ) :=
  (-8*(dR E)⁻¹) * ∑ i, ∑ j, localDiff R P B X Y k (crossGen (b i) (b j))

omit [FiniteDimensional ℝ E] in
theorem interchange_finset {T : Type} (s : Finset T) (f : I → I → T → ℝ) :
    ∑ i, ∑ j, ∑ r ∈ s, f i j r = ∑ r ∈ s, ∑ i, ∑ j, f i j r := by
  rw [sum_comm (f := fun r i => ∑ j, f i j r)]
  exact sum_congr rfl fun i _ => sum_comm

theorem fullDiff_eq (R : Fin 4 → E →L[ℝ] E) (P B X Y : E →L[ℝ] E) (k : ℕ) :
    fullDiff b R P B X Y k =
      ∑ i ∈ range (k+1), (skewSumTest b R P B ((Y*X)^i) (altWord X Y (k-i)) -
        skewSumTest b R P B (altWord X Y i) ((X*Y)^(k-i))) := by
  unfold fullDiff
  simp only [localDiff,insertions,Finset.mul_sum (range (k+1)),map_sum]
  rw [interchange_finset,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [insertTerm,mul_sub,map_sub,sum_sub_distrib,skewSumTest]

theorem fullDiff_bound (r : ∀ i, ‖R i‖ ≤ 1) (p : Shield Q R P ε)
    (y : ‖B‖ ≤ 1) (m : ‖X‖ ≤ 1) (d : ‖Y‖ ≤ 1) (k : ℕ) :
    |fullDiff b R P B X Y k - loopSum R B X Y k| ≤
      (k+1:ℝ) * (8*(2*ε+(dR E)⁻¹)) := by
  rw [fullDiff_eq,loopSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have aux {s t u v a : ℝ} (h : |s-t| ≤ 4*a) (g : |u-v| ≤ 4*a) :
      |(s-u)-(t-v)| ≤ 8*a := by
    rw [show s-u-(t-v) = s-t-(u-v) by ring]
    exact (abs_sub _ _).trans ((add_le_add h g).trans_eq (by ring))
  have e (i : ℕ) := aux
    (skewSumTest_bound b r p y (pow_small (mul_small d m) i) (alt_small m d (k-i)))
    (skewSumTest_bound b r p y (alt_small m d i) (pow_small (mul_small m d) (k-i)))
  simp only [loopTerm,sum_sub_distrib]
  exact (sum_le_sum fun i _ => e i).trans_eq (by simp [mul_add])

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Summing the weighted differentiation estimates over an orthonormal basis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

section
omit [FiniteDimensional ℝ E] [Fintype I]
theorem expect_sum (law : Law E) (s : Finset I) (f : I → Rot E → ℝ) :
    law.mean (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, law.mean (f i) := by
  rw [← expect_eq,show (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, f i by ext; simp,map_sum]
  rfl

theorem expect_scale (law : Law E) (a : ℝ) (f : Rot E → ℝ) :
    law.mean (fun U => a*f U) = a * law.mean f := by
  exact map_smul (expect law) a f

theorem expect_sub (law : Law E) (f g : Rot E → ℝ) :
    law.mean (fun U => f U-g U) = law.mean f - law.mean g := by
  exact map_sub (expect law) f g

theorem expect_le_abs (law : Law E) {f : Rot E → ℝ} (u : ∀ U, |f U| ≤ ε) :
    |law.mean f| ≤ ε := expect_bound law u
end

variable [Nontrivial E]

include b in
theorem expect_double (law : Law E) (f : I → I → Rot E → ℝ)
    (h : ∀ i j, |law.mean (f i j)| ≤ ε) :
    |law.mean (fun U => (-8*(dR E)⁻¹) * ∑ i, ∑ j, f i j U)| ≤ 8*dR E*ε := by
  rw [expect_scale,abs_mul,expect_sum]
  simp_rw [expect_sum]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h i j))) (abs_nonneg _)).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_pos (inv_pos.mpr dR_pos)]
  simp only [sum_const,card_univ,← finrank_eq_card_basis b.toBasis,nsmul_eq_mul]
  change 8*(dR E)⁻¹ * (dR E*(dR E*ε)) ≤ _
  exact (show 8*(dR E)⁻¹ * (dR E*(dR E*ε)) = 8*dR E*ε by
    field_simp [dR_pos.ne']).le

theorem expect_full (law : Law E) (R : Fin 4 → E →L[ℝ] E) (P B X Z : E →L[ℝ] E)
    (k : ℕ) (f : Rot E → ℝ)
    (v : ∀ i j, |law.mean (fun U => f U *
      localDiff R P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ ε) :
    |law.mean (fun U => f U * fullDiff b R P B X (spun Z U) k)| ≤ 8*dR E*ε := by
  have w := expect_double b law _ v
  simp only [fullDiff,mul_left_comm (f _) (-8*(dR E)⁻¹),mul_sum] at w ⊢
  exact w

theorem loop_weak (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => loopSum (units4 J K) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤ 8*dR E *
      ((tower t 480770)⁻¹ + (k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E)⁻¹) := by
  apply expect_full
  intro i j
  have c := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have r := cross_thin (b.orthonormal.1 i) (b.orthonormal.1 j)
  have v := p.tangent s (cross_skew _ _) c
  exact v.loop_average big dim a x z y (units4_bound s) (inv_nonneg.mpr (dR_nonneg E))
    (tiltGen_thin (units4_bound s) p.bound r) c (r.left y) small

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Sum the absolute trace insertions over all basis pairs before taking the worst case. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E] {c : ℝ}

theorem entry_row (p : 0 < c) (fit : c^2 ≤ dR E) (x : E) (u : ‖x‖ ≤ 1) :
    ∑ i, |⟪b i,x⟫| ≤ dR E/c := by
  have d := dR_pos (E := E)
  have a := sum_mul_sq_le_sq_mul_sq (univ : Finset I)
    (fun i => |⟪b i,x⟫|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,b.sum_sq_inner_right,one_pow,sum_const,
    card_univ,← finrank_eq_card_basis b.toBasis,nsmul_eq_mul] at a
  apply le_of_sq_le_sq _ (by positivity)
  refine a.trans ?_
  rw [div_pow,le_div_iff₀ (pow_pos p 2)]
  change ‖x‖^2*dR E*c^2 ≤ _
  have q : ‖x‖^2 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq (one_pow _)
  exact (mul_le_mul (mul_le_of_le_one_left d.le q) fit (sq_nonneg _) d.le).trans_eq (sq _).symm

theorem rank_mass (p : 0 < c) (fit : c^2 ≤ dR E) (y : ‖Y‖ ≤ 1) :
    ∑ i, ∑ j, |tau (Y * rankOne ℝ (b i) (b j))| ≤ dR E/c := by
  have d := dR_pos (E := E)
  simp only [mul_rank,tau_eq,realTr_rank,abs_mul,abs_of_pos (inv_pos.mpr d),← mul_sum]
  have row (i : I) (_ : i ∈ univ) := entry_row b p fit (Y (b i)) ((Y.le_opNorm (b i)).trans
    (by rw [b.orthonormal.1,mul_one]; exact y))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum row) (inv_nonneg.mpr d.le)).trans_eq ?_
  rw [sum_const,card_univ,← finrank_eq_card_basis b.toBasis,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ d.ne' _

theorem skew_mass (p : 0 < c) (fit : c^2 ≤ dR E) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    ∑ i, ∑ j, |tau (X*crossGen (b i) (b j)*Y)| ≤ dR E/c := by
  have a := rank_mass b p fit (mul_small y x)
  have u := a
  rw [sum_comm] at u
  have h (i j : I) : 2*|tau (X*crossGen (b i) (b j)*Y)| ≤
      |tau (Y*X*rankOne ℝ (b i) (b j))| + |tau (Y*X*rankOne ℝ (b j) (b i))| := by
    rw [tau_comm,← mul_assoc,crossGen,mul_smul_comm,mul_sub,map_smul,map_sub,
      smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),← mul_assoc]
    rw [show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    exact abs_sub _ _
  have l := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [← mul_sum,sum_add_distrib] at l
  linarith only [l,a,u]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Apply the product rule before estimating the sum over skew directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E]

theorem collect_double (law : Law E) (f : Rot E → ℝ)
    (g : I → I → Rot E → ℝ)
    (a : ∀ i j, |law.mean (fun U => g i j U + f U *
      localDiff R P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ ε)
    (cost : ∀ U, ∑ i, ∑ j, |g i j U| ≤ η) :
    |law.mean (fun U => f U * fullDiff b R P B X (spun Z U) k)| ≤
      8*dR E*ε + 8*(dR E)⁻¹*η := by
  have h := expect_double b law _ a
  have l : |law.mean (fun U => (-8*(dR E)⁻¹) * ∑ i, ∑ j, g i j U)| ≤ 8*(dR E)⁻¹*η := by
    apply expect_le_abs
    intro U
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_pos (inv_pos.mpr dR_pos)]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans (cost U)))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr (dR_nonneg E)))
  simp only [sum_add_distrib,mul_add,Law.mean_add,← mul_sum] at h
  have p := (abs_sub _ _).trans (add_le_add h l)
  rw [add_sub_cancel_left] at p
  simp only [fullDiff,mul_left_comm (f _) (-8*(dR E)⁻¹)] at p ⊢
  exact p

theorem skew_rule (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1)
    (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) (i j : I) :
    ∃ g : Rot E → ℝ, (∀ U, |g U| ≤ (k+1:ℝ)*(k+2)*16*(dR E)⁻¹ *
        |tau (B*crossGen (b i) (b j)*altWord X (spun Z U) k)|) ∧
      |law.mean (fun U => g U + loopSum (units4 J K) B X (spun Z U) k *
        localDiff (units4 J K) P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ (tower t 480770)⁻¹ := by
  have c := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have r := cross_thin (b.orthonormal.1 i) (b.orthonormal.1 j)
  have h := p.tangent s (cross_skew _ _) c
  obtain ⟨v,u,w⟩ := h.loop_weight (k := k) big dim x z y (units4_bound s)
    (inv_nonneg.mpr (dR_nonneg E)) (tiltGen_thin (units4_bound s) p.bound r) (by omega)
  refine ⟨fun U => v U * tau (B*crossGen (b i) (b j)*altWord X (spun Z U) k),?_,?_⟩
  · intro U
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (w U) (abs_nonneg _)
  exact (u.mul (h.trace big dim x z (mul_small y c) k) big).mean big a
    (h.admissible _) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Complete a square before bounding the Casimir error. This makes the exceptional rank enter quadratically after division by the dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {law : Law E}

theorem square_comparison {f g : Rot E → ℝ} {c η : ℝ}
    (u : ∀ U, |g U-f U| ≤ η) (a : |law.mean (fun U => f U*g U)| ≤ c) :
    law.mean (fun U => (f U)^2) ≤ 2*c + η^2 := by
  have h : law.mean (fun U => (f U)^2) ≤
      law.mean (fun U => f U*g U) + law.mean (fun U => f U*g U) + law.mean (fun _ => η^2) := by
    unfold Law.mean
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    simp only [smul_eq_mul,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (law.pos x hx)
    have e := pow_le_pow_left₀ (abs_nonneg _) (u x.2) 2
    rw [sq_abs] at e
    nlinarith only [e,sq_nonneg (g x.2)]
  rw [law.mean_const] at h
  linarith only [h,(abs_le.mp a).2]

def squareRank (r d : ℝ) : ℝ := 4*(r+1)^2*d⁻¹

theorem squareRank_nonneg {r d : ℝ} (h : 0 ≤ d) : 0 ≤ squareRank r d := by
  unfold squareRank
  positivity

theorem square_budget {d r δ : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hδ : δ ≤ d⁻¹*d⁻¹) (k : ℕ) :
    2*(8*d * (δ + (k+1:ℝ)*(k+2)*16*d⁻¹*d⁻¹)) +
      ((k+1:ℝ)*(8*(2*(4*r*d⁻¹)+d⁻¹)))^2 ≤
        1024*(k+1:ℝ)^2*(squareRank r d+1)*d⁻¹ := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hδ le_rfl) (by positivity : (0:ℝ) ≤ 8*d)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl) ?_
  unfold squareRank
  field_simp
  ring_nf
  gcongr <;> norm_num

theorem square_rank_fit {t i j s : ℕ} {d r : ℝ} (big : 6000001 ≤ t)
    (dim : power t i ≤ d) (rk : r ≤ power t j) (rp : 0 ≤ r) (room : j+j < s+i) :
    squareRank r d ≤ power t s := by
  have p := (power_pos big _).trans_le dim
  have h : r+1 ≤ 2*power t j := by linarith only [rk,power_one big j]
  rw [squareRank,← div_eq_mul_inv,div_le_iff₀ p]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left dim (power_pos big _).le)
  rw [power_mul]
  have u := power_gain big room (by norm_num : (16:ℝ) ≤ 6000001)
  rw [← power_mul] at u
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by convert u using 1; ring)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The residual has small mean square without an auxiliary concentration theorem. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

omit [FiniteDimensional ℝ E] in
theorem square_trick {f g : Rot E → ℝ} {c : ℝ} (v : ∀ U, |f U| ≤ ε)
    (u : ∀ U, |g U-f U| ≤ η) (a : |law.mean (fun U => f U*g U)| ≤ c) :
    law.mean (fun U => (f U)^2) ≤ c + ε*η := by
  have h : |law.mean (fun U => f U*g U-(f U)^2)| ≤ ε*η := by
    apply expect_le_abs
    intro U
    rw [sq,← mul_sub,abs_mul]
    exact mul_le_mul (v U) (u U) (abs_nonneg _) ((abs_nonneg _).trans (v U))
  rw [expect_sub] at h
  linarith only [abs_le.mp h,abs_le.mp a]

theorem trace_budget {d r δ : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hδ : δ ≤ d⁻¹*d⁻¹) (k : ℕ) :
    8*d * (δ + (k+1:ℝ)*(k+2)*16*d⁻¹*d⁻¹) +
      (k+1:ℝ)*8 * ((k+1:ℝ)*(8*(2*(4*r*d⁻¹)+d⁻¹))) ≤
        1024*(k+1:ℝ)^2*(r+1)*d⁻¹ := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hδ le_rfl) (by positivity : (0:ℝ) ≤ 8*d)) le_rfl) ?_
  field_simp
  ring_nf
  gcongr <;> norm_num

variable [Nontrivial E]

theorem stride_dimension (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001) :
    (tower t 480770)⁻¹ ≤ (dR E)⁻¹ * (dR E)⁻¹ := by
  rw [← sq,inv_pow]
  apply inv_anti₀ (pow_pos dR_pos _)
  exact (pow_le_pow_left₀ (dR_nonneg E) (strong_dim big dim 4 (by decide)) 2).trans
    (tower_raise big (by decide) (by omega))

theorem trace_residual_square (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) :
    law.mean (fun U => (loopSum (units4 J K) B X (spun Z U) k)^2) ≤
      1024*(k+1:ℝ)^2*(squareRank (dR Q) (dR E)+1)*(dR E)⁻¹ := by
  obtain ⟨P,h⟩ := shield Q (units4 J K)
  let c := stdOrthonormalBasis ℝ E
  have l := loop_weak c big dim a s h x z y small
  have b := square_comparison
    (fun U => fullDiff_bound c (units4_bound s) h y x (spun_small z U) k) l
  exact b.trans (square_budget dR_pos (dR_nonneg _) (stride_dimension big dim) k)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Gain a square-root dimension in the weighted derivative term by summing the trace insertions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E] {c : ℝ}

theorem loop_collected (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 0 < c) (fit : c^2 ≤ dR E) :
    |law.mean (fun U => loopSum (units4 J K) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E*(tower t 480770)⁻¹ + 8*(dR E)⁻¹*((k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E/c)) := by
  choose g h e using skew_rule b big dim a s p x z y small
  refine collect_double b law _ g e ?_
  intro U
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j U).trans ?_
  simp only [← mul_sum]
  have dp := dR_pos (E := E)
  exact mul_le_mul_of_nonneg_left (skew_mass b cp fit y (alt_small x (spun_small z U) k))
    (by positivity)

theorem collected_budget {d r δ : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (cp : 0 < c)
    (hδ : δ ≤ d⁻¹*d⁻¹*c⁻¹) (k : ℕ) :
    2*(8*d*δ + 8*d⁻¹*((k+1:ℝ)*(k+2)*16*d⁻¹*(d/c))) +
      ((k+1:ℝ)*(8*(2*(4*r*d⁻¹)+d⁻¹)))^2 ≤
        1024*(k+1:ℝ)^2*(squareRank r d+c⁻¹)*d⁻¹ := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 8*d)) le_rfl)
      (by norm_num : (0:ℝ) ≤ 2)) le_rfl) ?_
  unfold squareRank
  field_simp
  ring_nf
  gcongr <;> norm_num

theorem collected_stride (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (cp : 0 < c) (fit : c ≤ dR E) :
    (tower t 480770)⁻¹ ≤ (dR E)⁻¹ * (dR E)⁻¹ * c⁻¹ := by
  rw [← mul_inv,← mul_inv]
  apply inv_anti₀ (by have := dR_pos (E := E); positivity)
  have d := strong_dim big dim 4 (by decide)
  refine le_trans ?_ (tower_raise big (by decide : 4 < 480770) (by omega : 3 ≤ t))
  rw [show 3 = 2+1 by decide,pow_succ,sq]
  have e := dR_pos (E := E)
  exact mul_le_mul (mul_le_mul d d e.le (e.le.trans d)) (fit.trans d) cp.le
    (mul_nonneg (e.le.trans d) (e.le.trans d))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Bound the loop error by the sum of a rank contribution and a term saving a factor c. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E] {c : ℝ}

theorem sharp_loop_square (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c^2 ≤ dR E) :
    law.mean (fun U => (loopSum (units4 J K) B X (spun Z U) k)^2) ≤
      1024*(k+1:ℝ)^2*(squareRank (dR Q) (dR E)+c⁻¹)*(dR E)⁻¹ := by
  obtain ⟨P,h⟩ := shield Q (units4 J K)
  let e := stdOrthonormalBasis ℝ E
  have q := zero_lt_one.trans_le cp
  have l := loop_collected e big dim a s h x z y small q fit
  have u := square_comparison
    (fun U => fullDiff_bound e (units4_bound s) h y x (spun_small z U) k) l
  have g := (le_self_pow₀ cp (by decide : 2 ≠ 0)).trans fit
  exact u.trans (collected_budget dR_pos (dR_nonneg _) q (collected_stride big dim q g) k)

theorem rank_discount {i j s : ℕ} {d r : ℝ} (big : 6000001 ≤ t)
    (dim : power t i ≤ d) (rk : r ≤ power t j) (rp : 0 ≤ r) (room : j+j+s < i) :
    squareRank r d ≤ (power t s)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  have h : r+1 ≤ 2*power t j := by linarith only [rk,power_one big j]
  rw [squareRank,← div_eq_mul_inv,← one_div,div_le_div_iff₀ p (power_pos big _),one_mul]
  have u := power_gain big room (by norm_num : (16:ℝ) ≤ 6000001)
  rw [← power_mul,← power_mul] at u
  refine le_trans ?_ (u.trans dim)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 2) (by norm_num : (0:ℝ) ≤ 4))
      (power_pos big s).le).trans_eq ?_
  ring

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The corresponding first moment keeps the full rank saving, including at order zero. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable [Nontrivial E]

theorem loop_unweighted (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 5*k+4 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E * (tower t 480770)⁻¹ := by
  apply expect_double b law (fun i j U =>
    localDiff (units4 J K) P B X (spun Z U) k (crossGen (b i) (b j)))
  intro i j
  have c := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have v := p.tangent s (cross_skew _ _) c
  exact (v.trace big dim x z (mul_small y c) k).mean big a (v.admissible _) small

theorem first_cost {d r δ : ℝ} (hd : 0 < d) (hδ : δ ≤ d⁻¹*d⁻¹) (k : ℕ) :
    8*d*δ + (k+1:ℝ) * (8*(2*(4*r*d⁻¹)+d⁻¹)) ≤ 64*(k+1:ℝ)*(r+1)*d⁻¹ := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    hδ (by positivity : (0:ℝ) ≤ 8*d)) le_rfl) ?_
  field_simp
  ring_nf
  gcongr <;> norm_num

theorem trace_residual_mean (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 5*k+4 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => loopSum (units4 J K) B X (spun Z U) k)| ≤
      64*(k+1:ℝ)*(dR Q+1)*(dR E)⁻¹ := by
  obtain ⟨P,h⟩ := shield Q (units4 J K)
  let c := stdOrthonormalBasis ℝ E
  have l := loop_unweighted c big dim a s h x z y small
  have w := expect_le_abs law
    (fun U => fullDiff_bound c (units4_bound s) h y x (spun_small z U) k)
  rw [expect_sub] at w
  have aux {a b r q : ℝ} (e : |a| ≤ r) (f : |a-b| ≤ q) : |b| ≤ r+q := by
    simpa only [sub_sub_cancel] using (abs_sub a (a-b)).trans (add_le_add e f)
  exact (aux l w).trans (first_cost dR_pos (stride_dimension big dim) k)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The law almost sends any symmetric contraction to its normalized trace when tested against another contraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

theorem scalar_skew (s : J = 0 ∨ Imaginary J) : adjoint J = -J := by
  rcases s with rfl|s
  · simp
  exact s.skew

theorem unit_skew (s : ScalarList J K) (i : Fin 4) (hi : i ≠ 0) :
    adjoint (units4 J K i) = -units4 J K i := by
  obtain ⟨j,k,a⟩ := scalar_cases s
  fin_cases i
  · exact (hi rfl).elim
  · exact scalar_skew j
  · exact scalar_skew k
  change adjoint (J*K) = -(J*K)
  rw [transpose_mul,scalar_skew j,scalar_skew k,neg_mul_neg,a]

theorem tau_skew_symm (a : adjoint S = -S) (p : adjoint Y = Y) :
    tau (adjoint S*Y) = 0 := by
  have e := tau_adj (adjoint S*Y)
  rw [transpose_mul,adjoint_adjoint,p,tau_comm,a,neg_mul,map_neg] at e
  rw [a,neg_mul,map_neg]
  linarith

theorem tau_skew (a : adjoint S = -S) : tau (adjoint S) = 0 := by
  simpa only [mul_one] using tau_skew_symm a (adj_id (E := E))

theorem spun_symm (h : adjoint Z = Z) (U : Rot E) : adjoint (spun Z U) = spun Z U := by
  rw [spun,transpose_mul,transpose_mul,adjoint_adjoint,h,mul_assoc]

theorem spun_tau (Z : E →L[ℝ] E) (U : Rot E) : tau (spun Z U) = tau Z := by
  rw [spun,tau_comm,← mul_assoc,counit,← map_mul]
  change tau (op (U⁻¹*U)*Z) = _
  rw [inv_mul_cancel,map_one,one_mul]

variable [Nontrivial E]

theorem loop_zero (s : ScalarList J K) (p : adjoint Y = Y) (B X : E →L[ℝ] E) :
    loopSum (units4 J K) B X Y 0 = tau (B*Y) - tau Y * tau B := by
  rw [loopSum,sum_range_one,sum_eq_single (0:Fin 4)]
  · change loopTerm 1 B X Y 0 0 = _
    simp [loopTerm,adj_id,alt_zero,tau_one]
  · intro i _ hi
    simp only [loopTerm,tsub_zero,pow_zero,alt_zero,mul_one,
      tau_skew (unit_skew s i hi),tau_skew_symm (unit_skew s i hi) p,
      zero_mul,sub_self]
  simp

theorem symmetric_average (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (z : ‖Z‖ ≤ 1)
    (p : adjoint Z = Z) (b : ‖B‖ ≤ 1) :
    |law.mean (fun U => tau (B*spun Z U)) - tau B * tau Z| ≤ 64*(dR Q+1)*(dR E)⁻¹ := by
  have h : 5*0+4 ≤ momentOrder t (finrank ℝ E) :=
    (by decide : 5*0+4 ≤ 6000001).trans (big.trans ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
  have v := trace_residual_mean big dim a s b z b h
  simp_rw [loop_zero s (spun_symm p _),spun_tau] at v
  rw [expect_sub,Law.mean_const,mul_comm (tau Z)] at v
  simpa only [Nat.cast_zero,zero_add,mul_one] using v

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
