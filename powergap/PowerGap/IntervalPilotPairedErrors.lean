/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotSkewExpect
public import PowerGap.PilotPrelude
public import PowerGap.WeightedRows

/-! Sum the absolute trace insertions over all basis pairs before taking the worst case. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1200000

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Apply the product rule before estimating the sum over skew directions. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1500000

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

theorem skew_rule (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1)
    (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) (i j : I) :
    ∃ g : Rot E → ℝ, (∀ U, |g U| ≤ (k+1:ℝ)*(k+2)*16*(dR E)⁻¹ *
        |tau (B*crossGen (b i) (b j)*altWord X (spun Z U) k)|) ∧
      |law.mean (fun U => g U + loopSum (units4 J K) B X (spun Z U) k *
        localDiff (units4 J K) P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ (tower t 20570)⁻¹ := by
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Complete a square before bounding the Casimir error. This makes the exceptional rank enter quadratically after division by the dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The residual has small mean square without an auxiliary concentration theorem. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1500000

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

theorem stride_dimension (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001) :
    (tower t 20570)⁻¹ ≤ (dR E)⁻¹ * (dR E)⁻¹ := by
  rw [← sq,inv_pow]
  apply inv_anti₀ (pow_pos dR_pos _)
  exact (pow_le_pow_left₀ (dR_nonneg E) (projected_dim big dim 4 (by decide)) 2).trans
    (tower_raise big (by decide) (by omega))

theorem trace_residual_square (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Gain a square-root dimension in the weighted derivative term by summing the trace insertions. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1500000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E] {c : ℝ}

theorem loop_collected (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 0 < c) (fit : c^2 ≤ dR E) :
    |law.mean (fun U => loopSum (units4 J K) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E*(tower t 20570)⁻¹ + 8*(dR E)⁻¹*((k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E/c)) := by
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

theorem collected_stride (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (cp : 0 < c) (fit : c ≤ dR E) :
    (tower t 20570)⁻¹ ≤ (dR E)⁻¹ * (dR E)⁻¹ * c⁻¹ := by
  rw [← mul_inv,← mul_inv]
  apply inv_anti₀ (by have := dR_pos (E := E); positivity)
  have d := projected_dim big dim 4 (by decide)
  refine le_trans ?_ (tower_raise big (by decide : 4 < 20570) (by omega : 3 ≤ t))
  rw [show 3 = 2+1 by decide,pow_succ,sq]
  have e := dR_pos (E := E)
  exact mul_le_mul (mul_le_mul d d e.le (e.le.trans d)) (fit.trans d) cp.le
    (mul_nonneg (e.le.trans d) (e.le.trans d))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bound the loop error by the sum of a rank contribution and a term saving a factor c. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1500000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E] {c : ℝ}

theorem sharp_loop_square (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The corresponding first moment keeps the full rank saving, including at order zero. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1500000

variable [Nontrivial E]

theorem loop_unweighted (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 5*k+4 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E * (tower t 20570)⁻¹ := by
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

theorem trace_residual_mean (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The law almost sends any symmetric contraction to its normalized trace when tested against another contraction. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1500000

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

theorem symmetric_average (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One support point with simultaneous control of the residuals in both orientations. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1500000

variable {U : Rot E} {m L : ℕ}

def coordinateError (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E)
    (m : ℕ) (i : Fin 4) (k : ℕ) : ℝ :=
  loopSum R (adjoint (R i)*X^(m+1)) X (spun Z U) k

def sumErrors (L : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :=
  ∑ m ∈ range (L+1), rowWeight m * ∑ i, ∑ k ∈ range L, (coordinateError R X Z U m i k)^2

theorem sumErrors_nonneg (L : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :
    0 ≤ sumErrors L R X Z U :=
  sum_nonneg fun m _ => mul_nonneg (rowWeight_pos m).le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem atom_witness {f : Rot E → ℝ} (h : law.mean f ≤ ε) :
    ∃ x ∈ law.atoms, f x.2 ≤ ε := by
  have ne : law.atoms.Nonempty := by
    by_contra! e
    have u := law.total
    simp [e] at u
  obtain ⟨x,a,b⟩ := exists_min_image law.atoms (fun y => f y.2) ne
  refine ⟨x,a,le_trans ?_ h⟩
  conv_lhs => rw [← law.mean_const (f x.2)]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (b y hy) (law.pos y hy)

variable [Nontrivial E]

theorem error_expectation (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E)) :
    law.mean (sumErrors L (units4 J K) X Z) ≤
      2*(4*(L*(1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+1)*(dR E)⁻¹))) := by
  have aux (m : ℕ) (i : Fin 4) (k : ℕ) (u : k ∈ range L) :
      law.mean (fun U => (coordinateError (units4 J K) X Z U m i k)^2) ≤
        1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+1)*(dR E)⁻¹ := by
    have l := mem_range.mp u
    have r := mul_small ((adjoint.norm_map _).le.trans (units4_bound s i)) (pow_small x (m+1))
    refine (trace_residual_square (k := k) big dim a s x z r (by omega)).trans ?_
    have h := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have b := dR_nonneg E
    gcongr
    exact_mod_cast l
  unfold sumErrors
  simp_rw [expect_sum,weighted_mean,expect_sum]
  apply rowWeight_bound
  · have := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have := dR_nonneg E
    positivity
  intro m
  refine (sum_le_sum fun i _ =>
    sum_le_sum fun k hk => aux m i k hk).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]

theorem sample_errors (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E)) :
    ∃ u ∈ law.atoms,
      sumErrors L (units4 J K) X Z u.2 + sumErrors L (units4 J K) Z X u.2⁻¹ ≤
        2*(2*(4*(L*(1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+1)*(dR E)⁻¹)))) := by
  apply atom_witness (f := fun U => sumErrors L (units4 J K) X Z U +
    sumErrors L (units4 J K) Z X U⁻¹)
  rw [Law.mean_add,rev,two_mul]
  exact add_le_add (error_expectation big dim a s x z small)
    (error_expectation big dim a s z x small)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Apply the collective bound to the weighted variance and allow a saving in each precision budget. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1500000

variable {U : Rot E} {m L : ℕ}

theorem discounted_cost (big : 6000001 ≤ t)
    {i s h l : ℕ} {d r : ℝ} (hi : power t i ≤ d) (lo : r ≤ (power t l)⁻¹)
    (room : h*4+s*2 < i+l) :
    ((power t s)^2*power t h) * (2*(2*(4*(power t h*(1024*power t h^2*
      (r+(power t l)⁻¹)*d⁻¹))))) ≤ 1/2 := by
  have p := (power_pos big _).trans_le hi
  have lp := power_pos big l
  have u : (r+(power t l)⁻¹)*power t l ≤ 2 := by
    rw [add_mul,inv_mul_cancel₀ lp.ne']
    have e := mul_le_mul_of_nonneg_right lo lp.le
    rw [inv_mul_cancel₀ lp.ne'] at e
    linarith only [e]
  have hp := power_pos big h
  have sp := power_pos big s
  have a : (power t h)^4 = power t (h*4) := by simp only [power,Nat.cast_pow,pow_mul]
  have b : (power t s)^2 = power t (s*2) := by simp only [power,Nat.cast_pow,pow_mul]
  have w := power_gain big room (by norm_num : (65536:ℝ) ≤ 6000001)
  rw [← power_mul,← a,← b,← power_mul] at w
  apply le_of_mul_le_mul_right _ p
  simp only [mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  apply le_of_mul_le_mul_right _ lp
  linarith only [w,mul_le_mul_of_nonneg_right hi lp.le,mul_le_mul_of_nonneg_left u
    (show 0 ≤ 32768*(power t h)^4*(power t s)^2 by positivity)]

variable [Nontrivial E]

theorem fast_expectation {c : ℝ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c^2 ≤ dR E) :
    law.mean (sumErrors L (units4 J K) X Z) ≤
      2*(4*(L*(1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+c⁻¹)*(dR E)⁻¹))) := by
  have cp' := zero_lt_one.trans_le cp
  have aux (m : ℕ) (i : Fin 4) (k : ℕ) (u : k ∈ range L) :
      law.mean (fun U => (coordinateError (units4 J K) X Z U m i k)^2) ≤
        1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+c⁻¹)*(dR E)⁻¹ := by
    have l := mem_range.mp u
    have r := mul_small ((adjoint.norm_map _).le.trans (units4_bound s i)) (pow_small x (m+1))
    refine (sharp_loop_square (k := k) big dim a s x z r (by omega) cp fit).trans ?_
    have h := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have b := dR_nonneg E
    gcongr
    exact_mod_cast l
  unfold sumErrors
  simp_rw [expect_sum,weighted_mean,expect_sum]
  apply rowWeight_bound
  · have := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have := dR_nonneg E
    positivity
  intro m
  refine (sum_le_sum fun i _ =>
    sum_le_sum fun k hk => aux m i k hk).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The aggregate error up to the adaptive degree and the first moment get separate precision budgets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t : ℕ} {d r : ℝ}

theorem test_orders (big : 6000001 ≤ t) (d : ℕ) :
    10*t^(powerLength t d+6) + 17 ≤ momentOrder t d := by
  have p : 1 ≤ t^(powerLength t d+6) := Nat.one_le_pow _ _ (by omega)
  have e : 27*t^(powerLength t d+6) ≤ t^(powerLength t d+6+1) := by
    rw [pow_succ' t (powerLength t d+6)]
    exact Nat.mul_le_mul_right _ (by omega)
  exact le_trans (by omega : 10*t^(powerLength t d+6) + 17 ≤ 27*t^(powerLength t d+6))
    (e.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem square_loss {l : ℝ} :
    2*(2*(4*(l*(1024*l^2*(r+1)*d⁻¹)))) * l ≤
      16384*l^4*(r+1)*d⁻¹ := by
  exact le_of_eq (by ring)

theorem moment_sample_cost (big : 6000001 ≤ t)
    {i s h : ℕ} {d r : ℝ} (hi : power t i ≤ d) (lo : r ≤ power t 0)
    (room : h*4+s*2 < i) :
    ((power t s)^2*power t h) * (2*(2*(4*(power t h*(1024*power t h^2*(r+1)*d⁻¹))))) ≤
      1/2 := by
  have p := (power_pos big _).trans_le hi
  have u : r+1 ≤ 2 := by
    simp only [power,pow_zero,Nat.cast_one] at lo
    linarith only [lo]
  have hp := power_pos big h
  have sp := power_pos big s
  have a : (power t h)^4 = power t (h*4) := by simp only [power,Nat.cast_pow,pow_mul]
  have b : (power t s)^2 = power t (s*2) := by simp only [power,Nat.cast_pow,pow_mul]
  have w := power_gain big room (by norm_num : (65536:ℝ) ≤ 6000001)
  rw [← power_mul,← a,← b] at w
  apply le_of_mul_le_mul_right _ p
  simp only [mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  linarith only [w,hi,mul_le_mul_of_nonneg_left u
    (show 0 ≤ 32768*(power t h)^4*(power t s)^2 by positivity)]

theorem read_price (big : 6000001 ≤ t) {u : ℝ} {s L : ℕ}
    (h : ((power t s)^2*(L:ℝ))*u ≤ 1) :
    u*(L:ℝ) ≤ ((power t s)⁻¹)^2 := by
  rw [inv_pow,← one_div,le_div_iff₀ (pow_pos (power_pos big _) 2)]
  exact le_trans (le_of_eq (by ring)) h

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control both orientations at each scale and select the same word at two scales. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1500000

variable {U : Rot E} {m L : ℕ}

def bothErrors (L : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :=
  sumErrors L R X Z U + sumErrors L R Z X U⁻¹

def scaledErrors (t h s : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :=
  ((power t s)^2*power t h)*bothErrors (t^h) R X Z U

theorem scaledErrors_nonneg (big : 6000001 ≤ t) (h s : ℕ) :
    0 ≤ scaledErrors t h s R X Z U :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (power_pos big _).le)
    (add_nonneg (sumErrors_nonneg _ _ _ _ _) (sumErrors_nonneg _ _ _ _ _))

variable [Nontrivial E]

theorem scaledErrors_mean {i h l u : ℕ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*t^h+17 ≤ momentOrder t (finrank ℝ E))
    (hi : power t i ≤ dR E) (fit : (power t u)^2 ≤ dR E)
    (lo : squareRank (dR Q) (dR E) ≤ (power t u)⁻¹)
    (room : h*4+l*2 < i+u) :
    law.mean (scaledErrors t h l (units4 J K) X Z) ≤ 1/2 := by
  unfold scaledErrors
  rw [weighted_mean]
  refine le_trans ?_ (discounted_cost big hi lo room)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (power_pos big _).le)
  unfold bothErrors
  rw [Law.mean_add,rev,two_mul]
  exact add_le_add (fast_expectation big dim a s x z small (power_one big _) fit)
    (fast_expectation big dim a s z x small (power_one big _) fit)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem one_atom_pair {f g : Rot E → ℝ}
    (u : ∀ x, 0 ≤ f x) (v : ∀ x, 0 ≤ g x)
    (hf : law.mean f ≤ 1/2) (hg : law.mean g ≤ 1/2) :
    ∃ a ∈ law.atoms, f a.2 ≤ 1 ∧ g a.2 ≤ 1 := by
  have z := add_le_add hf hg
  rw [← Law.mean_add] at z
  obtain ⟨a,b,h⟩ := atom_witness z
  exact ⟨a,b,by linarith only [h,v a.2],by linarith only [h,u a.2]⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
