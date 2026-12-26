/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ThinPilotWeightedDerivative

/-! Differentiable weights built from normalized traces. The cost of one insertion is measured by its trace against contractions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

variable {ε η : ℝ}

section
omit [FiniteDimensional ℝ E]
theorem Weight.mul (p : Weight V t m C u) (q : Weight V t n D v) (big : 6000001 ≤ t)
    (a : ∀ U, |u U| ≤ 1) (b : ∀ U, |v U| ≤ 1) :
    Weight V t (m+n+1) (C+D) (fun U => u U*v U) := by
  obtain ⟨w,h,c⟩ := p
  obtain ⟨z,k,d⟩ := q
  refine ⟨_,h.mul k big,fun U => (abs_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b _)).trans (c _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (a _)).trans (d _)

theorem Weight.sub (p : Weight V t m C u) (q : Weight V t m D v) (big : 6000001 ≤ t) :
    Weight V t (m+1) (C+D) (fun U => u U-v U) := by
  obtain ⟨w,h,c⟩ := p
  obtain ⟨z,k,d⟩ := q
  exact ⟨_,h.sub k big,fun U => (abs_sub _ _).trans (add_le_add (c _) (d _))⟩

theorem weight_sum {I : Type} (a : Finset I) {x : I → Rot E → ℝ}
    (p : ∀ i ∈ a, Weight V t m C (x i)) (c : (a.card:ℝ) ≤ tower t 4) :
    Weight V t (m+1) (a.card*C) (fun U => ∑ i ∈ a, x i U) := by
  choose! w h b using p
  refine ⟨_,real_word_sum a h c,fun U => (abs_sum_le_sum_abs _ _).trans ?_⟩
  exact (sum_le_sum fun i hi => b i hi U).trans_eq (by simp)
end

variable [Nontrivial E]

theorem Tangent.power_right (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^900001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (e : 0 ≤ ε) (l : SmallTracePairing H ε) (k : ℕ) :
    Weight (h.cayley (stride t)) t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*(X*Sketch.spun Z U)^k)) := by
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (weight_const ((tau_bound _).trans b)).weaken (by omega) (by positivity)
  | succ k =>
    simp_rw [← alt_power,← mul_assoc B X]
    exact (h.weight big dim x z (mul_small b x) l k).weaken (by omega)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem tau_reverse_succ (B X Y : E →L[ℝ] E) (k : ℕ) :
    tau (B*(Y*X)^(k+1)) = tau (X*B*altWord X Y k) := by
  rw [pow_succ,← mul_assoc,← mul_assoc,tau_comm _ X,alt_reverse]
  simp only [mul_assoc]

theorem Tangent.power_left (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^900001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (e : 0 ≤ ε) (l : SmallTracePairing H ε) (k : ℕ) :
    Weight (h.cayley (stride t)) t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*(Sketch.spun Z U*X)^k)) := by
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (weight_const ((tau_bound _).trans b)).weaken (by omega) (by positivity)
  | succ k =>
    simp_rw [tau_reverse_succ]
    exact (h.weight big dim x z (mul_small x b) l k).weaken (by omega)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! The trace recurrence as a weight in its own differentiation identity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

variable {ε η : ℝ}

variable {S : E →L[ℝ] E} {R : Fin 4 → E →L[ℝ] E}

def loopTerm (S B X Y : E →L[ℝ] E) (i j : ℕ) : ℝ :=
  tau (adjoint S * (Y*X)^i) * tau (B*S*altWord X Y j) -
  tau (adjoint S * altWord X Y i) * tau (B*S*(X*Y)^j)

def loopSum (R : Fin 4 → E →L[ℝ] E) (B X Y : E →L[ℝ] E) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), ∑ r, loopTerm (R r) B X Y i (k-i)

theorem trace_small (b : ‖B‖ ≤ 1) (x : ‖X‖ ≤ 1) : |tau (B*X)| ≤ 1 :=
  (tau_bound _).trans (mul_small b x)

theorem loopTerm_bound (s : ‖S‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (i j : ℕ) : |loopTerm S B X Y i j| ≤ 2 := by
  have a := (adjoint.norm_map _).le.trans s
  have c := mul_small b s
  have aux {u v : ℝ} (p : |u| ≤ 1) (q : |v| ≤ 1) : |u*v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) q).trans p
  refine (abs_sub _ _).trans ((add_le_add
    (aux (trace_small a (pow_small (mul_small y x) i)) (trace_small c (alt_small x y j)))
    (aux (trace_small a (alt_small x y i)) (trace_small c (pow_small (mul_small x y) j)))).trans ?_)
  norm_num

theorem loopSum_bound (r : ∀ i, ‖R i‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (k : ℕ) :
    |loopSum R B X Y k| ≤ (k+1:ℝ) * 8 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      loopTerm_bound (r j) b x y i (k-i))).trans_eq ?_)
  norm_num

variable [Nontrivial E]

theorem Tangent.loop_term (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^900001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (s : ‖S‖ ≤ 1) (e : 0 ≤ ε) (l : SmallTracePairing H ε) (i j : ℕ) :
    Weight (h.cayley (stride t)) t (5*(i+j)+10) ((i+j+2:ℝ)*(4*ε))
      (fun U => loopTerm S B X (Sketch.spun Z U) i j) := by
  have a := (adjoint.norm_map _).le.trans s
  have c := mul_small b s
  have p := (h.power_left big dim x z a e l i).mul (h.weight big dim x z c l j) big
    (fun U => trace_small a (pow_small (mul_small (spun_small z U) x) i))
    (fun U => trace_small c (alt_small x (spun_small z U) j))
  have q := (h.weight big dim x z a l i).mul (h.power_right big dim x z c e l j) big
    (fun U => trace_small a (alt_small x (spun_small z U) i))
    (fun U => trace_small c (pow_small (mul_small x (spun_small z U)) j))
  exact (p.sub q big).weaken (by omega) (le_of_eq (by ring))

theorem Tangent.loop_weight (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^900001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (r : ∀ i, ‖R i‖ ≤ 1) (e : 0 ≤ ε) (l : SmallTracePairing H ε) (small : k+1 ≤ momentOrder t (finrank ℝ E)) :
    Weight (h.cayley (stride t)) t (5*k+12) ((k+1:ℝ)*(k+2)*16*ε)
      (fun U => loopSum R B X (Sketch.spun Z U) k) := by
  have d : (↑(range (k+1)).card:ℝ) ≤ tower t 4 := by
    rw [card_range]
    exact adjusted_dim big ((small.trans (moment_order_le big _)).trans (Nat.pow_le_pow_right (by omega) (by decide))) _ (by decide)
  have c : (↑(univ : Finset (Fin 4)).card:ℝ) ≤ tower t 4 := by
    simpa using four_cost big
  have p (i : ℕ) (hi : i ∈ range (k+1)) (j : Fin 4) (_ : j ∈ (univ : Finset (Fin 4))) :
      Weight (h.cayley (stride t)) t (5*k+10) ((k+2:ℝ)*(4*ε))
        (fun U => loopTerm (R j) B X (Sketch.spun Z U) i (k-i)) := by
    have u : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have a := h.loop_term big dim x z b (r j) e l i (k-i)
    rw [Nat.add_sub_of_le u,Nat.cast_sub u,add_sub_cancel] at a
    exact a
  have w := weight_sum (range (k+1)) (fun i hi => weight_sum univ (p i hi) c) d
  exact w.weaken le_rfl (le_of_eq (by simp only [card_range,card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; ring))

theorem Tangent.loop_average (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^900001) (a : MomentLaw law t Q J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (r : ∀ i, ‖R i‖ ≤ 1) (e : 0 ≤ ε) (l : SmallTracePairing H ε)
    (s : ‖S‖ ≤ 1) (w : SmallTracePairing (B*S) η) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => loopSum R B X (Sketch.spun Z U) k *
      tau (B*S*insertions X (Sketch.spun Z U) H k))| ≤
        (tower t 30370)⁻¹ + (k+1:ℝ)*(k+2)*16*ε*η :=
  h.weighted big dim a x z (mul_small b s) w k
    (h.loop_weight big dim x z b r e l (by omega)) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Real matrix units and contractive skew generators. Both trace estimates retain the reciprocal of dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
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

theorem SmallTracePairing.left (h : SmallTracePairing H ε) (x : ‖X‖ ≤ 1) : SmallTracePairing (X*H) ε := by
  intro D d
  rw [← mul_assoc]
  exact h _ (mul_small d x)

theorem SmallTracePairing.right (h : SmallTracePairing H ε) (x : ‖X‖ ≤ 1) : SmallTracePairing (H*X) ε := by
  intro D d
  rw [← mul_assoc]
  exact h.sandwich d x

theorem SmallTracePairing.sub (h : SmallTracePairing H ε) (x : SmallTracePairing X η) : SmallTracePairing (H-X) (ε+η) := by
  intro D d
  rw [mul_sub,map_sub]
  exact (abs_sub _ _).trans (add_le_add (h _ d) (x _ d))

theorem SmallTracePairing.scale (h : SmallTracePairing H ε) (s : ℝ) : SmallTracePairing (s • H) (|s| * ε) := by
  intro D d
  rw [mul_smul_comm,map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ d) (abs_nonneg _)

omit [Fintype I] in
theorem SmallTracePairing.sum (u : Finset I) (T : I → E →L[ℝ] E) (p : ∀ i ∈ u, SmallTracePairing (T i) ε) :
    SmallTracePairing (∑ i ∈ u, T i) (u.card*ε) := by
  intro D d
  rw [mul_sum,map_sum]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => p i hi D d).trans_eq (by simp))

theorem mul_rank (M : E →L[ℝ] E) (x y : E) :
    M*rankOne ℝ x y = rankOne ℝ (M x) y := by
  ext z
  change M (rankOne ℝ x y z) = _
  rw [rankOne_apply,map_smul,rankOne_apply]

theorem rank_sandwich (x y z w : E) (M : E →L[ℝ] E) :
    rankOne ℝ x y * M * rankOne ℝ z w = ⟪y,M z⟫ • rankOne ℝ x w := by
  rw [mul_rank]
  change rankOne ℝ (rankOne ℝ x y (M z)) w = _
  rw [rankOne_apply,map_smul,smul_apply]

def crossGen (x y : E) := (1/2:ℝ) • (rankOne ℝ x y - rankOne ℝ y x)

theorem cross_bound {x y : E} (a : ‖x‖ = 1) (c : ‖y‖ = 1) :
    ‖crossGen x y‖ ≤ 1 := by
  rw [crossGen,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_rankOne,norm_rankOne,a,c]
  norm_num

variable [FiniteDimensional ℝ E]

theorem rank_thin {x y : E} (a : ‖x‖ ≤ 1) (c : ‖y‖ ≤ 1) :
    SmallTracePairing (rankOne ℝ x y) (dR E)⁻¹ := by
  intro D d
  rw [mul_rank,tau_eq,realTr_rank,abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E))]
  apply mul_le_of_le_one_right (inv_nonneg.mpr (dR_nonneg E))
  rw [real_inner_comm]
  exact (inner_estimate _ c).trans ((D.le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) a).trans d))

theorem cross_thin {x y : E} (a : ‖x‖ = 1) (c : ‖y‖ = 1) :
    SmallTracePairing (crossGen x y) (dR E)⁻¹ := by
  have h := ((rank_thin a.le c.le).sub (rank_thin c.le a.le)).scale (1/2)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),show (1/2:ℝ)*((dR E)⁻¹+(dR E)⁻¹) =
    (dR E)⁻¹ by ring] at h
  exact h

theorem cross_skew (x y : E) : adjoint (crossGen x y) = -crossGen x y := by
  simp only [crossGen,map_smulₛₗ,map_sub,adjoint_rankOne]
  simp [← smul_neg,neg_sub]

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Exact summation of conjugation by all the coordinate skew generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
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

theorem expand_basis (x : E) : ∑ i, ⟪b i,x⟫ • b i = x := by
  simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x

theorem units_id : ∑ i, rankOne ℝ (b i) (b i) = 1 := by
  ext x
  simp only [sum_apply,rankOne_apply,expand_basis]
  rfl

theorem trace_units (M : E →L[ℝ] E) :
    ∑ i, ∑ j, rankOne ℝ (b i) (b j) * M * rankOne ℝ (b j) (b i) =
      realTr M • (1 : E →L[ℝ] E) := by
  have h : ∑ j, ⟪b j,M (b j)⟫ = realTr M :=
    (sum_congr rfl (fun j _ => real_inner_comm _ _)).trans (realTr_basis b M).symm
  simp only [rank_sandwich,← sum_smul,h,← Finset.smul_sum,units_id]

variable [FiniteDimensional ℝ E]

theorem transpose_units (M : E →L[ℝ] E) :
    ∑ i, ∑ j, rankOne ℝ (b i) (b j) * M * rankOne ℝ (b i) (b j) = adjoint M := by
  ext x
  have a (i : I) :
      ∑ j, ⟪b j,M (b i)⟫ * ⟪b j,x⟫ = ⟪b i,adjoint M x⟫ := by
    simp_rw [real_inner_comm (M (b i)),b.sum_inner_mul_inner,adjoint_inner_right]
  simp only [sum_apply,rank_sandwich,smul_apply,rankOne_apply,smul_smul,← sum_smul,a,
    expand_basis]

theorem cross_product_sum (M : E →L[ℝ] E) :
    ∑ i, ∑ j, crossGen (b i) (b j) * M * crossGen (b i) (b j) =
      (1/2:ℝ) • (adjoint M - realTr M • (1 : E →L[ℝ] E)) := by
  have x := sum_comm.trans (transpose_units b M)
  have y := sum_comm.trans (trace_units b M)
  simp only [crossGen,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,sum_sub_distrib,
    ← Finset.smul_sum,transpose_units,trace_units,x,y]
  module

theorem cross_sum_translate (M A C : E →L[ℝ] E) :
    ∑ i, ∑ j, crossGen (b i) (b j) * M * (A * crossGen (b i) (b j) * C) =
      ((1/2:ℝ) • (adjoint (M*A) - realTr (M*A) • (1 : E →L[ℝ] E))) * C := by
  rw [← cross_product_sum b (M*A),sum_mul]
  simp only [sum_mul,mul_assoc]

theorem tau_cross_sum (M A C B D : E →L[ℝ] E) :
    ∑ i, ∑ j, tau (B * (crossGen (b i) (b j) * M *
      (A * crossGen (b i) (b j) * C)) * D) =
      (1/2:ℝ)*(tau (B * adjoint (M*A) * C * D) - realTr (M*A) * tau (B*C*D)) := by
  simp only [← map_sum,← sum_mul,← mul_sum,cross_sum_translate,smul_mul_assoc,
    mul_smul_comm,sub_mul,one_mul,mul_sub,map_smul,map_sub,smul_eq_mul]
  simp only [mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! The exceptional space expanded by the scalar list costs at most four times its rank. Its projection has the corresponding small normalized trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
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

theorem proj_expand (W : Submodule ℝ E) (c : OrthonormalBasis I ℝ W) :
    W.starProjection = ∑ i, rankOne ℝ (c i : E) (c i : E) := by
  ext x
  have h (i : I) : ⟪(c i:E),x⟫ = ⟪c i,W.orthogonalProjectionOnto x⟫ := by
    have e := W.inner_starProjection_left_eq_right (c i : E) x
    rw [starProjection_eq_self_iff.mpr (c i).property] at e
    exact e
  simp only [sum_apply,rankOne_apply,h]
  have v := congrArg (W.subtype : W →ₗ[ℝ] E) (expand_basis c (W.orthogonalProjectionOnto x))
  rw [map_sum] at v
  simp only [map_smul] at v
  exact v.symm

theorem proj_thin (W : Submodule ℝ E) :
    SmallTracePairing W.starProjection (dR W * (dR E)⁻¹) := by
  let c := stdOrthonormalBasis ℝ W
  rw [proj_expand W c]
  have h (i) : ‖(c i:E)‖ ≤ 1 := (c.orthonormal.1 i).le
  simpa only [card_univ,Fintype.card_fin,dR] using
    (SmallTracePairing.sum univ (fun i => rankOne ℝ (c i:E) (c i:E)) (fun i _ => rank_thin (h i) (h i)))

theorem proj_small (W : Submodule ℝ E) : ‖W.starProjection‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact W.norm_starProjection_apply_le _

omit [Fintype I] in
theorem rank_sup_bound (s : Finset I) (U : I → Submodule ℝ E)
    (d : ℕ) (h : ∀ i, finrank ℝ (U i) ≤ d) :
    finrank ℝ ↥(s.sup U) ≤ s.card*d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s a ih =>
    rw [Finset.sup_insert,card_insert_of_notMem a,add_mul,one_mul]
    have m := finrank_sup_add_finrank_inf_eq (U i) (s.sup U)
    have := h i
    omega

def exceptionalHull (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) :=
  univ.sup fun i => Q.map (R i).toLinearMap

theorem hull_rank (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) :
    finrank ℝ ↥(exceptionalHull Q R) ≤ 4 * finrank ℝ Q := by
  have h := rank_sup_bound (univ : Finset (Fin 4))
    (fun i => Q.map (R i).toLinearMap) (finrank ℝ Q) (fun i => finrank_map_le _ _)
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem hull_kill (R : Fin 4 → E →L[ℝ] E) {x : E} (h : x ∈ Q) (i : Fin 4) :
    (exceptionalHull Q R)ᗮ.starProjection (R i x) = 0 := by
  rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
  have m : Q.map (R i).toLinearMap ≤ exceptionalHull Q R :=
    Finset.le_sup (f := fun i => Q.map (R i).toLinearMap) (mem_univ i)
  exact m (show R i x ∈ Q.map (R i).toLinearMap from ⟨x,h,rfl⟩)

theorem SmallTracePairing.adj (h : SmallTracePairing H ε) : SmallTracePairing (adjoint H) ε := by
  intro D d
  rw [← tau_adj,transpose_mul,adjoint_adjoint,tau_comm]
  exact h _ ((adjoint.norm_map D).le.trans d)

structure Shield (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) (P : E →L[ℝ] E) (ε : ℝ) : Prop where
  bound : ‖P‖ ≤ 1
  zero : ∀ x ∈ Q, ∀ i, P (R i x) = 0
  trace : SmallTracePairing (1-P) ε

theorem shield (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) :
    ∃ P, Shield Q R P (4*dR Q*(dR E)⁻¹) := by
  let W := exceptionalHull Q R
  refine ⟨Wᗮ.starProjection,proj_small _,fun _ h => hull_kill R h,?_⟩
  rw [show Wᗮ.starProjection = 1 - W.starProjection from W.starProjection_orthogonal,
    sub_sub_cancel]
  have h : dR W ≤ 4*dR Q := by unfold dR; exact_mod_cast hull_rank Q R
  intro D d
  exact (proj_thin W D d).trans
    (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (dR_nonneg E)))

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Averaging conjugations by the scalar list. Missing units in the real or complex case are represented by zero. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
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

def units4 (J K : E →L[ℝ] E) : Fin 4 → E →L[ℝ] E := ![1,J,K,J*K]

def plusConj (J D : E →L[ℝ] E) := D + adjoint J * D * J

def fourConj (R : Fin 4 → E →L[ℝ] E) (D : E →L[ℝ] E) :=
  ∑ i, adjoint (R i) * D * R i

theorem double_conj (J K D : E →L[ℝ] E) :
    fourConj (units4 J K) D = plusConj K (plusConj J D) := by
  simp [fourConj,units4,Fin.sum_univ_succ,plusConj,adj_id,transpose_mul,mul_add,add_mul,
    mul_assoc,add_assoc]

theorem scalar_cases (h : ScalarList J K) : (J = 0 ∨ Imaginary J) ∧
    (K = 0 ∨ Imaginary K) ∧ K*J = -(J*K) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨j,rfl⟩ | ⟨j,k,a⟩
  · simp
  · simp [j]
  exact ⟨.inr j,.inr k,a⟩

theorem scalar_norm (h : J = 0 ∨ Imaginary J) : ‖J‖ ≤ 1 := by
  rcases h with rfl|h
  · simp
  exact h.norm

theorem units4_bound (h : ScalarList J K) (i : Fin 4) : ‖units4 J K i‖ ≤ 1 := by
  obtain ⟨j,k,_⟩ := scalar_cases h
  fin_cases i
  · change ‖(1:E →L[ℝ] E)‖ ≤ 1
    simpa only [map_one] using norm_op (1 : Rot E)
  · exact scalar_norm j
  · exact scalar_norm k
  · exact mul_small (scalar_norm j) (scalar_norm k)

theorem plusConj_comm (h : J = 0 ∨ Imaginary J) (D : E →L[ℝ] E) :
    J * plusConj J D = plusConj J D * J := by
  rcases h with rfl|h
  · simp
  rw [plusConj,h.skew,mul_add,add_mul,neg_mul,neg_mul,mul_neg,neg_mul,
    ← mul_assoc,← mul_assoc,h.square,mul_assoc _ J J,h.square]
  simp [add_comm]

theorem plusConj_keeps (h : K = 0 ∨ Imaginary K) (anti : K*J = -(J*K)) (c : J*D = D*J) :
    J * plusConj K D = plusConj K D * J := by
  rcases h with rfl|h
  · simpa [plusConj] using c
  have a : J*K = -(K*J) := by rw [anti,neg_neg]
  rw [plusConj,h.skew,mul_add,add_mul,c,neg_mul,neg_mul,mul_neg,neg_mul,← mul_assoc,
    ← mul_assoc,a,neg_mul,neg_mul,neg_neg]
  rw [mul_assoc K J D,c]
  simp only [mul_assoc,anti,mul_neg,neg_neg]

theorem units4_comm (h : ScalarList J K) (D : E →L[ℝ] E) :
    J * fourConj (units4 J K) D = fourConj (units4 J K) D * J ∧
    K * fourConj (units4 J K) D = fourConj (units4 J K) D * K := by
  rw [double_conj]
  obtain ⟨j,k,a⟩ := scalar_cases h
  exact ⟨plusConj_keeps k a (plusConj_comm j D),plusConj_comm k _⟩

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Only the infinitesimal direction has to commute with the scalar list. A different skew matrix can be used in the test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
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

def tiltGen (R : Fin 4 → E →L[ℝ] E) (P H : E →L[ℝ] E) :=
  (1/4:ℝ) • ∑ i, adjoint (P*R i) * H * (P*R i)

theorem tiltGen_eq (R : Fin 4 → E →L[ℝ] E) (P H : E →L[ℝ] E) :
    tiltGen R P H = (1/4:ℝ) • fourConj R (adjoint P * H * P) := by
  simp only [tiltGen,fourConj,transpose_mul,mul_assoc]

theorem tiltGen_skew (R : Fin 4 → E →L[ℝ] E) (P : E →L[ℝ] E) (a : adjoint H = -H) :
    adjoint (tiltGen R P H) = -tiltGen R P H := by
  simp only [tiltGen,map_smulₛₗ,map_sum,transpose_mul,a,adjoint_adjoint,mul_neg,neg_mul,
    mul_assoc,sum_neg_distrib,smul_neg]
  simp

theorem tiltGen_small (r : ∀ i, ‖R i‖ ≤ 1) (p : ‖P‖ ≤ 1) (h : ‖H‖ ≤ 1) :
    ‖tiltGen R P H‖ ≤ 1 := by
  have z i := mul_small p (r i)
  have a i := mul_small (mul_small ((adjoint.norm_map _).le.trans (z i)) h) (z i)
  rw [tiltGen,norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => a i)) (norm_nonneg _)).trans ?_
  norm_num

theorem tiltGen_thin (r : ∀ i, ‖R i‖ ≤ 1) (p : ‖P‖ ≤ 1) (h : SmallTracePairing H η) :
    SmallTracePairing (tiltGen R P H) η := by
  have z i := mul_small p (r i)
  have a i := (h.left ((adjoint.norm_map _).le.trans (z i))).right (z i)
  have v := (SmallTracePairing.sum univ _ (fun i _ => a i)).scale (1/4)
  rw [show |(1/4:ℝ)| * ((↑(univ : Finset (Fin 4)).card:ℝ)*η) = η by norm_num; ring] at v
  exact v

theorem Shield.tangent (p : Shield Q (units4 J K) P ε) (h : ScalarList J K)
    (a : adjoint H = -H) (c : ‖H‖ ≤ 1) :
    Tangent Q J K (tiltGen (units4 J K) P H) := by
  have d := units4_comm h (adjoint P*H*P)
  refine ⟨tiltGen_skew _ _ a,tiltGen_small (units4_bound h) p.bound c,?_,?_,?_⟩
  · rw [tiltGen_eq,mul_smul_comm,smul_mul_assoc,d.1]
  · rw [tiltGen_eq,mul_smul_comm,smul_mul_assoc,d.2]
  intro x hx
  have u i : (P*units4 J K i) x = 0 := p.zero x hx i
  rw [tiltGen,smul_apply,sum_apply]
  refine Eq.trans (congrArg (fun z : E => (1/4:ℝ) • z) (sum_eq_zero ?_)) (smul_zero _)
  intro i _
  change (adjoint (P * units4 J K i) * H) ((P*units4 J K i) x) = 0
  rw [u,map_zero]

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Replacing a letter with its projection in a pair of traces costs the normalized rank loss twice. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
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

def tracePair (S B M D : E →L[ℝ] E) := tau (adjoint S*M) * tau (B*S*D)

def adjustedPair (S B M D : E →L[ℝ] E) :=
  tracePair S B M D - (dR E)⁻¹ * tau (B * adjoint (M*adjoint S) * S * D)

theorem tracePair_change (x : SmallTracePairing (S-A) ε) (s : ‖S‖ ≤ 1) (a : ‖A‖ ≤ 1)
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

theorem adjustedPair_change (p : ‖P‖ ≤ 1) (x : SmallTracePairing (1-P) ε) (s : ‖S‖ ≤ 1)
    (y : ‖B‖ ≤ 1) (m : ‖M‖ ≤ 1) (d : ‖D‖ ≤ 1) :
    |adjustedPair (P*S) B M D - tracePair S B M D| ≤ 2*ε+(dR E)⁻¹ := by
  have q : SmallTracePairing (S-P*S) ε := by simpa only [sub_mul,one_mul] using x.right s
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
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Summing the two skew insertions. The main term factors into two normalized traces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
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
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! The skew sum of differentiated alternating traces approximates the target residual pointwise. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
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
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Summing the weighted differentiation estimates over an orthonormal basis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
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

theorem loop_weak (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^900001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => loopSum (units4 J K) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤ 8*dR E *
      ((tower t 30370)⁻¹ + (k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E)⁻¹) := by
  apply expect_full
  intro i j
  have c := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have r := cross_thin (b.orthonormal.1 i) (b.orthonormal.1 j)
  have v := p.tangent s (cross_skew _ _) c
  exact v.loop_average big dim a x z y (units4_bound s) (inv_nonneg.mpr (dR_nonneg E))
    (tiltGen_thin (units4_bound s) p.bound r) c (r.left y) small

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end
