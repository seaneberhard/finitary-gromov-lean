/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.LocalProbes
public import PowerGap.Commutators

/-! Averages of powers of a single rotation. The powers occur in the
analysis of the probes and do not count towards their word length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Real ContinuousLinearMap InnerProductSpace Sketch
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X U V Z : Rot E} {p q k m : ℕ} {a b δ ε : ℝ} {A B D : E →L[ℝ] E} {x : E}

def avg (p : ℕ) (X : Rot E) : E →L[ℝ] E :=
  (p:ℝ)⁻¹ • ∑ i ∈ range p, op (X^i)

theorem avg_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → F} (pp : 0 < p) (h : ∀ i < p, ‖f i‖ ≤ a) :
    ‖(p:ℝ)⁻¹ • ∑ i ∈ range p, f i‖ ≤ a := by
  have h' : (p:ℝ) ≠ 0 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have e : ‖∑ i ∈ range p, f i‖ ≤ p*a := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using norm_sum_le_of_le (range p) (fun i hi => h i (mem_range.mp hi))
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (p:ℝ)⁻¹)).trans_eq
    (inv_mul_cancel_left₀ h' _)

theorem avg_norm (pp : 0 < p) (X : Rot E) : ‖avg p X‖ ≤ 1 :=
  avg_bound pp fun _ _ => norm_op _

theorem maps_unit (ha : ‖A‖ ≤ 1) (x : E) : ‖A x‖ ≤ ‖x‖ :=
  (A.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem maps_mul (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A*B‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ha)

theorem op_iso (X : Rot E) (x : E) : ‖op X x‖ = ‖x‖ := X.norm_map x

theorem step_dist (X : Rot E) (x y : E) : ‖op X x - op X y‖ = ‖x-y‖ := by
  rw [← map_sub,op_iso]

theorem step_pow (h : ‖op X x-x‖ ≤ δ) (i : ℕ) : ‖op (X^i) x-x‖ ≤ i*δ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', map_mul, Nat.cast_succ, add_mul, one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (op X x) x).trans
    exact add_le_add ((step_dist X _ _).le.trans ih) h

theorem avg_move (pp : 0 < p) (h : ‖op X x-x‖ ≤ δ) : ‖avg p X x-x‖ ≤ p*δ := by
  have e : avg p X x-x = (p:ℝ)⁻¹ • ∑ i ∈ range p, (op (X^i) x-x) := by
    rw [avg, smul_apply, sum_apply, sum_sub_distrib, smul_sub, sum_const, card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity : (p:ℝ) ≠ 0)]
  rw [e]
  apply avg_bound pp
  intro i hi
  exact (step_pow h i).trans <| mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le)
    ((norm_nonneg _).trans h)

theorem avg_saturate (pp : 0 < p) (X : Rot E) :
    ‖op X * avg p X - avg p X‖ ≤ 2/(p:ℝ) := by
  have e : op X * avg p X - avg p X = (p:ℝ)⁻¹ • (op (X^p)-1) := by
    rw [avg, mul_smul_comm, ← smul_sub, Finset.mul_sum, ← sum_sub_distrib]
    have t : ∀ i : ℕ, op X * op (X^i) - op (X^i) = op (X^(i+1)) - op (X^i) :=
      fun i => by rw [pow_succ',map_mul]
    simp only [t]
    rw [sum_range_sub (fun i : ℕ => op (X^i)), pow_zero, map_one]
  rw [e,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans ((add_le_add (norm_op _) (show ‖(1:E →L[ℝ] E)‖ ≤ 1 by simpa only [map_one] using norm_op (1:Rot E))).trans_eq (by norm_num))

theorem avg_commutes (p : ℕ) (X : Rot E) : avg p X * op X = op X * avg p X := by
  rw [avg, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← map_mul, ← map_mul, ← pow_succ, pow_succ']

theorem avg_diff (pp : 0 < p) (X : Rot E) (x : E) :
    ‖avg p X (op X x-x)‖ ≤ (2/(p:ℝ))*‖x‖ := by
  have z : avg p X (op X x-x) = (op X * avg p X - avg p X) x := by
    rw [← avg_commutes, map_sub]
    rfl
  rw [z]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (avg_saturate pp X) (norm_nonneg _))

theorem comm_pow (h : commError D X ≤ δ) (i : ℕ) : commError D (X^i) ≤ i*δ := by
  induction i with
  | zero => simp [commError]
  | succ i ih =>
    have e : D * (op (X^i)*op X) - op (X^i)*op X*D =
        (D*op (X^i)-op (X^i)*D)*op X + op (X^i)*(D*op X-op X*D) := by
      rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
      abel
    rw [commError,pow_succ,map_mul,e,Nat.cast_succ,add_mul,one_mul]
    apply (norm_add_le _ _).trans
    rw [op_left,op_right]
    exact add_le_add ih h

theorem avg_comm (pp : 0 < p) (h : commError D X ≤ δ) :
    ‖D*avg p X-avg p X*D‖ ≤ p*δ := by
  rw [avg,mul_smul_comm,smul_mul_assoc,← smul_sub,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  apply avg_bound pp
  intro i hi
  exact (comm_pow h i).trans <| mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hi.le) ((commError_nonneg _ _).trans h)

theorem ce_avg (pp : 0 < p) (h : ce X U ≤ δ) : commError (avg p X) U ≤ p*δ := by
  rw [commError, norm_sub_rev]
  rw [ce.symm,ce.op_eq] at h
  exact avg_comm pp h

variable [FiniteDimensional ℝ E]

theorem avg_adj (p : ℕ) (X : Rot E) : adjoint (avg p X) = avg p X⁻¹ := by
  unfold avg
  rw [map_smul, map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [counit, inv_pow]
  rfl

def smooth (p : ℕ) (X : Rot E) := avg p X * adjoint (avg p X)

theorem smooth_norm (pp : 0 < p) (X : Rot E) : ‖smooth p X‖ ≤ 1 :=
  maps_mul (avg_norm pp X) ((adjoint.norm_map _).le.trans (avg_norm pp X))

theorem smooth_move (pp : 0 < p) (h : ‖op X x-x‖ ≤ δ) :
    ‖smooth p X x - x‖ ≤ 2*p*δ := by
  have h' : ‖op X⁻¹ x-x‖ ≤ δ := by
    rw [← step_dist X, norm_sub_rev]
    change ‖op X x - (op X * op X⁻¹) x‖ ≤ δ
    rw [← map_mul, mul_inv_cancel, map_one]
    exact h
  rw [smooth, avg_adj]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (avg p X x) x).trans
  change ‖avg p X (avg p X⁻¹ x)-avg p X x‖ + _ ≤ _
  rw [← map_sub]
  exact (add_le_add ((maps_unit (avg_norm pp X) _).trans (avg_move pp h'))
    (avg_move pp h)).trans_eq (by ring)

theorem smooth_fixed (pp : 0 < p) (X : Rot E) :
    ‖op X * smooth p X - smooth p X‖ ≤ 2/(p:ℝ) := by
  rw [smooth, ← mul_assoc, ← sub_mul]
  apply (norm_mul_le _ _).trans
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (avg_norm pp X)).trans (avg_saturate pp X)

theorem smooth_comm (pp : 0 < p) (h : ce X U ≤ δ) :
    commError (smooth p X) U ≤ 2*(p*δ) :=
  (commError_mul (ce_avg pp h) ((commError_adjoint _ _).le.trans (ce_avg pp h))
    (avg_norm pp X) ((adjoint.norm_map _).le.trans (avg_norm pp X))).trans_eq (by ring)

theorem smooth_energy (pp : 0 < p) (X : Rot E) (x : E) :
    ‖smooth p X x‖^2 + ‖x - smooth p X x‖^2 ≤ ‖x‖^2 := by
  rw [norm_sub_sq_real]
  suffices z : ‖smooth p X x‖^2 ≤ ⟪x,smooth p X x⟫ by linarith only [z]
  change ‖avg p X (adjoint (avg p X) x)‖^2 ≤ ⟪x,avg p X (adjoint (avg p X) x)⟫
  rw [← adjoint_inner_left, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (maps_unit (avg_norm pp X) _) _

end BGT.Gap.Power.Rotations.ShortProbes
