/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDiscParseval
public import PowerGap.IntervalPilotDiscReturnTail
public import PowerGap.IntervalPilotDiscSlopes
public import PowerGap.IntervalPilotEnergySpread
public import PowerGap.IntervalPilotJoinedWeight
public import PowerGap.IntervalPilotPairedErrors
public import PowerGap.IntervalPilotSkewExpect
public import PowerGap.PilotPrelude

/-! The derivative of an alternating trace is linear in its skew direction, so its weighted sum has the same trace bound as one direction. -/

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
  {I : Type} [Fintype I] {V : I → I → Rot E} {A : I → I → Rot E → ℝ}
  {m n t : ℕ} {C D : ℝ} {u v : Rot E → ℝ}

open Submodule
variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P X Y Z B S : E →L[ℝ] E} {H : I → I → E →L[ℝ] E}
  {k : ℕ} {ε : ℝ} {law : Law E}

def insertLinear (X Y B : E →L[ℝ] E) (k : ℕ) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun H := tau (B*insertions X Y H k)
  map_add' H G := by
    simp only [insertions,insertTerm,mul_add,add_mul,add_sub_add_comm,sum_add_distrib,map_add]
  map_smul' c H := by
    simp only [insertions,insertTerm,mul_smul_comm,smul_mul_assoc,← smul_sub,
      ← Finset.smul_sum,map_smul,RingHom.id_apply]

variable [Nontrivial E]

theorem joined_trace (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^300001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (k : ℕ) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*altWord X (spun Z U) k)) := by
  refine ⟨fun i j U => tau (B*insertions X (spun Z U) (H i j) k),
    fun i j => (h i j).trace big dim x z b k,fun U => ?_⟩
  have t₀ := (l U).insert x (spun_small z U) b k
  change |insertLinear X (spun Z U) B k _| ≤ _ at t₀
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm (A _ _ U)] at t₀
  exact t₀

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Both orders of multiplication give the same bound on the weighted derivative of a power. -/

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
  {I : Type} [Fintype I] {V : I → I → Rot E} {A : I → I → Rot E → ℝ}
  {m n t : ℕ} {C D : ℝ} {u v : Rot E → ℝ}

open Submodule
variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P X Y Z B S : E →L[ℝ] E} {H : I → I → E →L[ℝ] E}
  {k : ℕ} {ε : ℝ} {law : Law E}

variable [Nontrivial E]

theorem joined_power_right (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^300001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (e : 0 ≤ ε) (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (k : ℕ) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*(X*Sketch.spun Z U)^k)) := by
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (joined_const ((tau_bound _).trans b)).weaken (by omega) (by positivity)
  | succ k =>
    simp_rw [← alt_power,← mul_assoc B X]
    exact (joined_trace h big dim x z (mul_small b x) l k).weaken (by omega)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

theorem joined_power_left (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^300001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (e : 0 ≤ ε) (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (k : ℕ) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*(Sketch.spun Z U*X)^k)) := by
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (joined_const ((tau_bound _).trans b)).weaken (by omega) (by positivity)
  | succ k =>
    simp_rw [tau_reverse_succ]
    exact (joined_trace h big dim x z (mul_small x b) l k).weaken (by omega)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Keep the coefficients common to all terms in the differentiated trace recurrence. -/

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
  {I : Type} [Fintype I] {V : I → I → Rot E} {A : I → I → Rot E → ℝ}
  {m n t : ℕ} {C D : ℝ} {u v : Rot E → ℝ}

open Submodule
variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P X Y Z B S : E →L[ℝ] E} {H : I → I → E →L[ℝ] E}
  {k : ℕ} {ε : ℝ} {law : Law E}

set_option exponentiation.threshold 1500000
variable [Nontrivial E]

theorem joined_loop_term (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^300001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (s : ‖S‖ ≤ 1) (e : 0 ≤ ε) (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (i j : ℕ) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*(i+j)+10) ((i+j+2:ℝ)*(4*ε))
      (fun U => loopTerm S B X (Sketch.spun Z U) i j) := by
  have a := (adjoint.norm_map _).le.trans s
  have c := mul_small b s
  have p := (joined_power_left h big dim x z a e l i).mul (joined_trace h big dim x z c l j) big
    (fun U => trace_small a (pow_small (mul_small (spun_small z U) x) i))
    (fun U => trace_small c (alt_small x (spun_small z U) j))
  have q := (joined_trace h big dim x z a l i).mul (joined_power_right h big dim x z c e l j) big
    (fun U => trace_small a (alt_small x (spun_small z U) i))
    (fun U => trace_small c (pow_small (mul_small x (spun_small z U)) j))
  exact (p.sub q big).weaken (by omega) (le_of_eq (by ring))

theorem joined_loop_weight (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^300001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (r : ∀ i, ‖R i‖ ≤ 1) (e : 0 ≤ ε) (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (small : k+1 ≤ momentOrder t (finrank ℝ E)) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+12) ((k+1:ℝ)*(k+2)*16*ε)
      (fun U => loopSum R B X (Sketch.spun Z U) k) := by
  have d : (↑(range (k+1)).card:ℝ) ≤ tower t 4 := by
    rw [card_range]
    exact projected_dim big ((small.trans (moment_order_le big _)).trans (Nat.pow_le_pow_right (by omega) (by decide))) _ (by decide)
  have c : (↑(univ : Finset (Fin 4)).card:ℝ) ≤ tower t 4 := by
    simpa using four_cost big
  have p (i : ℕ) (hi : i ∈ range (k+1)) (j : Fin 4) (_ : j ∈ (univ : Finset (Fin 4))) :
      Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+10) ((k+2:ℝ)*(4*ε))
        (fun U => loopTerm (R j) B X (Sketch.spun Z U) i (k-i)) := by
    have u : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have a := joined_loop_term h big dim x z b (r j) e l i (k-i)
    rw [Nat.add_sub_of_le u,Nat.cast_sub u,add_sub_cancel] at a
    exact a
  have w := joined_sum (range (k+1)) (fun i hi => joined_sum univ (p i hi) c) d
  exact w.weaken le_rfl (le_of_eq (by simp only [card_range,card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; ring))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A signed summation of the differentiated tests removes the square root loss in the ambient dimension. -/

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

set_option maxHeartbeats 1000000 in
theorem joined_collected (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 0 < c) (fit : c ≤ dR E) :
    |law.mean (fun U => loopSum (screen P (units4 J K)) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E*(tower t 20570)⁻¹ + 8*(dR E)⁻¹*((k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E/c)) := by
  let T (i j : I) := crossGen (b i) (b j)
  let H (i j : I) := tiltGen (units4 J K) P (T i j)
  let A (i j : I) (U : Rot E) := tau (B*T i j*altWord X (spun Z U) k)
  have tc (i j : I) : ‖T i j‖ ≤ 1 := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have tan (i j : I) : Tangent Q J K (H i j) := p.tangent s (cross_skew _ _) (tc i j)
  have thin (U : Rot E) : Thin (∑ i, ∑ j, A i j U • H i j) (dR E)⁻¹ :=
    tilted_trace_thin b (units4_bound s) p.bound y (alt_small x (spun_small z U) k)
  obtain ⟨v,u,w⟩ := joined_loop_weight (k := k) tan big dim x z y
    (screen_bound p.bound (units4_bound s)) (inv_nonneg.mpr (dR_nonneg E)) thin (by omega)
  refine joined_double b law _ (fun i j U => v i j U * A i j U) ?_ ?_
  · intro i j
    exact ((u i j).mul ((tan i j).trace big dim x z (mul_small y (tc i j)) k) big).mean big a
      ((tan i j).admissible _) (by omega)
  intro U
  have dp := dR_pos (E := E)
  exact (w U).trans (le_mul_of_one_le_right (by positivity) ((one_le_div cp).mpr fit))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The projected trace recurrence has a second moment bound independent of the exceptional rank. -/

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

theorem joined_loop_square (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c ≤ dR E) :
    law.mean (fun U => (loopSum (screen P (units4 J K)) B X (spun Z U) k)^2) ≤
      1024*(k+1:ℝ)^2*(squareRank 0 (dR E)+c⁻¹)*(dR E)⁻¹ := by
  let e := stdOrthonormalBasis ℝ E
  have q := zero_lt_one.trans_le cp
  have l := joined_collected e big dim a s p x z y small q fit
  have u := square_comparison
    (fun U => screened_diff e p.bound (units4_bound s) y x (spun_small z U) k) l
  exact u.trans (collected_budget dR_pos le_rfl q (collected_stride big dim q fit) k)

theorem joined_expectation {c : ℝ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c ≤ dR E) :
    law.mean (sumErrors L (screen P (units4 J K)) X Z) ≤
      2*(4*(L*(1024*(L:ℝ)^2*(squareRank 0 (dR E)+c⁻¹)*(dR E)⁻¹))) := by
  have cp' := zero_lt_one.trans_le cp
  have aux (m : ℕ) (i : Fin 4) (k : ℕ) (u : k ∈ range L) :
      law.mean (fun U => (coordinateError (screen P (units4 J K)) X Z U m i k)^2) ≤
        1024*(L:ℝ)^2*(squareRank 0 (dR E)+c⁻¹)*(dR E)⁻¹ := by
    have l := mem_range.mp u
    have r := mul_small ((adjoint.norm_map _).le.trans (screen_bound p.bound (units4_bound s) i)) (pow_small x (m+1))
    refine (joined_loop_square (k := k) big dim a s p x z r (by omega) cp fit).trans ?_
    have h := squareRank_nonneg (r := 0) (dR_nonneg E)
    have b := dR_nonneg E
    gcongr
    exact_mod_cast l
  unfold sumErrors
  simp_rw [expect_sum,weighted_mean,expect_sum]
  apply rowWeight_bound
  · have := squareRank_nonneg (r := 0) (dR_nonneg E)
    have := dR_nonneg E
    positivity
  intro m
  refine (sum_le_sum fun i _ =>
    sum_le_sum fun k hk => aux m i k hk).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]

theorem joined_scaled {i h l u : ℕ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*t^h+17 ≤ momentOrder t (finrank ℝ E))
    (hi : power t i ≤ dR E) (fit : power t u ≤ dR E)
    (lo : squareRank 0 (dR E) ≤ (power t u)⁻¹)
    (room : h*4+l*2 < i+u) :
    law.mean (scaledErrors t h l (screen P (units4 J K)) X Z) ≤ 1/2 := by
  unfold scaledErrors
  rw [weighted_mean]
  refine le_trans ?_ (discounted_cost big hi lo room)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (power_pos big _).le)
  unfold bothErrors
  rw [Law.mean_add,rev,two_mul]
  exact add_le_add (joined_expectation big dim a s p x z small (power_one big _) fit)
    (joined_expectation big dim a s p z x small (power_one big _) fit)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use the ordinary unprojected test at degree one and the rank-independent estimate on the long rows. -/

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

theorem sample_floor {n : ℕ} (big : 6000001 ≤ t) (rk : t^287396 ≤ n) :
    power t (2*powerLength t n+40) ≤ (n:ℝ) := by
  have nh := Nat.le_log_of_pow_le (by omega : 1 < t) rk
  have ne : n ≠ 0 := ((pow_pos (by omega : 0 < t) _).trans_le rk).ne'
  refine (power_mono big ?_).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t ne))
  unfold powerLength
  omega

theorem shielded_joint (big : 6000001 ≤ t) {τ : ℕ}
    (cut : τ ≤ 13200) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E)
    (dim : finrank ℝ E ≤ t^300001) (rk : t^287396 ≤ finrank ℝ E)
    (q : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    {P : E →L[ℝ] E} (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) :
    ∃ u ∈ law.atoms,
      GoodTrace 1 (power t τ)⁻¹ (units4 J K) X Z u.2 ∧
      GoodTrace (t^(powerLength t (finrank ℝ E)+6)) (power t 2)⁻¹ (screen P (units4 J K)) X Z u.2 ∧
      GoodTrace (t^(powerLength t (finrank ℝ E)+6)) (power t 2)⁻¹ (screen P (units4 J K)) Z X u.2⁻¹ := by
  have rs := splitSize_lo t (finrank ℝ E)
  have c : dR Q ≤ power t (splitSize t (finrank ℝ E)) := by unfold power dR; exact_mod_cast q
  let n := powerLength t (finrank ℝ E)
  have ord : power t (2*n+40) ≤ dR E := sample_floor big rk
  have fit : power t (2*n+20) ≤ dR E := (power_mono big (by omega)).trans ord
  have d : power t (((splitSize t (finrank ℝ E))+10)+τ) ≤ dR E := Nat.cast_le.mpr ok
  have f := rank_allowance (s := ((splitSize t (finrank ℝ E))-9)-τ) big d c (dR_nonneg Q) (by omega)
  have low := rank_discount (s := 2*n+20) (j := 0) (r := 0) big ord (power_pos big _).le le_rfl (by omega)
  have l : 10*t^0+17 ≤ momentOrder t (finrank ℝ E) := by
    rw [pow_zero]
    exact le_trans (by omega : 10*1+17 ≤ t) ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _))
  have first := relaxed_errors (l := τ) big dim a rev s x z l d f (by omega)
  have all := joined_scaled (l := 2) big dim a rev s p x z (test_orders big (finrank ℝ E)) ord fit low (by unfold n; omega)
  obtain ⟨u,hu,k,m⟩ := one_atom_pair (fun _ => scaledErrors_nonneg big _ _)
    (fun _ => scaledErrors_nonneg big _ _) first all
  exact ⟨u,hu,by simpa only [pow_zero] using (read_errors big k).1,read_errors big m⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The deterministic linear loss need only be paid on a shorter prefix. -/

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

theorem prefix_cost {d : ℕ} (big : 6000001 ≤ t) (rank : t^287396 ≤ d) :
    4000*power t (Disc.prefixDegree (powerLength t d)+40)*power t (splitSize t d) ≤ (d:ℝ) := by
  rw [mul_assoc,power_mul]
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 287396).trans_le rank
  obtain ⟨r₁,r₂⟩ := rank_lines h
  exact (power_gain big (by unfold Disc.prefixDegree powerLength; omega :
      Disc.prefixDegree (powerLength t d)+40+(splitSize t d) < Nat.log t d)
    (by norm_num)).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))

omit [FiniteDimensional ℝ E] in
theorem screen_budget (big : 6000001 ≤ t) (rk : t^287396 ≤ finrank ℝ E)
    (q : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))) :
    let f := 4*dR Q*(dR E)⁻¹
    0 ≤ f ∧ (↑(t^(Disc.prefixDegree (powerLength t (finrank ℝ E))):ℕ):ℝ)*f ≤ 1 ∧
      (power t 2)⁻¹ + 96*((↑(t^(Disc.prefixDegree (powerLength t (finrank ℝ E))):ℕ):ℝ)*f) ≤ (power t 1)⁻¹ := by
  intro f
  have b : power t 287396 ≤ dR E := by unfold power dR; exact_mod_cast rk
  have c : dR Q ≤ power t (splitSize t (finrank ℝ E)) := by unfold power dR; exact_mod_cast q
  have dp := (power_pos big _).trans_le b
  have rp := dR_nonneg Q
  have u : power t (Disc.prefixDegree (powerLength t (finrank ℝ E)))*f ≤ (power t 2)⁻¹ := by
    unfold f
    rw [← mul_assoc,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ dp (power_pos big _),one_mul,mul_left_comm _ (4:ℝ),mul_assoc]
    apply le_trans _ (prefix_cost big rk)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left c (power_pos big _).le) (power_pos big _).le)
        (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [power_mul,power_mul,mul_assoc (4000:ℝ),power_mul]
    exact mul_le_mul (by norm_num) (power_mono big (by omega)) (power_pos big _).le (by norm_num)
  refine ⟨by unfold f; positivity,u.trans (inv_le_one_of_one_le₀ (power_one big _)),?_⟩
  have z : 97*(power t 2)⁻¹ ≤ (power t 1)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
    exact power_gain big (by decide) (by norm_num)
  change _ + 96*(power t (Disc.prefixDegree (powerLength t (finrank ℝ E)))*f) ≤ _
  linarith only [u,z]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Read both prefixes from one sample, retaining a finer first-moment estimate. -/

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
  {A₀ : Type} [Finite A₀] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
  {s : Finset A₀} {T : A₀ → Rot E}

theorem Design.shielded (a : Ready big i h s T J K) (d : Design law Q q t i h s T J K)
    {τ : ℕ} (cut : τ ≤ 13200) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (cx : Commute J X) (cz : Commute J Z) :
    ∃ U ∈ (relatives s T)^(2*q), Commute J (op U) ∧
      Meets 1 (2*(power t τ)⁻¹) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) ∧
      Disc.Certified (t^(powerLength t (finrank ℝ E)))
        (t^(Disc.prefixDegree (powerLength t (finrank ℝ E)))) (2*(power t 1)⁻¹)
        (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) := by
  obtain ⟨P,p⟩ := shield Q (units4 J K)
  obtain ⟨u,hu,k,l,r⟩ := shielded_joint big cut ok a.dim a.rank d.rank d.moments d.sym a.units p x z
  have c : Commute J (op u.2) := (atom_central a d hu).1
  have j := scalar_skew (scalar_cases a.units).1
  have y := commute_spun c j cz
  obtain ⟨ep,cost,fee⟩ := screen_budget big a.rank d.rank
  have window := Disc.window_powers (m := powerLength t (finrank ℝ E)) big
    (by have := powerLength_lo t (finrank ℝ E); omega)
    (by have := powerLength_hi t (finrank ℝ E); omega) ep cost
  have small : 2*(power t 1)⁻¹ ≤ 1/1000 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos big _) (by norm_num : (0:ℝ) < 1000)]
    linarith only [power_big big 1 (by decide)]
  exact ⟨u.2,atom_word a d hu,c,k.meets a.units cx y,
    Disc.certify window p.bound p.trace ep a.units x z cx cz c l r (Disc.within_tol big) cost fee small⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The word length of one step is twice the input length plus four times the design length parameter. No simultaneous choice across different words is required. -/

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

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 1500000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

def CanSquare (D : Finset (Rot E)) (J : E →L[ℝ] E) (q L : ℕ) (ε : ℝ) : Prop :=
  ∀ (n : ℕ) ⦃V⦄, V ∈ D^n → ∃ W ∈ D^(2*n+4*q), SquaresBias L ε J V W

omit [FiniteDimensional ℝ E] in
theorem word_inv (sym : D⁻¹ = D) (v : V ∈ D^n) : V⁻¹ ∈ D^n := by
  have p : V⁻¹ ∈ (D^n)⁻¹ := mem_inv.mpr ⟨V,v,rfl⟩
  rwa [← inv_pow,sym] at p

omit [FiniteDimensional ℝ E] in
theorem word_commutator (sym : D⁻¹ = D) (v : V ∈ D^n) (u : U ∈ D^(2*q)) :
    ⁅V,U⁆ ∈ D^(2*n+4*q) := by
  rw [commutatorElement_def,show 2*n+4*q = n+2*q+n+2*q by omega,pow_add,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (mul_mem_mul v u) (word_inv sym v)) (word_inv sym u)

omit [FiniteDimensional ℝ E] in
theorem sample_error (big : 6000001 ≤ t) : 2*(power t 1)⁻¹ ≤ 1/1000 := by
  rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos big _) (by norm_num : (0:ℝ) < 1000)]
  linarith only [power_big big 1 (by decide)]

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

theorem Ready.has_one (p : Ready big i h a R J K) : 1 ∈ relatives a R := by
  obtain ⟨y,hy⟩ := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^574794)).trans_le
    (p.size.trans (cost_le_card _ _ _)))
  exact mem_image.mpr ⟨(y,y),mem_product.mpr ⟨hy,hy⟩,inv_mul_cancel _⟩

theorem Ready.nontrivial (p : Ready big i h a R J K) : Nontrivial E :=
  finrank_pos_iff.mp ((pow_pos (by omega : 0 < t) _).trans_le p.rank)

theorem Design.commutator (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    {τ : ℕ} (cut : τ ≤ 13200) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E)
    (v : V ∈ (relatives a R)^n) :
    ∃ U ∈ (relatives a R)^(2*q), SquaresBias (t^(powerLength t (finrank ℝ E))) (2*(power t τ)⁻¹) J V ⁅V,U⁆ := by
  let := Ready.nontrivial p
  have j := scalar_skew (scalar_cases p.units).1
  have x : Commute J (op V) := word_central p.left v
  have z := commute_adj x j
  obtain ⟨U,hu,c,g,f⟩ := d.shielded p cut ok (norm_op V) (show ‖adjoint (op V)‖ ≤ 1 by
    rw [adj_op_inv]; exact norm_op _) x z
  have l : 2 ≤ t^(Disc.prefixDegree (powerLength t (finrank ℝ E))) := le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by unfold Disc.prefixDegree; omega) _)
  have tail := local_commutator_step p.units c l (sample_error big) f.early f.reverse
  have h := commutator_first p.units c (le_refl 1) g
  exact ⟨U,hu,h,tail.second,f.commutator p.units c⟩

theorem Design.can_square (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    {τ : ℕ} (cut : τ ≤ 13200) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E) :
    CanSquare (relatives a R) J q (t^(powerLength t (finrank ℝ E))) (2*(power t τ)⁻¹) := by
  intro n V v
  obtain ⟨U,hu,u⟩ := d.commutator p cut ok v
  exact ⟨_,word_commutator (relatives_inv _ _) v hu,u⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The deficit from one grows geometrically until the first moment drops below one percent. The last squaring and mixed product retain a polynomial bias. -/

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
variable {t i j k : ℕ} {x y c : ℝ}

abbrev invPower (t i : ℕ) : ℝ := (power t i)⁻¹

theorem invPower_pos (big : 6000001 ≤ t) (i : ℕ) : 0 < invPower t i :=
  inv_pos.mpr (power_pos big i)

theorem invPower_gain (big : 6000001 ≤ t) (lt : i < j) {c : ℝ} (l : c ≤ 6000001) :
    c * invPower t j ≤ invPower t i := by
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
  exact power_gain big lt l

theorem invPower_mono (big : 6000001 ≤ t) (lt : i ≤ j) :
    invPower t j ≤ invPower t i :=
  (inv_le_inv₀ (power_pos big _) (power_pos big _)).mpr (power_mono big lt)

theorem invPower_mul (t i j : ℕ) : invPower t i * invPower t j = invPower t (i+j) := by
  rw [invPower,invPower,invPower,← mul_inv,power_mul]

theorem invPower_tiny (big : 6000001 ≤ t) (lt : 1 ≤ i) :
    invPower t i ≤ 1/6000001 := by
  rw [invPower,one_div]
  exact (inv_le_inv₀ (power_pos big _) (by norm_num)).mpr (power_big big _ lt)

theorem keep_bias {k : ℕ} (big : 6000001 ≤ t) (b : invPower t i ≤ x)
    (j₁ : i+i < j) (j₂ : j ≤ k) :
    invPower t j ≤ x^2 - 2*invPower t k := by
  have g := invPower_gain big j₁ (by norm_num : (3:ℝ) ≤ 6000001)
  rw [← invPower_mul,← sq] at g
  linarith only [g,invPower_mono big j₂,pow_le_pow_left₀ (invPower_pos big _).le b 2]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A logarithmic number of commutators suffices. Iterating the exact length map keeps the cost polynomial in t relative to the design length. -/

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
variable {t i j k : ℕ} {x y c : ℝ}

theorem length_twice {q m n k : ℕ} (a : m+4*q ≤ 2^k*(n+4*q)) :
    2*m+4*q+4*q ≤ 2^(k+1)*(n+4*q) := by
  rw [pow_succ',mul_assoc]
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Implement the asymmetric moment estimate using the same finite design for each pair of input words. -/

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

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 1500000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

def CanMix (D : Finset (Rot E)) (J : E →L[ℝ] E) (q L : ℕ) (ε : ℝ) : Prop :=
  ∀ (n m : ℕ) ⦃V W⦄, V ∈ D^n → W ∈ D^m → bias J V ≤ 1/100 → TwoTraces J W →
    ∃ Z ∈ D^(n+m+4*q), ‖ctau J (op Z) - ctau J (op W) * ctau J (op V)‖ ≤ ε ∧ Disc.Light L Z

omit [FiniteDimensional ℝ E] in
theorem word_mixed (sym : D⁻¹ = D) (v : V ∈ D^n) (w : W ∈ D^m) (u : U ∈ D^(2*q)) :
    V*U*W*U⁻¹ ∈ D^(n+m+4*q) := by
  rw [show n+m+4*q = n+2*q+m+2*q by omega,pow_add,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (mul_mem_mul v u) w) (word_inv sym u)

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

theorem Design.can_mix (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    {τ : ℕ} (cut : τ ≤ 13200) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E) :
    CanMix (relatives a R) J q (t^(powerLength t (finrank ℝ E))) (2*(power t τ)⁻¹) := by
  let := Ready.nontrivial p
  intro n m V W v w b e
  have x : Commute J (op V) := word_central p.left v
  have z : Commute J (op W) := word_central p.left w
  obtain ⟨U,hu,c,g,f⟩ := d.shielded p cut ok (norm_op V) (norm_op W) x z
  have first : Meets 1 (2*(power t τ)⁻¹) (mixGrid J V W U) (flipGrid J V W U) := g
  have h := first.first (mix_start p.units b W U).1 (le_refl 1)
  rw [mix_row,traces_first,flip_col p.units c,traces_first,mixGrid,moments_base,pow_one] at h
  exact ⟨_,word_mixed (relatives_inv _ _) v w hu,h,f.mixed p.units c b e⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A real lower bound for the first trace survives to the third power in the mixed product. -/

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

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 1200000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

variable {U₀ : Rot E}

omit [DecidableEq (Rot E)] in
theorem real_product (v : bias J V ≤ 1/100) (a : SquaresBias L ε J V U)
    (e : ‖ctau J (op W) - ctau J (op U) * ctau J (op V)‖ ≤ ε) :
    (bias J V)^2 * tau (op V) - 2*ε ≤ tau (op W) := by
  let c : ℂ := (↑((bias J V)^2:ℝ))
  have x : ‖(ctau J (op U) - c)*ctau J (op V)‖ ≤ ε := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (v.trans (by norm_num))).trans a.first
  have z := (norm_sub_le_norm_sub_add_norm_sub (ctau J (op W)) (ctau J (op U)*ctau J (op V))
      (c*ctau J (op V)))
  rw [← sub_mul] at z
  have p := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    (z.trans (add_le_add e x)))
  unfold c at p
  rw [Complex.sub_re,Complex.re_ofReal_mul,ctau_re,ctau_re] at p
  linarith only [p]

omit [DecidableEq (Rot E)] in
theorem real_third (big : 6000001 ≤ t) {i j k : ℕ}
    (v : invPower t i ≤ tau (op V)) (b : bias J V ≤ 1/100)
    (a : SquaresBias L (2*invPower t k) J V U)
    (e : ‖ctau J (op W) - ctau J (op U) * ctau J (op V)‖ ≤ 2*invPower t k)
    (p : i+i+i < j) (z : j ≤ k) : invPower t j ≤ tau (op W) := by
  have l := invPower_gain big p (by norm_num : (5:ℝ) ≤ 6000001)
  rw [← invPower_mul,← invPower_mul,← sq] at l
  have q := mul_le_mul (pow_le_pow_left₀ (invPower_pos big _).le (v.trans (real_le_bias J _)) 2)
    v (invPower_pos big _).le (sq_nonneg _)
  linarith only [q,real_product b a e,l,invPower_mono big z]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A word with positive real trace and a small sum of absolute power traces, starting from a single relative letter in the prescribed bias range. -/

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

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 1500000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

def BiasedWord (t L : ℕ) (_J : E →L[ℝ] E) (W : Rot E) : Prop :=
  invPower t 8990 ≤ tau (op W) ∧ Disc.Light L W

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
