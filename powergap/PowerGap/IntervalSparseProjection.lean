/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalCoreTrace
public import PowerGap.IntervalJetSeparation
public import PowerGap.IntervalMatFrame
public import PowerGap.IntervalPowerSieve
public import PowerGap.IntervalQuadMean
public import PowerGap.IntervalScoreOdds
public import PowerGap.IntervalScoreRows
public import PowerGap.PilotPrelude
public import PowerGap.VolumeCost

/-! A positive density of useful column indices for at least one row. The reciprocal loss pays both for subtracting the trace threshold and for the dimension of the test vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem row_total [FiniteDimensional ℝ F] (x : I → E) (g : I → F)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (unit : ∀ i ∈ s, ‖g i‖ = 1)
    (margin : r+2*(N:ℝ)⁻¹*finrank ℝ F ≤ ‖v‖^2/4) :
    2*(N:ℝ)⁻¹*(s.card:ℝ)^2 ≤
      ∑ i ∈ s, ∑ j ∈ s, (⟪x i,x j⟫-r)*⟪g i,g j⟫^2 := by
  have h := projected_mean x g v s dir
  have c := mul_le_mul_of_nonneg_right margin
    (show 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪g i,g j⟫^2 from
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [sub_mul,sum_sub_distrib,← Finset.mul_sum]
  have z := mul_le_mul_of_nonneg_left (frame_rank g s unit)
    (show 0 ≤ 2*(N:ℝ)⁻¹ by positivity)
  linarith only [c,h,z]

theorem kernel_rows [FiniteDimensional ℝ F] (ne : s.Nonempty) (pos : 0 < N)
    (rp : 0 ≤ r) (x : I → E) (g : I → F)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (norm : ∀ i ∈ s, ‖x i‖ = 1) (unit : ∀ i ∈ s, ‖g i‖ = 1)
    (margin : r+2*(N:ℝ)⁻¹*finrank ℝ F ≤ ‖v‖^2/4) :
    ∃ i ∈ s, ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*u.card ∧
      ∀ j ∈ u, r ≤ ⟪x i,x j⟫ ∧ (N:ℝ)⁻¹ ≤ ⟪g i,g j⟫^2 := by
  let f := fun i j => (⟪x i,x j⟫-r)*⟪g i,g j⟫^2
  obtain ⟨i,hi,h⟩ := rich_row ne _ f (row_total x g dir unit margin)
  have up (j : I) (hj : j ∈ s) : f i j ≤ ⟪g i,g j⟫^2 := by
    have k := real_inner_le_norm (x i) (x j)
    rw [norm i hi,norm j hj,one_mul] at k
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  have small (j : I) (hj : j ∈ s) : f i j ≤ 1 := by
    have k := abs_real_inner_le_norm (g i) (g j)
    rw [unit i hi,unit j hj,one_mul] at k
    refine (up j hj).trans ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) k
  rw [two_mul] at h
  obtain ⟨u,sub,n,c,q⟩ := positive_fraction ne pos (by positivity) small h
  refine ⟨i,hi,u,sub,n,c,fun j hj => ⟨?_,(q j hj).trans (up j (sub hj))⟩⟩
  by_contra! z
  have a : f i j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z.le) (sq_nonneg _)
  exact (inv_pos.mpr (Nat.cast_pos.mpr pos : (0:ℝ) < N)).not_ge ((q j hj).trans a)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The squared exterior inner product can cost exponentially many labels in the dimension. This is small compared with the available packing. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {t d r : ℕ}
set_option exponentiation.threshold 25000000

def rowLoss (d : ℕ) : ℕ := 2^(4*d)

theorem rowLoss_pos (d : ℕ) : 0 < rowLoss d := by unfold rowLoss; positivity

theorem row_afford (big : 6000001 ≤ t) (large : t^2579996 ≤ d)
    (cost : r ≤ 2^(2*d)) :
    2*(rowLoss d:ℝ)⁻¹*r ≤ invPower t 371000 := by
  have p : 0 < t := by omega
  have a : t^4 ≤ d := (Nat.pow_le_pow_right p (by decide)).trans large
  have z : t^371000 ≤ (2:ℕ)^(t^4) := by
    have h := polynomial_le_tower big (by decide : 371000 ≤ 10000000) 4 (by decide)
    unfold power tower at h
    exact_mod_cast h
  have c : 2*r*t^371000 ≤ rowLoss d := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ cost) z).trans ?_
    rw [← pow_succ',← pow_add]
    have q : 1 ≤ t^4 := one_le_pow₀ p
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_right_comm,← div_eq_mul_inv,invPower,← one_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr (rowLoss_pos _)) (power_pos big _),one_mul]
  unfold power
  exact_mod_cast c

theorem row_small (big : 6000001 ≤ t) (large : t^2579996 ≤ d) :
    (rowLoss d:ℝ)⁻¹ ≤ invPower t 371000 := by
  have h := row_afford big large (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ 2^(2*d))
  rw [Nat.cast_one,mul_one] at h
  linarith only [h,inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (rowLoss d))]

theorem row_detect (big : 6000001 ≤ t) (dp : 0 < d) :
    invPower t 1^d < (rowLoss d:ℝ)⁻¹ := by
  rw [invPower,inv_pow]
  apply (inv_lt_inv₀ (pow_pos (power_pos big _) _) (Nat.cast_pos.mpr (rowLoss_pos _))).mpr
  have e : rowLoss d < (t^1)^d := by
    rw [rowLoss,pow_mul,pow_one]
    exact Nat.pow_lt_pow_left (by omega) dp.ne'
  unfold power
  exact_mod_cast e

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A cell of almost projective scalars has small ordinary diameter after recording just one complex number per label. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable [Nontrivial E]

theorem phase_near (big : 6000001 ≤ t) (p : ScalarList J K) (U : Rot E)
    (near : 1-bias J U ≤ invPower t 204) :
    ‖frame (deviation J U)‖ ≤ invPower t 101 := by
  apply le_of_sq_le_sq _ (invPower_pos big _).le
  rw [deviation_square p,sq (invPower t 101),invPower_mul]
  have slack := invPower_gain big (by decide : 101+101 < 204) (by norm_num : (2:ℝ) ≤ 6000001)
  nlinarith only [near,slack,sq_nonneg (1-bias J U)]

theorem phase_diameter (big : 6000001 ≤ t) (p : ScalarList J K)
    (x : 1-bias J U ≤ invPower t 204) (y : 1-bias J V ≤ invPower t 204)
    (gap : ‖rotTrace J U-rotTrace J V‖ ≤ ((2:ℝ)^(t^4))⁻¹) :
    separation U V ≤ invPower t 100/2 := by
  let m := fun X => scaleMatrix J (rotTrace J X)
  have c := (frame_small (m U-m V)).trans
    ((scale_difference (scalar_cases p).1 _ _).trans gap)
  have a := phase_near big p U x
  have b := phase_near big p V y
  rw [deviation,frame_sub] at a b
  rw [frame_sub] at c
  have q : ((2:ℝ)^(t^4))⁻¹ ≤ invPower t 101 :=
    (inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr
      (polynomial_le_tower big (by decide) _ (by decide))
  have r := (norm_sub_le_norm_sub_add_norm_sub (frame (op U)) (frame (m U)) (frame (op V))).trans
    (add_le_add a ((norm_sub_le_norm_sub_add_norm_sub _ (frame (m V)) _).trans
      (add_le_add (c.trans q) ((norm_sub_rev _ _).le.trans b))))
  have gain := invPower_gain big (by decide : 100 < 101) (by norm_num : (6:ℝ) ≤ 6000001)
  exact r.trans (by linarith only [gain])

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The phase restriction costs less than one row selection. This statement counts labels, with no restriction on their ambient type. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem phase_cell {I : Type} {s : Finset I} {d : ℕ} (big : 6000001 ≤ t)
    (rank : t^2579996 ≤ d) (ne : s.Nonempty) (f : I → ℂ) (bd : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ rowLoss d*u.card ∧
      ∀ i ∈ u, ∀ j ∈ u, ‖f i-f j‖ ≤ ((2:ℝ)^(t^4))⁻¹ := by
  obtain ⟨u,sub,n,c,q⟩ := complex_cell ne f bd (t^4)
  have a : t^4 ≤ d := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans rank
  have b : t ≤ t^4 := Nat.le_self_pow (by decide) _
  exact ⟨u,sub,n,c.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (show (t^4+3)*2 ≤ 4*d by omega))),q⟩

theorem scalar_part [Nontrivial E] (big : 6000001 ≤ t)
    (rank : t^2579996 ≤ finrank ℝ E) (p : ScalarList J K) (ne : a.Nonempty)
    (high : ∀ Y ∈ a, 1-bias J (X⁻¹*Y) ≤ invPower t 204) :
    ∃ u ⊆ a, u.Nonempty ∧ a.card ≤ rowLoss (finrank ℝ E)*u.card ∧
      ∀ Y ∈ u, ∀ Z ∈ u, separation Y Z ≤ invPower t 100/2 := by
  obtain ⟨u,sub,n,c,q⟩ := phase_cell big rank ne
    (fun Y => rotTrace J (X⁻¹*Y)) (fun _ _ => rotTrace_bound p _)
  refine ⟨u,sub,n,c,fun Y y Z z => ?_⟩
  have h := phase_diameter big p (high Y (sub y)) (high Z (sub z)) (q Y y Z z)
  rwa [separation_left] at h

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! First retain a common projection on a direction, then choose an anchor with many positive pairings. The common projection still controls every smaller cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem projection_row (ne : s.Nonempty) (pos : 0 < N)
    (norm : ∀ i ∈ s, ‖x i‖ = 1)
    (avg : (𝔼 i ∈ s, ⟪x i,v⟫) = ‖v‖^2)
    (eps : (N:ℝ)⁻¹ ≤ ‖v‖^2/8) :
    ∃ i ∈ s, ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*(N*u.card) ∧
      ∀ j ∈ u, ‖v‖^2/2 ≤ ⟪x j,v⟫ ∧ ‖v‖^2/8 ≤ ⟪x i,x j⟫ := by
  have len : ‖v‖^2 ≤ ‖v‖ := by
    rw [← avg]
    refine expect_le ne (fun i hi => (real_inner_le_norm (x i) v).trans_eq ?_)
    rw [norm i hi,one_mul]
  have small (i : I) (hi : i ∈ s) : ⟪x i,v⟫ ≤ 1 := by
    have h := real_inner_le_norm (x i) v
    rw [norm i hi,one_mul] at h
    nlinarith only [len,h]
  have bound : ‖v‖^2/2+(N:ℝ)⁻¹ ≤ 𝔼 i ∈ s, ⟪x i,v⟫ := by
    rw [avg]
    linarith only [eps,sq_nonneg ‖v‖]
  obtain ⟨w,sub,n,c,q⟩ := positive_fraction ne pos (by positivity) small bound
  have h := projected_mean x (fun _ => (1:ℝ)) v w q
  simp only [real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one,sum_const,nsmul_eq_mul] at h
  have t : ‖v‖^2/8*2*(w.card:ℝ)^2 ≤ ∑ i ∈ w, ∑ j ∈ w, ⟪x i,x j⟫ := by
    linarith only [h]
  have small' (i : I) (hi : i ∈ w) (j : I) (hj : j ∈ w) : ⟪x i,x j⟫ ≤ 1 := by
    exact (real_inner_le_norm _ _).trans_eq (by rw [norm _ (sub hi),norm _ (sub hj),one_mul])
  obtain ⟨i,hi,u,su,hu,k,p⟩ := many_projections n pos (by positivity) small' t eps
  exact ⟨i,sub hi,u,su.trans sub,hu,c.trans (Nat.mul_le_mul_left _ k),
    fun j hj => ⟨q j (su hj),p j hj⟩⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An anchor forces approximate involutions with aligned square phases. Retaining a cell preserves a common projection against the original mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable [Nontrivial E] [DecidableEq (Rot E)] {L : Finset (Rot E)}

theorem anchored_phase {ℓ : ℕ} (fit : ℓ+8 < 311577) (big : 6000001 ≤ t) (rank : t^2579996 ≤ finrank ℝ E)
    (p : ScalarList J K) (ne : a.Nonempty)
    (hi : invPower t (ℓ+3) ≤ meanScore a) (one : 1 ∈ L)
    (mem : ∀ U ∈ a, ∀ V ∈ a, U⁻¹*V ∈ L) (bad : ¬ HigherStart t ℓ J L) :
    ∃ X ∈ a, ∃ u ⊆ a, u.Nonempty ∧ a.card ≤ rowLoss (finrank ℝ E)^3*u.card ∧
      (∀ Y ∈ u, meanScore a/2 ≤ ⟪point Y,frame (rotMean a)⟫) ∧
      (∀ Y ∈ u, PhaseClose J (X⁻¹*Y) (invPower t (ℓ+4+100))) ∧
      ∀ Y ∈ u, ∀ Z ∈ u, ‖rotTrace J ((X⁻¹*Z)*(X⁻¹*Z)) -
        rotTrace J ((X⁻¹*Y)*(X⁻¹*Y))‖ ≤ invPower t (ℓ+4+100) := by
  have low : invPower t (ℓ+4) ≤ meanScore a/8 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
    exact (invPower_gain big (by omega) (by norm_num)).trans hi
  obtain ⟨X,hX,w,sub,n,c,e⟩ := projection_row ne (rowLoss_pos (finrank ℝ E))
    (fun Y _ => point_unit Y) (mean_id a) ((row_small big rank).trans ((invPower_mono big (by omega)).trans low))
  let B := fun Y => rotTrace J ((X⁻¹*Y)*(X⁻¹*Y))
  obtain ⟨u,us,m,d,j⟩ := phase_cell big rank n B (fun _ _ => rotTrace_bound p _)
  refine ⟨X,hX,u,us.trans sub,m,?_,fun _ v => (e _ (us v)).1,?_,?_⟩
  · rw [show rowLoss (finrank ℝ E)^3 =
      rowLoss (finrank ℝ E)*(rowLoss (finrank ℝ E)*rowLoss (finrank ℝ E)) by ring,
      mul_assoc,mul_assoc]
    exact c.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d))
  · intro Y hy
    have v := (e Y (us hy)).2
    rw [point,point,frame_pair] at v
    exact phase_bad (b := (ℓ+4)) big p one bad (mem _ hX _ (sub (us hy)))
      (low.trans (v.trans (le_abs_self _)))
  intro Y hy Z hz
  exact (j Z hz Y hy).trans ((inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr
    (polynomial_le_tower big (by omega) _ (by decide)))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The graph kernel makes the contribution of near involutions too small. Failure of the stronger trace dichotomy therefore produces a cell of small diameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable [Nontrivial E] [DecidableEq (Rot E)] {L : Finset (Rot E)}

set_option maxHeartbeats 650000 in
theorem concentrated_rows {ℓ : ℕ} (fit : ℓ+8 < 311577) (big : 6000001 ≤ t) (rank : t^2579996 ≤ finrank ℝ E)
    (p : ScalarList J K) (ne : a.Nonempty)
    (hi : invPower t (ℓ+3) ≤ meanScore a) (one : 1 ∈ L)
    (mem : ∀ U ∈ a, ∀ V ∈ a, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t ℓ J L) :
    ∃ f ⊆ a, f.Nonempty ∧ a.card ≤ 2^(20*finrank ℝ E)*f.card ∧
      ∀ Y ∈ f, ∀ Z ∈ f, separation Y Z ≤ invPower t 100/2 := by
  obtain ⟨X,x,u,sub,n,c,dir,ph,h⟩ := anchored_phase fit big rank p ne hi one mem bad
  let A := fun Y => X⁻¹*Y
  have cheap := (row_afford big rank (blade_dim (E := E))).trans
    (invPower_mono big (by omega : ℓ+4 ≤ 371000))
  have small := invPower_gain big (by omega : (ℓ+3) < (ℓ+4)) (by norm_num : (8:ℝ) ≤ 6000001)
  have margin : invPower t (ℓ+4)+2*(rowLoss (finrank ℝ E):ℝ)⁻¹*finrank ℝ (Blade E) ≤
      ‖frame (rotMean a)‖^2/4 := by
    change _ ≤ meanScore a/4
    linarith only [small.trans hi,cheap]
  obtain ⟨Y,y,w,us,m,e,z⟩ := kernel_rows n (rowLoss_pos _) (invPower_pos big (ℓ+4)).le
    point (fun U => blade (A U)) dir (fun _ _ => point_unit _) (fun _ _ => blade_unit _) margin
  have high (Z : Rot E) (hz : Z ∈ w) :
      1-bias J (Y⁻¹*Z) ≤ invPower t ((ℓ+4+100)+(ℓ+4+100)) := by
    have eq : (A Y)⁻¹*A Z = Y⁻¹*Z := by unfold A; group
    obtain ⟨low,det⟩ := z Z hz
    rw [point,point,frame_pair,← eq] at low
    rw [← eq]
    have m' : (A Y)⁻¹*A Z ∈ L := by rw [eq]; exact mem _ (sub y) _ (sub (us hz))
    exact phase_filter (z := 0) (l := ℓ) (by omega) big p one bad (ctr _ (mem _ x _ (sub y)))
      (ctr _ (mem _ x _ (sub (us hz)))) (ph _ y) (ph _ (us hz)) (h _ y _ (us hz))
      m' (low.trans (le_abs_self _)) ((row_detect big finrank_pos).trans_le det)
  obtain ⟨f,fw,good,bound,gap⟩ := scalar_part (X := Y) big rank p m
    (fun Z hz => (high Z hz).trans (invPower_mono big (by omega)))
  refine ⟨f,fw.trans (us.trans sub),good,?_,gap⟩
  refine (c.trans (Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ bound)))).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← pow_succ,← pow_succ,rowLoss,← pow_mul,
    show 4*finrank ℝ E*(3+1+1) = 20*finrank ℝ E by ring]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Apply the anchored row estimate at the original dimension. A concentrated set has at most one point per phase label. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot E)] [Nontrivial E]
  {t ℓ : ℕ} {A₀ L : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem PlaneBounds.concentration
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (fit : ℓ+8 < 311577) (big : 6000001 ≤ t) (rank : t^2579996 ≤ finrank ℝ E)
    (one : 1 ∈ L) (mem : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t ℓ J L)
    (sub : A₀ ⊆ D) (ne : A₀.Nonempty) (hi : invPower t (ℓ+3) ≤ meanScore A₀)
    (uniq : ∀ U ∈ A₀, ∀ V ∈ A₀, NearOn (U⁻¹*V) 1 (r+r) (3*((2:ℝ)^l)⁻¹) → U = V) :
    A₀.card ≤ 2^(20*finrank ℝ E+(l+3)*2) := by
  obtain ⟨F,sf,⟨X,x⟩,count,near⟩ := concentrated_rows fit big rank p.arc.scalar ne hi one
    (fun U u V v => mem U (sub u) V (sub v)) ctr bad
  let f := fun Y : F => X⁻¹*Y.val
  have c (Y : F) (_ : Y ∈ univ) : f Y ∈ C := p.diff _ (sub (sf x)) _ (sub (sf Y.property))
  have h (Y : F) (_ : Y ∈ univ) : 1/100 < bias J (f Y) :=
    close_high J ((near X x Y.val Y.property).trans (by linarith only [invPower_one big 100]))
  obtain ⟨g,num,eq⟩ := p.arc.labels c h
  have inj : Set.InjOn g (univ : Finset F) := by
    intro Y hy W hw e
    have n := eq Y hy W hw e
    unfold f at n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at n
    exact Subtype.ext (uniq _ (sf Y.property) _ (sf W.property) n)
  rw [card_image_of_injOn inj,card_univ,Fintype.card_coe] at num
  rw [pow_add]
  exact count.trans (Nat.mul_le_mul_left _ num)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The tensor square of a matrix multiplies and takes traces as expected. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

def tensorBoth (A : E →L[ℝ] E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  (TensorProduct.map A.toLinearMap A.toLinearMap).toContinuousLinearMap

theorem both_pure (A : E →L[ℝ] E) (x y : E) :
    tensorBoth A (x ⊗ₜ[ℝ] y) = A x ⊗ₜ[ℝ] A y := by
  rw [tensorBoth,LinearMap.coe_toContinuousLinearMap',TensorProduct.map_tmul]
  rfl

theorem both_mul (A B : E →L[ℝ] E) :
    tensorBoth (A*B) = tensorBoth A * tensorBoth B := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    change _ = tensorBoth A (tensorBoth B (x ⊗ₜ[ℝ] y))
    rw [both_pure,both_pure,both_pure]; rfl
  | add x y a b => rw [map_add,map_add,a,b]

theorem both_ad (V : Rot E) : tensorBoth (op V) = op (adRot V) := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x y => rw [both_pure]; rfl
  | add x y a b => rw [map_add,map_add,a,b]

theorem both_trace (A : E →L[ℝ] E) : realTr (tensorBoth A) = realTr A ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis (b.tensorProduct b),realTr_basis b,sq,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply',both_pure,inner_tmul]

theorem both_adj (A : E →L[ℝ] E) : adjoint (tensorBoth A) = tensorBoth (adjoint A) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left]
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | tmul z u =>
      rw [both_pure,both_pure,inner_tmul,inner_tmul,adjoint_inner_left,adjoint_inner_left]
    | add v w h k => rw [map_add,inner_add_right,inner_add_right,h,k]
  | add x y a b => rw [map_add,inner_add_left,inner_add_left,a,b]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Mixed tensor products and Hilbert–Schmidt pairings. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}
def rectOp (A B : E →L[ℝ] E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  (TensorProduct.map A.toLinearMap B.toLinearMap).toContinuousLinearMap

theorem rectOp_pure (A B : E →L[ℝ] E) (x y : E) :
    rectOp A B (x ⊗ₜ[ℝ] y) = A x ⊗ₜ[ℝ] B y := by
  rw [rectOp,LinearMap.coe_toContinuousLinearMap',TensorProduct.map_tmul]
  rfl

theorem rectOp_mul (A B C D : E →L[ℝ] E) :
    rectOp (A*C) (B*D) = rectOp A B * rectOp C D := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    change _ = rectOp A B (rectOp C D (x ⊗ₜ[ℝ] y))
    rw [rectOp_pure,rectOp_pure,rectOp_pure]; rfl
  | add x y a b => rw [map_add,map_add,a,b]

theorem rectOp_trace (A B : E →L[ℝ] E) : realTr (rectOp A B) = realTr A * realTr B := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis (b.tensorProduct b),realTr_basis b,realTr_basis b,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply',rectOp_pure,inner_tmul]

theorem rectOp_adj (A B : E →L[ℝ] E) : adjoint (rectOp A B) = rectOp (adjoint A) (adjoint B) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left]
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | tmul z u =>
      rw [rectOp_pure,rectOp_pure,inner_tmul,inner_tmul,adjoint_inner_left,adjoint_inner_left]
    | add v w h k => rw [map_add,inner_add_right,inner_add_right,h,k]
  | add x y a b => rw [map_add,inner_add_left,inner_add_left,a,b]

theorem rectOp_vec (A B D : E →L[ℝ] E) :
    rectOp A B (vec D) = vec (A*D*adjoint B) := by
  apply mat_injective
  rw [mat_vec]
  ext y
  apply ext_inner_right ℝ
  intro x
  rw [mat_inner,← adjoint_inner_right,rectOp_adj,rectOp_pure,← mat_inner,mat_vec,
    adjoint_inner_right]
  rfl

theorem rectOp_inner (A B C D : E →L[ℝ] E) :
    ⟪vec (rectOp A B), vec (rectOp C D)⟫ = ⟪vec A, vec C⟫ * ⟪vec B, vec D⟫ := by
  rw [vec_trace,rectOp_adj,← rectOp_mul,rectOp_trace,vec_trace,vec_trace]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A noncommutation test using two orthogonal families. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

def crossTurn (V U : Rot E) (z : E ⊗[ℝ] E) :=
  rectOp (op V) (mat z) (vec (op U))

theorem cross_eq (V U : Rot E) : crossTurn V U (point V) = point (V*U*V⁻¹) := by
  rw [crossTurn,rectOp_vec,point,point,frame,frame,map_smul,mat_vec,
    map_smulₛₗ,starRingEnd_apply,star_trivial,adj_op_inv,mul_smul_comm,vec_smul,map_mul op,map_mul op]

theorem cross_sub (V U : Rot E) (x y : E ⊗[ℝ] E) :
    ‖crossTurn V U x - crossTurn V U y‖ ≤ ‖x-y‖ := by
  rw [crossTurn,crossTurn,rectOp_vec,rectOp_vec,← vec_sub,← mul_sub,← map_sub,← map_sub,
    ← map_mul op]
  exact (vec_left_contraction (norm_op (V*U)) _).trans_eq (by rw [vec_adjoint,vec_mat])

variable [Nontrivial E]

theorem cross_near (h : ce U V ≤ 1) :
    1/2 ≤ ⟪crossTurn V U (point V),point U⟫ := by
  have c : separation (V*U*V⁻¹) U ≤ 1 := by
    rw [← separation_right V,mul_assoc _ V⁻¹,inv_mul_cancel,mul_one,separation_symm]
    exact (separation_le _ _).trans h
  have a := pow_le_pow_left₀ (norm_nonneg _) c 2
  rw [norm_sub_sq_real,point_unit,point_unit] at a
  rw [cross_eq]
  linarith

theorem cross_score (h : ce U V ≤ 1) (w : ‖x‖ ≤ 1) (p : ‖point U-x‖ ≤ 1/5)
    (q : ‖point V-z‖ ≤ 1/5) :
    1/10 ≤ ⟪vec (rectOp (op V) (mat z)),x ⊗ₜ[ℝ] vec (op U)⟫ := by
  rw [← mat_inner,mat_vec]
  have a := (real_inner_le_norm (crossTurn V U (point V)) (point U-x)).trans
    (mul_le_mul_of_nonneg_left p (norm_nonneg _))
  rw [inner_sub_right,cross_eq,point_unit] at a
  have b := (real_inner_le_norm (crossTurn V U (point V)-crossTurn V U z) x).trans
    (mul_le_mul ((cross_sub V U _ _).trans q) w (norm_nonneg _) (by norm_num))
  rw [inner_sub_left,cross_eq] at b
  have c := cross_near h
  rw [cross_eq] at c
  change 1/10 ≤ ⟪crossTurn V U z,x⟫
  linarith

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Sum of the mixed scores for two families close to orthogonal systems. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

theorem short_orthogonal_sum {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : Fin r → F) (d : ℝ) (p : ∀ i, ⟪u i,u i⟫ ≤ d)
    (q : ∀ i j, i ≠ j → ⟪u i,u j⟫ = 0) :
    ‖∑ i, u i‖^2 ≤ (r:ℝ)*d := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  have s (i : Fin r) (_ : i ∈ univ) : ⟪u i,∑ j, u j⟫ ≤ d := by
    rw [inner_sum,Finset.sum_eq_single i]
    · exact p i
    · exact fun j _ hj => q i j (Ne.symm hj)
    · simp
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum s

structure OrthogonalRows (U : Fin r → Rot E) (w : Fin r → E ⊗[ℝ] E) : Prop where
  unit : ∀ i, ‖w i‖ ≤ 1
  close : ∀ i, ‖point (U i) - w i‖ ≤ 1/5
  perp : ∀ i j, i ≠ j → ⟪w i,w j⟫ = 0

variable {U' : Fin r → Rot E} {w : Fin r → E ⊗[ℝ] E}

theorem OrthogonalRows.left_cost (h : OrthogonalRows U' w) :
    ‖∑ i, w i ⊗ₜ[ℝ] vec (op (U' i))‖^2 ≤ (r:ℝ)*dR E := by
  refine short_orthogonal_sum (fun i => w i ⊗ₜ[ℝ] vec (op (U' i))) (dR E) ?_ ?_
  · intro i
    rw [inner_tmul,real_inner_self_eq_norm_sq,vec_trace,adj_op_inv,← map_mul op,
      inv_mul_cancel,map_one,realTr_one]
    exact mul_le_of_le_one_left (dR_nonneg _) (pow_le_one₀ (norm_nonneg _) (h.unit i))
  · intro i j ne
    rw [inner_tmul,h.perp i j ne,zero_mul]

theorem OrthogonalRows.right_cost (h : OrthogonalRows U' w) :
    ‖∑ i, vec (rectOp (op (U' i)) (mat (w i)))‖^2 ≤ (r:ℝ)*dR E := by
  apply short_orthogonal_sum
  · intro i
    rw [rectOp_inner,vec_mat,real_inner_self_eq_norm_sq (w i),vec_trace,adj_op_inv,
      ← map_mul op,inv_mul_cancel,map_one,realTr_one]
    exact mul_le_of_le_one_right (dR_nonneg _) (pow_le_one₀ (norm_nonneg _) (h.unit i))
  · intro i j ne
    rw [rectOp_inner,vec_mat,vec_mat,h.perp i j ne,mul_zero]

theorem OrthogonalRows.not_commuting [Nontrivial E] {V' : Fin r → Rot E}
    {z : Fin r → E ⊗[ℝ] E} (h : OrthogonalRows U' w) (k : OrthogonalRows V' z)
    (big : 10*dR E < r) (c : ∀ i j, ce (U' i) (V' j) ≤ 1) : False := by
  let A := ∑ i, w i ⊗ₜ[ℝ] vec (op (U' i))
  let B := ∑ j, vec (rectOp (op (V' j)) (mat (z j)))
  have p : ⟪B,A⟫ ≤ r*dR E := by
    have u : ‖A‖^2 ≤ r*dR E := h.left_cost
    have v : ‖B‖^2 ≤ r*dR E := k.right_cost
    exact (real_inner_le_norm B A).trans (by nlinarith [sq_nonneg (‖B‖-‖A‖)])
  have m : (r:ℝ)*(r*(1/10:ℝ)) ≤ ⟪B,A⟫ := by
    have b (j : Fin r) (_ : j ∈ univ) :
        r*(1/10:ℝ) ≤ ⟪vec (rectOp (op (V' j)) (mat (z j))),A⟫ := by
      unfold A
      rw [inner_sum]
      have a := sum_le_sum (s := (univ : Finset (Fin r)))
        fun i _ => cross_score (c i j) (h.unit i) (h.close i) (k.close j)
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using a
    unfold B
    rw [sum_inner]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum b
  have rp : (0:ℝ) < r := lt_trans (by have := dR_pos (E := E); positivity) big
  linarith [mul_lt_mul_of_pos_left big rp]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A family with small averages cannot have all projections onto a small space large. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

variable {I : Type} {s : Finset I} {f : I → E} {m : ℕ}
open scoped Classical

def SmallAverages (m : ℕ) (s : Finset I) (f : I → E) : Prop :=
  ∀ a ⊆ s, m ≤ a.card → ‖∑ i ∈ a, f i‖ ≤ (a.card:ℝ) / 6

omit [FiniteDimensional ℝ E] in
theorem SmallAverages.at_centre (h : SmallAverages m s f) (a : Finset I) (sub : a ⊆ s)
    (size : m ≤ a.card) (nonempty : a.Nonempty) (P : Submodule ℝ E)
    [P.HasOrthogonalProjection] (i : I)
    (w : ∀ k ∈ a, ‖P.starProjection (f i) - P.starProjection (f k)‖ ≤ 1/40) :
    ‖P.starProjection (f i)‖ ≤ 1/5 := by
  have v := (norm_sum_le a (fun k => P.starProjection (f i)-P.starProjection (f k))).trans
    (sum_le_sum w)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ,
    ← map_sum] at v
  have t := (P.starProjection.le_opNorm (∑ k ∈ a, f k)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le).trans (h a sub size))
  have b := (norm_le_norm_sub_add ((a.card:ℝ) • P.starProjection (f i))
    (P.starProjection (∑ k ∈ a, f k))).trans (add_le_add v t)
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at b
  have r : (0:ℝ) < a.card := by exact_mod_cast card_pos.mpr nonempty
  exact le_of_mul_le_mul_left (by linarith) r

theorem SmallAverages.project (h : SmallAverages m s f) (u : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (P : Submodule ℝ E) (size : 2^(7*finrank ℝ P)*m < s.card) :
    ∃ i ∈ s, ‖P.starProjection (f i)‖ ≤ 1/5 := by
  let g := fun i => P.orthogonalProjectionOnto (f i)
  have small (i : I) (hi : i ∈ s) : ‖g i‖ ≤ 1 :=
    (P.orthogonalProjectionOnto.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) P.orthogonalProjectionOnto_norm_le).trans (u i hi))
  obtain ⟨t,ts,p,q⟩ := net_exists s g (by norm_num : (0:ℝ) ≤ 1/40)
  have k := ball_count (l := 7) t g (by norm_num : (0:ℝ) < 1/80)
    (by norm_num : (1:ℝ)+1/80 ≤ 2^7*(1/80)) (fun _ hi => small _ (ts hi))
    (fun _ hi _ hj ne => (by norm_num : (1:ℝ)/80+1/80 ≤ 1/40).trans (p _ hi _ hj ne).le)
  let F := fun i => s.filter fun l => ‖g i-g l‖ ≤ 1/40
  have sub : s ⊆ t.biUnion F := by
    intro l hl
    obtain ⟨i,hi,c⟩ := q _ hl
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hl,(norm_sub_rev _ _).le.trans c⟩⟩
  have rich : ∃ i ∈ t, m < (F i).card := by
    by_contra! bad
    have many := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum bad))
    rw [sum_const,smul_eq_mul] at many
    exact size.not_ge (many.trans (Nat.mul_le_mul_right _ k))
  obtain ⟨i,hi,b⟩ := rich
  refine ⟨i,ts hi,h.at_centre (F i) (filter_subset _ _) b.le
    (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b)) P i ?_⟩
  intro j hj
  have c : ‖g i-g j‖ ≤ 1/40 := (mem_filter.mp hj).2
  exact c

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
