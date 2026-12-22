/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotBalancedAdjoint
public import PowerGap.IntervalPilotCoreCluster
public import PowerGap.IntervalPilotDiscReturnTail
public import PowerGap.IntervalPilotKernelCost
public import PowerGap.IntervalPilotRotationMean
public import PowerGap.IntervalPilotWeightedDerivative
public import PowerGap.PilotPrelude

/-! A cell of almost projective scalars has small ordinary diameter after recording just one complex number per label. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1200000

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The phase restriction costs less than one row selection. This statement counts labels, with no restriction on their ambient type. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1500000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem phase_cell {I : Type} {s : Finset I} {d : ℕ} (big : 6000001 ≤ t)
    (rank : t^287396 ≤ d) (ne : s.Nonempty) (f : I → ℂ) (bd : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ rowLoss d*u.card ∧
      ∀ i ∈ u, ∀ j ∈ u, ‖f i-f j‖ ≤ ((2:ℝ)^(t^4))⁻¹ := by
  obtain ⟨u,sub,n,c,q⟩ := complex_cell ne f bd (t^4)
  have a : t^4 ≤ d := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans rank
  have b : t ≤ t^4 := Nat.le_self_pow (by decide) _
  exact ⟨u,sub,n,c.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (show (t^4+3)*2 ≤ 4*d by omega))),q⟩

theorem scalar_part [Nontrivial E] (big : 6000001 ≤ t)
    (rank : t^287396 ≤ finrank ℝ E) (p : ScalarList J K) (ne : a.Nonempty)
    (high : ∀ Y ∈ a, 1-bias J (X⁻¹*Y) ≤ invPower t 204) :
    ∃ u ⊆ a, u.Nonempty ∧ a.card ≤ rowLoss (finrank ℝ E)*u.card ∧
      ∀ Y ∈ u, ∀ Z ∈ u, separation Y Z ≤ invPower t 100/2 := by
  obtain ⟨u,sub,n,c,q⟩ := phase_cell big rank ne
    (fun Y => rotTrace J (X⁻¹*Y)) (fun _ _ => rotTrace_bound p _)
  refine ⟨u,sub,n,c,fun Y y Z z => ?_⟩
  have h := phase_diameter big p (high Y (sub y)) (high Z (sub z)) (q Y y Z z)
  rwa [separation_left] at h

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! First retain a common projection on a direction, then choose an anchor with many positive pairings. The common projection still controls every smaller cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An anchor forces approximate involutions with aligned square phases. Retaining a cell preserves a common projection against the original mean. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1500000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable [Nontrivial E] [DecidableEq (Rot E)] {L : Finset (Rot E)}

theorem anchored_phase {ℓ : ℕ} (fit : ℓ+8 < 4510) (big : 6000001 ≤ t) (rank : t^287396 ≤ finrank ℝ E)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The graph kernel makes the contribution of near involutions too small. Failure of the stronger trace dichotomy therefore produces a cell of small diameter. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1500000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable [Nontrivial E] [DecidableEq (Rot E)] {L : Finset (Rot E)}

set_option maxHeartbeats 650000 in
theorem concentrated_rows {ℓ : ℕ} (fit : ℓ+8 < 4510) (big : 6000001 ≤ t) (rank : t^287396 ≤ finrank ℝ E)
    (p : ScalarList J K) (ne : a.Nonempty)
    (hi : invPower t (ℓ+3) ≤ meanScore a) (one : 1 ∈ L)
    (mem : ∀ U ∈ a, ∀ V ∈ a, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t ℓ J L) :
    ∃ f ⊆ a, f.Nonempty ∧ a.card ≤ 2^(20*finrank ℝ E)*f.card ∧
      ∀ Y ∈ f, ∀ Z ∈ f, separation Y Z ≤ invPower t 100/2 := by
  obtain ⟨X,x,u,sub,n,c,dir,ph,h⟩ := anchored_phase fit big rank p ne hi one mem bad
  let A := fun Y => X⁻¹*Y
  have cheap := (row_afford big rank (blade_dim (E := E))).trans
    (invPower_mono big (by omega : ℓ+4 ≤ 6950))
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A large score against a fixed net supplies a new starting word. The diameter alternative is impossible because each short translate would have a distinct image in the net. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1500000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem new_start {ℓ : ℕ} (fit : ℓ+8 < 4510) (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^287209)
    (hi : invPower t (ℓ+3) ≤ meanScore a) :
    HigherStart t ℓ J ((relatives S R)^(6*orbitLength t q j)) := by
  let := Ready.nontrivial p
  by_contra bad
  have mem (U : Rot E) (u : U ∈ a) (V : Rot E) (v : V ∈ a) :
      U⁻¹*V ∈ (relatives S R)^(6*orbitLength t q j) := by
    rw [show 6*orbitLength t q j=3*orbitLength t q j+3*orbitLength t q j by omega,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) (o.words (sub u))) (o.words (sub v))
  obtain ⟨f,sf,fn,large,diam⟩ := concentrated_rows fit big p.rank p.units ne hi
    (one_mem_pow (Ready.has_one p)) mem (fun _ v => word_central p.left v) bad
  obtain ⟨s,ss,ap,more⟩ := Sampling.stair_letters p d j
  have gap : 4*fixedFine t ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 6000001).trans (power_big big 300001 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big (t^32))).trans (invPower_mono big (by decide))
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count (A := id) ap (o.apart.restrict (sf.trans sub))
      diam (last_room big (t^32)) gap ?_
    intro y hy X hx
    apply o.net.covers
    refine pow_subset_pow_right (Ready.has_one p)
      (show orbitLength t q j+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add]
    exact mul_mem_mul (ss hy) (o.words (sub (sf hx)))
  have z := (cost.trans price).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_add] at z
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fn.card_pos).not_ge z

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The first ascent pays for the graph argument as well. The second ascent starts again from its own net, so the bit costs from the two runs do not multiply. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1500000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem charge_budget (big : 6000001 ≤ t) {d w i z u : ℕ} (dp : 0 < d)
    (large : 4 ≤ i) (slack : z+(i+1) < u)
    (small : n ≤ rounds t w) (fit : (w+42)*800 ≤ z*799) :
    charges t (2*(d*t^i)) n+20*d ≤ d*t^u := by
  have p : 0 < t := by omega
  have k : 2*(d*t^i)+t^4 ≤ d*t^(i+1) := by
    have y := (Nat.pow_le_pow_right p large).trans
      (Nat.le_mul_of_pos_left _ dp)
    rw [pow_succ' t i,mul_left_comm d t]
    exact le_trans (by omega : 2*(d*t^i)+t^4 ≤ 3*(d*t^i))
      (Nat.mul_le_mul_right _ (by omega))
  have m := (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans (rounds_length big fit)
  have c : charges t (2*(d*t^i)) n ≤ d*t^(z+(i+1)) := by
    refine (Nat.le_add_right _ (t^4)).trans ?_
    rw [charges_id]
    refine (Nat.mul_le_mul m k).trans ?_
    rw [mul_left_comm,← pow_add]
  have e : 20*d ≤ d*t^1 := by rw [pow_one,mul_comm 20]; exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.add_le_add c e).trans ((Nat.left_distrib d _ _).symm.le.trans
    (Nat.mul_le_mul_left _ (power_add (by omega) slack (by omega))))

theorem orbit_budget (big : 6000001 ≤ t) {d w : ℕ} (base : t^287396 ≤ d)
    (small : n ≤ rounds t w) (fit : (w+42)*800 ≤ 1200*799) :
    charges t (2*(d*t^285399)) n+20*d ≤ d*t^287209 :=
  charge_budget big ((pow_pos (by omega : 0 < t) _).trans_le base) (by decide) (by decide) small fit

theorem restart_cost (big : 6000001 ≤ t) {d w : ℕ} (base : t^287396 ≤ d)
    (small : n ≤ rounds t w) (fit : (w+42)*800 ≤ 1200*799) :
    charges t (2*(d*t^285399)) n+1 ≤ d*t^287209 := by
  have p : 0 < d := (pow_pos (by omega : 0 < t) _).trans_le base
  exact (Nat.add_le_add_left (by omega : 1 ≤ 20*d) _).trans (orbit_budget big base small fit)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A nonterminal ascent only has to reach the threshold for the next trace exponent. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem odds_threshold (big : 6000001 ≤ t) {x : ℝ} {w ℓ s : ℕ}
    (fit : s ≤ w+(ℓ+2))
    (gain : ((1999/1000)^rounds t w*invPower t s)*(1-x) ≤ x) :
    invPower t (ℓ+3) ≤ x := by
  have r : invPower t (ℓ+2) ≤ (1999/1000)^rounds t w*invPower t s := by
    refine le_trans ?_ (mul_le_mul (rounds_growth t w).le (invPower_mono big fit)
      (invPower_pos big _).le (by positivity))
    rw [invPower,invPower,← power_mul t w (ℓ+2),mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]
  by_contra! z
  have k : x < 1/2 := z.trans_le ((invPower_tiny big (by omega)).trans (by norm_num))
  have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-x by linarith only [k])
    (invPower_pos big (ℓ+2)).le
  have b := (mul_le_mul_of_nonneg_right r (show 0 ≤ 1-x by linarith only [k])).trans gain
  linarith only [a,b,z,invPower_gain big (by omega : ℓ+2 < ℓ+3) (by norm_num : (2:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The first ascent uses the common signed trace of all conjugates and a smaller number of steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem opening_fee {v : ℕ} (top : v ≤ 6316) (e : ℕ) :
    (openGain e v+42)*800 ≤ (openGain e v+180)*799 := by have := openIndex_range e; unfold openGain; omega

theorem opening_budget (big : 6000001 ≤ t) {d v : ℕ} (base : t^287396 ≤ d)
    (low : openIndex e+2 ≤ v) (top : v ≤ 6316) (small : n ≤ rounds t (openGain e v)) :
    charges t (2*(d*t^(openPrice e v))) n+20*d ≤ d*t^287199 := by
  have dp := (pow_pos (by omega : 0 < t) _).trans_le base
  have := openIndex_range e
  exact charge_budget big dp (by unfold openPrice; omega)
    (by unfold openPrice openGain; omega) small (opening_fee top e)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A common reserve for the conjugated powers and all the words used to round products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1500000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

def arcReach (t L : ℕ) := L*(t^300006)

theorem arc_slack (big : 6000001 ≤ t) :
    t^300006 * (coreM t * coreH t) ≤ arcLength t := by
  have v := polynomial_le_tower big (by decide : 300006 ≤ 10000000) 4 (by decide)
  unfold tower at v
  have z : t^300006 ≤ 2^(t^4) := by exact_mod_cast v
  refine (Nat.mul_le_mul_right _ z).trans ?_
  rw [coreM,coreH,arcLength,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := power_add (by omega : 2 ≤ t) (by decide : 45 < 61) (by decide : 60 < 61)
  exact (Nat.add_le_add_left h _).trans (power_add (by omega) (by decide) (by decide))

variable [Finite I] [DecidableEq (Rot E)]

theorem Ready.arc_access (p : Ready big i h S R J K) (q : ℕ) (step : j ≤ n) :
    CoreAccess ((relatives S R)^gapSpan t q n) J (coreH t) (coreM t)
      ((relatives S R)^arcReach t (orbitLength t q j)) := by
  intro k hk W w
  rw [← pow_mul] at w
  refine ⟨word_central p.left w,?_⟩
  intro u hu
  have f := pow_mem_pow (n := u) w
  rw [← pow_mul] at f
  refine pow_subset_pow_right (Ready.has_one p) ?_ f
  unfold arcReach gapSpan
  have f₁ : k*u ≤ coreM t*(2*coreH t) := Nat.mul_le_mul hk (by simpa using hu)
  have f₂ : t^300006*(k*u) ≤ 2*arcLength t := by
    refine (Nat.mul_le_mul_left _ f₁).trans ?_
    rw [mul_left_comm (coreM t),mul_left_comm (t^300006)]
    exact Nat.mul_le_mul_left _ (arc_slack big)
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul ((length_mono t q step).trans (Nat.le_mul_of_pos_left _ (by decide)))
    (f₂.trans (Nat.le_mul_of_pos_left _ (by have := openingPowers_two big;omega)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A single short-word ball includes all the translated comparisons, also for powers of the orbit seed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1500000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] in
theorem arc_include (big : 6000001 ≤ t) (one : 1 ∈ D) (le : n ≤ L*t^300004)
    (p : U ∈ D^n) : U ∈ D^arcReach t L :=
  pow_subset_pow_right one (le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by omega : 0 < t) (by decide : 300004 ≤ 300006)))) p

omit [FiniteDimensional ℝ E] in
theorem arc_diff (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D) (le : n ≤ 32*L)
    (p : U ∈ D^n) (v : V ∈ D^n) : U⁻¹*V ∈ D^arcReach t L := by
  have a := mul_mem_mul (word_inv sym p) v
  rw [← pow_add] at a
  have u : 64 ≤ t^300004 := le_trans (by omega : 64 ≤ t) (Nat.le_self_pow (by decide) _)
  exact arc_include big one (le_trans (by omega : n+n ≤ 64*L)
    ((mul_comm _ _).le.trans (Nat.mul_le_mul_left _ u))) a

omit [FiniteDimensional ℝ E] in
theorem arc_twist (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (p : U ∈ D^n) (v : V ∈ D^n) (w : W ∈ D^m)
    (ln : n ≤ 32*L) (lm : m ≤ L*t^300002) :
    W⁻¹*(U⁻¹*V)*W ∈ D^arcReach t L := by
  have a := mul_mem_mul (mul_mem_mul (word_inv sym w) (mul_mem_mul (word_inv sym p) v)) w
  rw [← pow_add,← pow_add,← pow_add] at a
  have h : 64 ≤ t^300002 := le_trans (by omega : 64 ≤ t) (Nat.le_self_pow (by decide) _)
  have u := Nat.mul_le_mul_left L h
  have s := Nat.mul_le_mul_left L (power_add (by omega : 2 ≤ t)
    (by decide : 300002 < 300003) (by decide : 300002 < 300003))
  have r := Nat.mul_le_mul_left L (power_add (by omega : 2 ≤ t)
    (by decide : 300002 < 300004) (by decide : 300003 < 300004))
  rw [mul_add] at s r
  exact arc_include big one (by omega) a

omit [FiniteDimensional ℝ E] in
theorem arc_power_twist (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (p : U ∈ D^L) (v : V ∈ D^L) (w : W ∈ D^L) (lt : j < t^300001) :
    ((turn W U)^j)⁻¹ * ((turn W U)⁻¹ * turn W V) * (turn W U)^j ∈ D^arcReach t L := by
  have r := turn_word sym w p
  have a := pow_mem_pow (n := j) r
  rw [← pow_mul] at a
  refine arc_twist big one sym r (turn_word sym w v) a (by omega) ?_
  rw [show (L+L+L)*j = L*(3*j) by ring,pow_succ' t 300001]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) lt.le)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Once phases agree, nearness to the identity survives conjugation and implies small normalized distance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1200000

theorem NearOn.pull (a : NearOn V 1 r η) (U : Rot E) :
    NearOn (U⁻¹*V*U) 1 r η := by
  obtain ⟨P,g,p⟩ := a
  refine ⟨P.map (op U⁻¹).toLinearMap,(finrank_map_le _ _).trans g,?_⟩
  intro x hx
  have h : U x ∈ Pᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro y hy
    have w := (mem_orthogonal _ _).mp hx (op U⁻¹ y)
      (show op U⁻¹ y ∈ P.map (op U⁻¹).toLinearMap from ⟨y,hy,rfl⟩)
    rw [← adj_op_inv,adjoint_inner_left] at w
    exact w
  have f := p (U x) h
  rw [U.norm_map] at f
  change ‖U.symm (V (U x)) - x‖ ≤ _
  rwa [← U.norm_map (_ - _),map_sub,U.apply_symm_apply]

variable [Nontrivial E]

theorem close_high (J : E →L[ℝ] E) (p : separation U V ≤ 1) :
    1/100 < bias J (U⁻¹*V) := by
  have a := pow_le_pow_left₀ (norm_nonneg _) p 2
  rw [norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at a
  exact lt_of_lt_of_le (by linarith only [a]) (real_le_bias J _)

theorem NearOn.frame_close (a : NearOn (U⁻¹*V) 1 r η) (nn : 0 ≤ η)
    (ep : 0 ≤ ε) (small : 8*r + 2*dR E*η^2 ≤ dR E*ε^2) :
    separation U V ≤ ε := by
  have f := a.energy nn
  rw [vec_scale] at f
  apply le_of_sq_le_sq _ ep
  rw [← separation_left U⁻¹,inv_mul_cancel,separation_symm,separation_eq,map_one]
  exact le_of_mul_le_mul_left (f.trans small) dR_pos

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A contraction pointwise almost fixed by a short family of products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1200000

variable [Nontrivial E] [DecidableEq (Rot E)]

theorem core_contraction (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (short : ∀ k ≤ m, ∀ V ∈ C^k, ‖vec (op V-1)‖^2 ≤ a) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ a ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  by_contra! bad
  have descend (k : ℕ) (le : k ≤ m) : ∃ A : E →L[ℝ] E,
      ‖A‖ ≤ 1 ∧ ‖vec A‖^2 + k*δ^2/4 ≤ finrank ℝ E ∧
      ∀ j : ℕ, j+k ≤ m → ∀ V ∈ C^j, ‖vec (op V*A-1)‖^2 ≤ a := by
    induction k with
    | zero =>
      refine ⟨1,opNorm_le_bound _ zero_le_one (fun x => by simp),by simp [vec_id_sq],?_⟩
      intro j h V v
      rw [mul_one]
      exact short j (by omega) V v
    | succ k ih =>
      obtain ⟨A,f,p,q⟩ := ih (by omega)
      have g := q 0 (by omega) 1 (by rw [pow_zero,Finset.mem_one])
      rw [map_one,one_mul] at g
      obtain ⟨V,v,d⟩ := bad A f g
      rw [sub_mul,one_mul] at d
      have i := blend_save V A pos (d.trans_le (norm_lt_vec _))
      refine ⟨blend (op V*A) A,?_,?_,?_⟩
      · rw [blend,norm_smul,Real.norm_of_nonneg (by norm_num)]
        have r := (norm_add_le (op V*A) A).trans (add_le_add (mul_small (norm_op V) f) f)
        linarith only [r]
      · rw [Nat.cast_succ]
        linarith only [p,i]
      intro j hj W w
      refine blend_step _ _ _ ?_ (q j (by omega) W w)
      rw [← mul_assoc,← map_mul]
      exact q (j+1) (by omega) _ (by rw [pow_succ]; exact mul_mem_mul w v)
  obtain ⟨A,_,p,_⟩ := descend m le_rfl
  linarith only [p,many,sq_nonneg ‖vec A‖]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A simultaneous contraction for every aligned word in a controlled set. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1200000

variable [Nontrivial E] [DecidableEq (Rot E)]

theorem CoreAccess.stable (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε η δ H m r)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η)) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ 10*r ∧
      ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  have short (k : ℕ) (hk : k ≤ m) (V : Rot E) (hv : V ∈ C^k) :
      ‖vec (op V-1)‖^2 ≤ 10*r := by
    have nw := (p.words s b z.powers z.nn z.tiny z.few z.scale z.room z.dim base hk hv).2
    have pn := z.scale
    apply (nw.energy (by positivity)).trans
    have w : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
      refine le_trans ?_ z.walk
      gcongr
    linarith only [w]
  exact core_contraction z.tol z.many short

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
