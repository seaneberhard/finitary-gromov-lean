/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CornerCost
public import PowerGap.IntervalPilotBalancedPieces
public import PowerGap.IntervalPilotFlatPair
public import PowerGap.IntervalPilotRecord
public import PowerGap.IntervalPilotTripleTerms
public import PowerGap.PilotPrelude

/-! The second sampling term still needs only one factor of the dimension ratio. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d θ a u v y z : ℝ}

theorem incident_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (z₀ : 0 ≤ z) (v₀ : 0 ≤ v)
    (h : 2*(a*(10^20*(2*θ)+100*θ)+u*(10^20*(10^20*1+100)+100)+y+z+v) ≤ d) :
    2*(a*(10^20*(2*(θ*c))+100*(θ*c))+u*(10^20*(10^20*1+100*c)+100*c)+y*c+z+v) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right z₀ p,
    le_mul_of_one_le_right v₀ p]

theorem incident_scale {j : ℝ} (p : 1 ≤ c) (h : 16*j^5 ≤ θ^4) (tp : 0 < θ) :
    j^5*(2*(θ⁻¹*c))^4 ≤ c^5 := by
  have r : 16*j^5*(θ⁻¹)^4 ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos tp 4),one_mul]
    exact h
  calc
    _ = 16*j^5*(θ⁻¹)^4*c^4 := by ring
    _ ≤ c^4 := mul_le_of_le_one_left (by positivity) r
    _ ≤ c^5 := pow_le_pow_right₀ p (by decide)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The rescaling by the dimension ratio in the six-term estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d θ a u v y z z' : ℝ}

theorem sixth_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (z₀ : 0 ≤ z) (z'₀ : 0 ≤ z') (v₀ : 0 ≤ v)
    (h : 2*(a*(10^20*(2*θ)+100*θ)+u*(10^20*(10^20*1+100)+100)+y+z+z'+v) ≤ d) :
    2*(a*(10^20*(2*(θ*c))+100*(θ*c))+u*(10^20*(10^20*1+100*c)+100*c)+y*c+z+z'+v) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right z₀ p,le_mul_of_one_le_right z'₀ p,
    le_mul_of_one_le_right v₀ p]

variable {n : ℝ}

theorem seventh_scale (p : 0 < d) (dim : d ≤ n) (tp : 0 ≤ θ) :
    n^6*θ^7 ≤ d^6*(θ*samplingScale n d)^7 := by
  have a := samplingScale_one p dim
  have b := pow_le_pow_right₀ a (by decide : 6 ≤ 7)
  have e : d^6*(samplingScale n d)^6 = n^6 := by
    rw [samplingScale,← mul_pow,mul_div_cancel₀ _ p.ne']
  rw [← e,mul_pow θ,mul_right_comm (d^6),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Move the common dimension multiplier outside the three leading error estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d θ a u v y z z' z'' : ℝ}

theorem seventh_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (z'₀ : 0 ≤ z') (z''₀ : 0 ≤ z'') (v₀ : 0 ≤ v)
    (h : 2*(a*(10^20*(2*θ)+100*θ)+u*(10^20*(10^20*1+100)+100)+y+z+z'+z''+v) ≤ d) :
    2*(a*(10^20*(2*(θ*c))+100*(θ*c))+u*(10^20*(10^20*1+100*c)+100*c)+y*c+z*c+z'+z''+v) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right z''₀ p,le_mul_of_one_le_right z'₀ p,
    le_mul_of_one_le_right v₀ p]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Power arithmetic and the short list budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000

variable {t i j k : ℕ}

def power (t k : ℕ) : ℝ := ↑(t^k : ℕ)

theorem power_mul (t i j : ℕ) : power t i * power t j = power t (i+j) := by
  simp only [power,pow_add,Nat.cast_mul]

theorem power_mono (big : 6000001 ≤ t) (ij : i ≤ j) : power t i ≤ power t j :=
  Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) ij)

theorem power_pos (big : 6000001 ≤ t) (j : ℕ) : 0 < power t j := by
  have p : 0 < t := by omega
  unfold power
  positivity

theorem power_one (big : 6000001 ≤ t) (j : ℕ) : 1 ≤ power t j := by
  simpa [power] using power_mono big (Nat.zero_le j)

theorem power_big (big : 6000001 ≤ t) (j : ℕ) (jp : 1 ≤ j) :
    6000001 ≤ power t j := by
  have h : (6000001:ℝ) ≤ power t 1 := by
    unfold power
    rw [pow_one]
    exact_mod_cast big
  exact h.trans (power_mono big jp)

theorem power_gain (big : 6000001 ≤ t) (ij : i < j) {x : ℝ} (le : x ≤ 6000001) :
    x * power t i ≤ power t j := by
  refine (mul_le_mul_of_nonneg_right (le.trans (power_big big 1 le_rfl))
    (power_pos big i).le).trans ?_
  rw [power_mul]
  exact power_mono big (by omega)

theorem sample_fit (big : 6000001 ≤ t) (ord : j ≤ t^65) :
    (j:ℝ)*(2 / power t 287264) ≤ 2 / power t 287199 := by
  rw [← mul_div_assoc,div_le_div_iff₀ (power_pos big _) (power_pos big _),
    mul_comm _ (2:ℝ),mul_assoc]
  have h : (j:ℝ) ≤ power t 65 := Nat.cast_le.mpr ord
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h
    (power_pos big _).le).trans_eq (power_mul _ _ _)) (by norm_num)

theorem slot_power (t i j : ℕ) : (power t i)^j = power t (i*j) := by
  simp only [power,pow_mul,Nat.cast_pow]

theorem power_gain_two (big : 6000001 ≤ t) (ij : i+2 ≤ j) {x : ℝ} (le : x ≤ 6000001^2) :
    x * power t i ≤ power t j := by
  refine (mul_le_mul_of_nonneg_right (le.trans (pow_le_pow_left₀
    (by norm_num) (power_big big 1 le_rfl) 2)) (power_pos big i).le).trans ?_
  rw [slot_power,power_mul]
  exact power_mono big (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A movement bound for a tensor gives a commutator bound for its marginal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 1200000
variable {X I D E : Type} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {t i h : ℕ} {big : 6000001 ≤ t}
  {L : Type} [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}
  {J K : E →L[ℝ] E}

def moves {Y : Type} (s : Finset Y) (A : Y → Rot E) (v : X → E) (ε : ℝ) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (c : OrthonormalBasis X ℝ F),
    ∀ y ∈ s, ∃ W : Rot F, 2*‖pack c v-congrIsometry (A y) W (pack c v)‖ ≤ ε

omit [DecidableEq (Rot E)] in
theorem moves.comm {Y : Type} {u : Finset Y} {A : Y → Rot E} {v : X → E} {ε : ℝ}
    (a : moves u A v ε) (norm : ∑ x, ‖v x‖^2 ≤ 1) :
    Fixed u A (mat (raw v)) ε := by
  intro y hy
  obtain ⟨F,_,_,_,b,z⟩ := a
  obtain ⟨W,q⟩ := z y hy
  rw [← pack_cov b]
  refine (marginal_comm ?_ (A y) W).trans q
  apply le_of_sq_le_sq _ zero_le_one
  rwa [pack_norm,one_pow]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The original tensor is nearly fixed at a precision that pays for the full array of coordinates. The probe record uses fewer than the available bits. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000

variable {t j d i h : ℕ}

theorem tower_mono (big : 6000001 ≤ t) {a b : ℕ} (ab : a ≤ b) :
    tower t a ≤ tower t b :=
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) ab)

theorem array_size (big : 6000001 ≤ t) (dim : d ≤ t^300001) (ord : j ≤ t^20530) :
    (d:ℝ)^j ≤ tower t 20540 := by
  refine (pow_le_pow_left₀ (by positivity) (projected_dim big dim 3 (by decide)) j).trans ?_
  refine (pow_le_pow_right₀ (tower_one _ _) ord).trans ?_
  unfold tower
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) (by decide))

theorem sample_change_cost (big : 6000001 ≤ t) (dim : d ≤ t^300001) (ord : j ≤ t^20530)
    {ε : ℝ} (small : ε ≤ (tower t 20550)⁻¹) :
    ((d:ℝ)^j)^2 * (ε + (d:ℝ)^j*j*(tower t 20550)⁻¹) ≤ (tower t 4)⁻¹ := by
  let R := tower t 20540
  have p : 1 ≤ R := tower_one _ _
  have k : 2 ≤ R := le_trans (by norm_num) (tower_big big 20540 (by decide))
  have c : tower t 4 ≤ R := tower_mono big (by decide)
  have a : (d:ℝ)^j ≤ R := array_size big dim ord
  have b : (j:ℝ) ≤ R :=
    (Nat.cast_le.mpr ord).trans (polynomial_le_tower big (by decide) _ (by decide))
  have z := tower_pos t 20550
  have z' := tower_pos t 4
  have r : 0 < R := by linarith
  have m : (d:ℝ)^j*j ≤ R^2 :=
    (mul_le_mul a b (by positivity) r.le).trans_eq (sq _).symm
  calc
    _ ≤ ((d:ℝ)^j)^2 * ((tower t 20550)⁻¹ + R^2*(tower t 20550)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add small
        (mul_le_mul_of_nonneg_right m (by positivity))) (by positivity)
    _ ≤ R^2*((tower t 20550)⁻¹ + R^2*(tower t 20550)⁻¹) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 2) (by positivity)
    _ ≤ R^5*(tower t 20550)⁻¹ := by
      rw [← one_add_mul,← mul_assoc]
      have q : 1+R^2 ≤ R^3 := by
        nlinarith only [one_le_pow₀ p (n := 2),mul_le_mul_of_nonneg_right k (sq_nonneg R)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans_eq (pow_add R 2 3).symm)
        (by positivity)
    _ ≤ _ := by
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ z z',one_mul]
      exact (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ R^5)).trans
        ((pow_succ R 5).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem probe_cost (big : 6000001 ≤ t) (ord : j ≤ t^20530) :
    (t^9+3)*((j*t^67570)*d) ≤ d*t^287368 := by
  have tp : 1 ≤ t := by omega
  have a : t^9+3 ≤ t^10 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  rw [← mul_assoc, mul_comm _ d]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul a (Nat.mul_le_mul_right _ ord)).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem probe_cost_pair {m : ℕ} (big : 6000001 ≤ t) (ord : j*t^m ≤ t^287339) :
    (t^9+3)*((j*t^m)*d) ≤ d*t^287368 := by
  have tp : 1 ≤ t := by omega
  have a : t^9+3 ≤ t^10 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  rw [← mul_assoc, mul_comm _ d]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul a ord).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem test_small (big : 6000001 ≤ t) (hi : i < stageCount t) (h₀ : h ≤ 2) :
    blockTrack t i h*tower t 20760 ≤ (tower t 20550)⁻¹ := by
  let B := tower t 20835
  have bp : 1 ≤ B := tower_one _ _
  have p := (block_δ big i).le.trans (block_base big i h)
  have a := stepError_hold (le_trans (by norm_num) (tower_big big 20835 (by decide)))
    (block_δ big i).le (block_limit big i) h₀
  have b : 20*B^6*blockTrack t i h ≤ 1 :=
    a.2.trans ((stageCount_range big hi).2.trans (by norm_num))
  rw [← one_div,le_div_iff₀ (tower_pos _ _),mul_assoc,mul_comm]
  refine (mul_le_mul_of_nonneg_right ?_ p).trans b
  calc
    _ ≤ B*B := mul_le_mul (tower_mono big (by decide)) (tower_mono big (by decide))
      (tower_pos _ _).le (zero_le_one.trans bp)
    _ ≤ B^6 := by rw [← sq]; exact pow_le_pow_right₀ bp (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A variational bound for adjoining a projection that moves a fresh direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

def energy (S A : E →L[ℝ] E) :=
  ‖vec (1-A)‖^2 + ⟪vec (S*A),vec A⟫

theorem energy_sum {D : Type} [Fintype D] (b : OrthonormalBasis D ℝ E) (S A : E →L[ℝ] E) :
    energy S A = ∑ i, (‖b i - A (b i)‖^2 + ⟪S (A (b i)),A (b i)⟫) := by
  rw [energy,vec_norm b,pair_inner b,mat_vec,mat_vec,sum_add_distrib]
  rfl

theorem energy_zero (S : E →L[ℝ] E) : energy S 0 = finrank ℝ E := by
  rw [energy_sum (stdOrthonormalBasis ℝ E)]
  simp [Orthonormal.norm_eq_one (stdOrthonormalBasis ℝ E).orthonormal]

theorem unit_basis (p : ‖x‖ = 1) :
    ∃ (u : Finset E) (b : OrthonormalBasis u ℝ E) (j : u), b j = x := by
  have ortho : Orthonormal ℝ ((↑) : ({x} : Set E) → E) := by
    refine ⟨fun y => ?_,fun y z n => False.elim (n (Subtype.ext ?_))⟩
    · rw [show y.val = x from y.prop,p]
    · exact (show y.val = x from y.prop).trans (show z.val = x from z.prop).symm
  obtain ⟨u,b,h,hb⟩ := ortho.exists_orthonormalBasis_extension
  exact ⟨u,b,⟨x,h (Set.mem_singleton x)⟩,by rw [hb]⟩

theorem proj_inner (P : Submodule ℝ E) (x : E) :
    ⟪P.starProjection x,x⟫ = ‖P.starProjection x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  have p : P.starProjection (P.starProjection x) = P.starProjection x :=
    starProjection_eq_self_iff.mpr (P.orthogonalProjectionOnto x).prop
  exact (inner_starProjection_left_eq_right P (P.starProjection x) x).symm.trans
    (by rw [p]) |>.symm

theorem energy_one (p : 0 ≤ δ) (q : δ ≤ ‖P.starProjection x‖)
    (s : ⟪S x,x⟫ ≤ δ^2/4) (A : E →L[ℝ] E) :
    δ^2/4 + ⟪S x,x⟫ ≤ ‖x - A x‖^2 + ⟪P.starProjection (A x),A x⟫ := by
  rw [proj_inner]
  have w : δ ≤ ‖x - A x‖ + ‖P.starProjection (A x)‖ := by
    apply q.trans
    exact (norm_le_norm_sub_add _ (P.starProjection (A x))).trans (by
      rw [← map_sub]
      exact add_le_add_left (norm_starProjection_apply_le _ _) _)
  nlinarith [sq_le_sq' (by linarith : -(‖x - A x‖ + ‖P.starProjection (A x)‖) ≤ δ) w,
    sq_nonneg (‖x - A x‖ - ‖P.starProjection (A x)‖)]

theorem energy_gain (psd : ∀ y, 0 ≤ ⟪S y,y⟫) (u : ‖x‖ = 1) (p : 0 ≤ δ) (q : δ ≤ ‖P.starProjection x‖)
    (s : ⟪S x,x⟫ ≤ δ^2/4) (A : E →L[ℝ] E) :
    ∃ B : E →L[ℝ] E, δ^2/4 + energy S B ≤ energy (S+P.starProjection) A := by
  classical
  obtain ⟨v,b,j,bj⟩ := unit_basis u
  let B := A + rankOne ℝ (x-A x) x
  have same (i) (h : i ≠ j) : B (b i) = A (b i) := by
    simp [B,rankOne_apply,← bj,b.orthonormal.inner_eq_zero (Ne.symm h)]
  have diff : B x = x := by
    simp [B,rankOne_apply,u]
  refine ⟨B,?_⟩
  rw [energy_sum b,energy_sum b,← sum_ite_eq' univ j (fun _ => δ^2/4) |>.trans
    (ite_eq_left (mem_univ j)),← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  conv_rhs => rw [add_apply,inner_add_left]
  split
  next h =>
    subst i
    rw [bj,diff,sub_self,norm_zero,zero_pow (by decide),zero_add]
    linarith [energy_one p q s A,psd (A x)]
  next h =>
    rw [zero_add,same i h,proj_inner]
    linarith [sq_nonneg ‖P.starProjection (A (b i))‖]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Spectral cuts with a prescribed lower threshold and explicit rank control. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I D : Type} [Fintype D] {b : OrthonormalBasis D ℝ E} {a : D → ℝ}
  {g θ ε τ : ℝ} {s : Finset I} {U : I → (E →L[ℝ] E)} {r : ℕ}

omit [FiniteDimensional ℝ E] in
theorem eval_quad (d : Diagonal b S a) (x : E) :
    ⟪S x,x⟫ = ∑ i, a i * ⟪b i,x⟫^2 := by
  conv_lhs => lhs; rw [← b.sum_repr' x]
  simp only [map_sum,map_smul,d.eval,sum_inner,real_inner_smul_left]
  exact sum_congr rfl fun i _ => by ring

omit [FiniteDimensional ℝ E] in
theorem norm_quad (b : OrthonormalBasis D ℝ E) (x : E) (θ : ℝ) :
    θ*‖x‖^2 = ∑ i, θ * ⟪b i,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner,mul_sum]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm x,sq]

theorem high_quad {u : Finset D} (d : Diagonal b S a)
    (hi : ∀ i ∈ u, θ ≤ a i) (hx : x ∈ axis b u) :
    θ*‖x‖^2 ≤ ⟪S x,x⟫ := by
  classical
  rw [eval_quad d,norm_quad b]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i ∈ u
  · exact mul_le_mul_of_nonneg_right (hi i h) (sq_nonneg _)
  have f := inner_starProjection_left_eq_right (axis b u) (b i) x
  rw [axis_proj,ite_eq_right h,zero_smul,inner_zero_left,starProjection_eq_self_iff.mpr hx] at f
  simp [← f]

omit [FiniteDimensional ℝ E] in
theorem low_quad {u : Finset D} (d : Diagonal b S a)
    (lo : ∀ i ∉ u, a i ≤ θ) (hx : x ∈ (axis b u)ᗮ) :
    ⟪S x,x⟫ ≤ θ*‖x‖^2 := by
  rw [eval_quad d,norm_quad b]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i ∈ u
  · have f : ⟪b i,x⟫ = 0 := (mem_orthogonal _ _).mp hx _
      (subset_span ⟨(⟨i,h⟩:u),rfl⟩)
    simp [f]
  exact mul_le_mul_of_nonneg_right (lo i h) (sq_nonneg _)

theorem rayleigh_rank (hi : ∀ x ∈ P, (θ+g)*‖x‖^2 ≤ ⟪S x,x⟫)
    (lo : ∀ x ∈ Qᗮ, ⟪S x,x⟫ ≤ θ*‖x‖^2) (gp : 0 < g) :
    finrank ℝ P ≤ finrank ℝ Q := by
  have z : P ⊓ Qᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    rw [Submodule.mem_bot]
    by_contra h
    have n : 0 < ‖x‖ := norm_pos_iff.mpr h
    exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right θ gp) (pow_pos n 2)).not_ge
      ((hi x hx.1).trans (lo x hx.2))
  have eq := finrank_sup_add_finrank_inf_eq P Qᗮ
  rw [z,finrank_bot] at eq
  have d := Submodule.finrank_le (P ⊔ Qᗮ)
  have e := finrank_add_finrank_orthogonal Q
  omega

def Below (S : E →L[ℝ] E) (Q : Submodule ℝ E) (θ : ℝ) :=
  ∀ x ∈ Qᗮ, ⟪S x,x⟫ ≤ θ*‖x‖^2

theorem Below.add_proj (q : Below S Q θ) (P : Submodule ℝ E) :
    Below (S + P.starProjection) (Q ⊔ P) θ := by
  intro x hx
  have v : x ∈ Pᗮ := (mem_orthogonal _ _).mpr fun y hy =>
    (mem_orthogonal _ _).mp hx y ((le_sup_right : P ≤ Q ⊔ P) hy)
  rw [add_apply,show P.starProjection x = 0 by rwa [starProjection_apply_eq_zero_iff],add_zero]
  exact q x ((mem_orthogonal _ _).mpr fun y hy => (mem_orthogonal _ _).mp hx y ((le_sup_left : Q ≤ Q ⊔ P) hy))

theorem Below.compress (q : Below S Q θ) (rank : finrank ℝ Q ≤ 2*r)
    (hard : Rigid s U r τ) (room : 3*r ≤ finrank ℝ E)
    (symm : S.toLinearMap.IsSymmetric)
    (moves : ∀ x ∈ s, ‖S * U x - U x * S‖ ≤ ε)
    (gp : 0 < g) (fit : (finrank ℝ E : ℝ)^2 * (g⁻¹*ε) ≤ τ) :
    ∃ R : Submodule ℝ E, finrank ℝ R ≤ r ∧ Below S R (θ+(finrank ℝ E:ℝ)*g) := by
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => a i-θ) gp
  let u : Finset (Fin (finrank ℝ E)) := {i | θ+x < a i}
  have low (i) (hi : i ∉ u) : a i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ a i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  have sep : Separated u a g := fun i hi j hj =>
    le_trans (by linarith [high i hi,low j hj] : g ≤ a i-a j) (le_abs_self _)
  have small := rayleigh_rank (P := axis b u)
    (fun _ hy => high_quad d (fun i hi => by linarith [high i hi]) hy) q gp
  have gap' := hard.cut d moves sep gp (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at gap' bound
  refine ⟨axis b u,?_,fun _ hy => low_quad d (fun i hi => by linarith [low i hi]) hy⟩
  rw [axis_rank] at small ⊢
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One small exceptional space simultaneously controls every sufficiently invariant small projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I : Type} {s : Finset I} {U : I → Rot E} {r m j : ℕ} {τ ε g : ℝ}

def Captures (s : Finset I) (U : I → Rot E) (r : ℕ) (ε δ : ℝ) (Q : Submodule ℝ E) :=
  ∀ P : Submodule ℝ E, finrank ℝ P ≤ r → Fixed s U P.starProjection ε →
    ∀ x ∈ Qᗮ, ‖x‖ = 1 → ‖P.starProjection x‖ ≤ δ

structure CaptureBudget (s : Finset I) (U : I → Rot E) (r m : ℕ) (τ ε g δ : ℝ) :
    Prop where
  hard : Rigid s (fun i => op (U i)) r τ
  room : 3*r ≤ finrank ℝ E
  nonneg : 0 ≤ ε
  sep : 0 < g
  cost : (finrank ℝ E : ℝ)^2 * (g⁻¹*((m:ℝ)*ε)) ≤ τ
  positive : 0 ≤ δ
  small : (m:ℝ)*((finrank ℝ E:ℝ)*g) ≤ δ^2/4
  large : (finrank ℝ E:ℝ) < (m:ℝ)*(δ^2/4)

structure Charge (s : Finset I) (U : I → Rot E) (r j : ℕ) (ε g δ : ℝ)
    (S : E →L[ℝ] E) (Q : Submodule ℝ E) : Prop where
  rank : finrank ℝ Q ≤ r
  quad : Below S Q ((j:ℝ)*((finrank ℝ E:ℝ)*g))
  symm : S.toLinearMap.IsSymmetric
  psd : ∀ x, 0 ≤ ⟪S x,x⟫
  comm : Fixed s U S (j*ε)
  bound : ∀ A, j*(δ^2/4) ≤ energy S A

theorem zero_charge : Charge s U r 0 ε g δ 0 ⊥ where
  rank := by simp
  quad := fun _ _ => by simp
  symm := by intro x y; simp
  psd := by simp
  comm := fun _ _ => by simp [commError]
  bound := fun A => by
    have z : vec (0 : E →L[ℝ] E) = 0 := mat_injective (by rw [mat_vec,map_zero])
    simp [energy,z]

theorem Charge.increase (a : Charge s U r j ε g δ S Q) (b : CaptureBudget s U r m τ ε g δ)
    (lt : j < m) (bad : ¬ Captures s U r ε δ Q) :
    ∃ T R, Charge s U r (j+1) ε g δ T R := by
  unfold Captures at bad
  push Not at bad
  obtain ⟨V,rank,comm,x,hx,u,miss⟩ := bad
  have le : (j:ℝ) ≤ m := by exact_mod_cast lt.le
  have sm := a.quad x hx
  rw [u,one_pow,mul_one] at sm
  have small := sm.trans ((mul_le_mul_of_nonneg_right le
    (mul_nonneg (by positivity) b.sep.le)).trans b.small)
  have symm : (S+V.starProjection).toLinearMap.IsSymmetric := a.symm.add V.starProjection_isSymmetric
  have fm : Fixed s U (S+V.starProjection) ((↑(j+1:ℕ):ℝ)*ε) := by
    intro i hi
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact commError_add (a.comm i hi) (comm i hi)
  have q := a.quad.add_proj V
  have size : finrank ℝ (Q ⊔ V : Submodule ℝ E) ≤ 2*r := by
    have := finrank_sup_add_finrank_inf_eq Q V
    have := a.rank
    omega
  have k : (↑(j+1:ℕ):ℝ)*ε ≤ m*ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1 ≤ m from lt)) b.nonneg
  obtain ⟨R,rk,lim⟩ := q.compress size b.hard b.room symm
    (fun i hi => (fm i hi).trans k) b.sep b.cost
  refine ⟨S+V.starProjection,R,rk,?_,symm,?_,fm,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact lim
  · intro y
    rw [add_apply,inner_add_left,proj_inner]
    exact add_nonneg (a.psd _) (sq_nonneg _)
  · intro A
    obtain ⟨B,e⟩ := energy_gain a.psd u b.positive miss.le small A
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact le_trans (add_le_add le_rfl (a.bound B)) e

theorem CaptureBudget.common (b : CaptureBudget s U r m τ ε g δ) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ r ∧ Captures s U r ε δ Q := by
  by_contra! bad
  have build (j : ℕ) (lt : j ≤ m) : ∃ T R, Charge s U r j ε g δ T R := by
    induction j with
    | zero => exact ⟨_,_,zero_charge⟩
    | succ j ih =>
      obtain ⟨T,R,a⟩ := ih (by omega)
      exact a.increase b lt (bad R a.rank)
  obtain ⟨S,_,a⟩ := build m le_rfl
  exact b.large.not_ge ((a.bound 0).trans_eq (energy_zero S))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Dimension and commutator bounds for the simultaneous exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000
variable {t i h d : ℕ}

theorem capture_dim (big : 6000001 ≤ t) (large : t^287396 ≤ d) :
    3*t^(splitSize t d) ≤ d := by
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (split_power big large (by omega)))

theorem capture_cost (big : 6000001 ≤ t) (dim : d ≤ t^300001) (st : h ≤ 2) :
    (d:ℝ)^2 * (((tower t 20660)⁻¹)⁻¹*(tower t 20650*(blockTrack t i h*tower t 20760))) ≤
      (outer big).τ i-4*blockTrack t i h := by
  let B := tower t 20835
  let a := blockTrack t i h
  have bp : 1 ≤ B := tower_one _ _
  have b : 0 < B := tower_pos _ _
  have p : 0 ≤ a := (block_δ big i).le.trans (block_base big i h)
  have c : 20*B^6*a ≤ (outer big).τ i :=
    (stepError_hold (le_trans (by norm_num) (tower_big big 20835 (by decide)))
      (block_δ big i).le (block_limit big i) st).2
  rw [inv_inv,le_sub_iff_add_le]
  calc
    _ ≤ B^2 * (B*(B*(a*B))) + 4*a := by
      have p₁ := tower_pos t 20650
      have p₂ := tower_pos t 20760
      have p₃ := tower_pos t 20660
      change _ + 4*a ≤ _
      gcongr
      · exact projected_dim big dim 20835 (by decide)
      all_goals exact tower_mono big (by decide)
    _ = (B^5 + 4)*a := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (by
      linarith only [one_le_pow₀ bp (n := 5),pow_le_pow_right₀ bp (by decide : 5 ≤ 6)]) p) c

theorem capture_small (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    tower t 20650*((d:ℝ)*(tower t 20660)⁻¹) ≤ ((tower t 20640)⁻¹)^2/4 := by
  let B := tower t 20650
  have bp : 0 < B := tower_pos _ _
  have c : 4 ≤ B := le_trans (by norm_num) (tower_big big 20650 (by decide))
  have d' : (d:ℝ) ≤ B := projected_dim big dim 20650 (by decide)
  have a : tower t 20640 ≤ B := tower_mono big (by decide)
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,div_div,
    div_le_div_iff₀ (tower_pos _ _) (mul_pos (pow_pos (tower_pos _ _) _) (by norm_num)),one_mul]
  have p := tower_pos t 20640
  calc
    _ ≤ B*B*(B^2*B) := by gcongr
    _ = B^5 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem capture_large (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    (d:ℝ) < tower t 20650*(((tower t 20640)⁻¹)^2/4) := by
  let B := tower t 20640
  have bp : 0 < B := tower_pos _ _
  have c : 4 < B := lt_of_lt_of_le (by norm_num) (tower_big big 20640 (by decide))
  have d' : (d:ℝ) ≤ B := projected_dim big dim 20640 (by decide)
  rw [inv_pow,← one_div,div_div,← mul_div_assoc,mul_one,
    lt_div_iff₀ (mul_pos (pow_pos bp _) (by norm_num))]
  calc
    _ ≤ B*(B^2*4) := by gcongr
    _ < B*(B^2*B) := by gcongr
    _ = B^4 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Tolerances for fixing the spectral space and then capturing its exceptional outputs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000
variable {t i h m d : ℕ}

theorem mass_record (big : 6000001 ≤ t) (dim : m ≤ t^114000) {k : ℕ} (cols : k ≤ t^57000) :
    (t^287370+3)*(k*m) ≤ t^572538 := by
  have tp : 0 < t := by omega
  have a : t^287370+3 ≤ t^287371 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  refine (Nat.mul_le_mul a (Nat.mul_le_mul cols dim)).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem mass_fit (big : 6000001 ≤ t) (i h : ℕ) :
    (tower t 287370)⁻¹+2*(blockTrack t i h*tower t 20810) ≤
      blockTrack t i h*tower t 20815 := by
  have a := (scale_floor big i).trans (block_base big i h)
  have b : 3*tower t 20810 ≤ tower t 20815 := by
    have e := le_trans (show (3:ℝ) ≤ 80000 by norm_num) (tower_big big 20810 (by decide))
    exact (mul_le_mul_of_nonneg_right e (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have p := (block_δ big i).le.trans (block_base big i h)
  have j := le_mul_of_one_le_right p (tower_one t 20810)
  linarith only [a,j,mul_le_mul_of_nonneg_left b p]

theorem mass_capture (big : 6000001 ≤ t) (dim : d ≤ t^300001) (st : h ≤ 2) :
    (d:ℝ)^2 * (((tower t 20660)⁻¹)⁻¹*(tower t 20650*(blockTrack t i h*tower t 20825))) ≤
      (outer big).τ i-4*blockTrack t i h := by
  let B := tower t 20835
  let a := blockTrack t i h
  have bp : 1 ≤ B := tower_one _ _
  have b : 0 < B := tower_pos _ _
  have p : 0 ≤ a := (block_δ big i).le.trans (block_base big i h)
  have c : 20*B^6*a ≤ (outer big).τ i :=
    (stepError_hold (le_trans (by norm_num) (tower_big big 20835 (by decide)))
      (block_δ big i).le (block_limit big i) st).2
  rw [inv_inv,le_sub_iff_add_le]
  calc
    _ ≤ B^2 * (B*(B*(a*B))) + 4*a := by
      have p₁ := tower_pos t 20650
      have p₂ := tower_pos t 20825
      have p₃ := tower_pos t 20660
      change _ + 4*a ≤ _
      gcongr
      · exact projected_dim big dim 20835 (by decide)
      all_goals exact tower_mono big (by decide)
    _ = (B^5 + 4)*a := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (by
      linarith only [one_le_pow₀ bp (n := 5),pow_le_pow_right₀ bp (by decide : 5 ≤ 6)]) p) c

theorem mass_peel (big : 6000001 ≤ t) (dim : d ≤ t^300001) (i h : ℕ) :
    8*(d:ℝ)^4*(blockTrack t i h*tower t 20815) ≤ blockTrack t i h*tower t 20825 := by
  let A := tower t 20815
  let w := blockTrack t i h
  have e : 0 ≤ w := (block_δ big i).le.trans (block_base big i h)
  have p : 0 < A := tower_pos _ _
  have r : 8 ≤ A := le_trans (by norm_num) (tower_big big 20815 (by decide))
  have v : (d:ℝ) ≤ A := projected_dim big dim 20815 (by decide)
  calc
    _ ≤ A*A^4*(w*A) := by change 8*(d:ℝ)^4*(w*A) ≤ _; gcongr
    _ = w*A^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tower_raise big (by decide) (by omega)) e

theorem mass_dim (big : 6000001 ≤ t) (dim : t^287396 ≤ d) : 1024*(8*t^(splitSize t d)) ≤ d := by
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 1024*8 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (split_power big dim (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Record a selected domain inside an almost invariant space. The cost is the product of the two dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

open ContinuousLinearMap Submodule

variable {I F : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {s : Finset I} {l w : ℕ} {δ ε : ℝ}
  {A : I → Rot F} {P Q : Submodule ℝ F}

theorem record_rectangle (a : Fixed s A Q.starProjection δ) (sub : P ≤ Q)
    (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*(finrank ℝ P * finrank ℝ Q) ≤ w) :
    ∃ f : I → ℕ, (s.image f).card ≤ 2^w ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ∀ v : P, ‖A i v - A j v‖ ≤ ε*‖v‖ := by
  let C := fun i => cornerMap P Q (A i)
  have m := corner_cost P Q s A l
  obtain ⟨f,c,h⟩ := realization s C ((2:ℝ)^l)⁻¹
  refine ⟨f,c.trans (m.trans (Nat.pow_le_pow_right (by decide) room)),?_⟩
  intro i hi j hj eq v
  have b := close_in_cell (by positivity) h i hi j hj eq
  have e : ‖(C i v:F) - (C j v:F)‖ ≤ ((2:ℝ)^l)⁻¹*‖v‖ := by
    rw [← Submodule.coe_sub,norm_coe]
    exact ((C i - C j).le_opNorm v).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  let y : Q := ⟨v,sub v.prop⟩
  refine (three_distances (A i v) (A j v) (C i v:F) (C j v:F)).trans ?_
  exact (add_le_add (add_le_add (compressed_action (a _ hi) y) e)
    (compressed_action (a _ hj) y)).trans (by
      rw [show ‖y‖ = ‖v‖ from rfl]
      nlinarith only [mul_le_mul_of_nonneg_right fit (norm_nonneg v)])

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Simultaneous control in an adjusted block, with all tests using the original relative letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I : Type} {s : Finset I} {U : I → Rot E} {r m j : ℕ} {τ ε g : ℝ}

theorem Captures.unit (a : Captures s U r ε δ Q) (rank : finrank ℝ P ≤ r)
    (f : Fixed s U P.starProjection ε) (hx : x ∈ Qᗮ) :
    ‖P.starProjection x‖ ≤ δ*‖x‖ := by
  by_cases eq : x = 0
  · simp [eq]
  have n := norm_pos_iff.mpr eq
  have e := a P rank f (‖x‖⁻¹ • x) (Qᗮ.smul_mem _ hx)
    (by rw [norm_smul,norm_inv,Real.norm_of_nonneg n.le,inv_mul_cancel₀ n.ne'])
  rw [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg n.le,inv_mul_le_iff₀ n,mul_comm] at e
  exact e

theorem Captures.dual (a : Captures s U r ε δ Q) (rank : finrank ℝ P ≤ r)
    (f : Fixed s U P.starProjection ε) (hx : x ∈ P) (dp : 0 ≤ δ) :
    ‖Qᗮ.starProjection x‖ ≤ δ*‖x‖ := by
  let y := Qᗮ.starProjection x
  by_cases e : y = 0
  · change ‖y‖ ≤ _
    rw [e,norm_zero]
    exact mul_nonneg dp (norm_nonneg _)
  have v := a.unit rank f (show y ∈ Qᗮ from (Qᗮ.orthogonalProjectionOnto x).prop)
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr e)
  calc
    ‖y‖ * ‖y‖ = ⟪P.starProjection y,x⟫ := by
      rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hx,← sq]
      exact (proj_inner Qᗮ x).symm
    _ ≤ ‖P.starProjection y‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_right v (norm_nonneg _)).trans_eq (mul_right_comm _ _ _)

set_option exponentiation.threshold 1500000
variable {t i h : ℕ} {big : 6000001 ≤ t} [Finite I] [DecidableEq (Rot E)]
  {J K : E →L[ℝ] E}

theorem rigid_rel (a : Ready big i h s U J K) :
    Rigid (relatives s U) (fun V => op V) (t^(splitSize t (finrank ℝ E)))
      ((outer big).τ i-4*blockTrack t i h) := by
  obtain ⟨b,hb,rig,_⟩ := a.cells.uniform
  intro P p
  exact rig P fun x hx => p _ (mem_image.mpr ⟨(b,x),mem_product.mpr ⟨hb,hx⟩,rfl⟩)

theorem common (a : Ready big i h s U J K) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      Captures (relatives s U) id (t^(splitSize t (finrank ℝ E))) (blockTrack t i h*tower t 20760)
        (tower t 20640)⁻¹ Q := by
  apply CaptureBudget.common (m := 2^(t^20650)) (g := (tower t 20660)⁻¹)
    (τ := (outer big).τ i-4*blockTrack t i h)
  have p := (block_δ big i).le.trans (block_base big i h)
  refine ⟨rigid_rel a,capture_dim big a.rank,mul_nonneg p (tower_pos _ _).le,
    inv_pos.mpr (tower_pos _ _),?_,inv_nonneg.mpr (tower_pos _ _).le,?_,?_⟩
  all_goals rw [Nat.cast_pow,Nat.cast_ofNat]
  · exact capture_cost big a.dim a.stage
  · exact capture_small big a.dim
  · exact capture_large big a.dim

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
