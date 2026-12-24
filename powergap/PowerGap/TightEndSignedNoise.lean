/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LawCost
public import PowerGap.PilotPrelude
public import PowerGap.TightEndAnchoredCover
public import PowerGap.TightEndFibreScore
public import PowerGap.TightEndGramCutoff
public import PowerGap.TightEndKernelFlip
public import PowerGap.TightEndRayScore
public import PowerGap.TightEndWalshFreeze

/-! On an exceptional space fixed pointwise to tolerance δ, the squared displacement costs O(δ²). -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]

theorem step_identity (X Y U : Rot E) :
    tau (defect Y*spun (defect X) U) = ‖frame ((op Y-1)*op U*(op X⁻¹-1))‖^2 := by
  rw [← defect_inv X,frame_square,transpose_mul,transpose_mul,mul_assoc,
    tau_comm (adjoint (op X⁻¹-1)),mul_assoc (adjoint (op U)) (adjoint (op Y-1)),
    mul_assoc (op Y-1),← mul_assoc (adjoint (op Y-1)),defect_right,
    mul_assoc (adjoint (op U)),tau_comm (adjoint (op U))]
  simp only [spun,defect,mul_assoc]

theorem step_input [Nontrivial E] (h : ∀ v ∈ P, ‖X v-v‖ ≤ δ*‖v‖) (p : 0 ≤ δ) :
    ‖frame (P.starProjection*(op X⁻¹-1))‖^2 ≤ δ^2 := by
  rw [← ray_frame_adjoint,transpose_mul,map_sub,adj_op_inv,inv_inv,adjoint_one,proj_adj]
  refine pow_le_pow_left₀ (norm_nonneg _) ((frame_small _).trans ?_) _
  refine opNorm_le_bound _ p fun v => ?_
  exact (h _ (P.starProjection_apply_mem v)).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le _) p)

theorem step_half (M : E →L[ℝ] E) :
    ‖frame ((1/2:ℝ) • M)‖^2 = (1/4:ℝ)*‖frame M‖^2 := by
  rw [frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_of_nonneg (by norm_num),mul_pow]
  ring

omit [FiniteDimensional ℝ E] in
theorem step_bound (Y : Rot E) : ‖(1/2:ℝ) • (op Y-1)‖ ≤ 1 := by
  have b : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_sub_le (op Y) 1,norm_op Y,b]

theorem step_discard (B : E →L[ℝ] E) (p : ‖B‖ ≤ 1) (U : Rot E)
    (small : ‖frame (P.starProjection*C)‖^2 ≤ δ^2) :
    ‖frame (B*op U*C)‖^2 ≤ 2*‖frame (B*op U*(Pᗮ.starProjection*C))‖^2 + 2*δ^2 := by
  have v := (ray_frame_left (mul_small p (norm_op U)) _).trans small
  let x := frame (B*op U*C)
  let y := frame (B*op U*(P.starProjection*C))
  have e : frame (B*op U*(Pᗮ.starProjection*C)) = x-y := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,sub_mul,one_mul,mul_sub,frame_sub]
  rw [e]
  change ‖x‖^2 ≤ _
  change ‖y‖^2 ≤ _ at v
  have a := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2
  rw [sq_abs] at a
  nlinarith only [v,a,sq_nonneg (‖x‖-2*‖y‖)]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! On a high direction, comparing the two original letters only costs their compression. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]

def twin (U V : Rot E) := (1/2:ℝ) • (op (U⁻¹*V)-1)

def RecordedPair [FiniteDimensional ℝ E] (P : Submodule ℝ E) (U V : Rot E) (δ : ℝ) : Prop :=
  ∀ x ∈ P, ‖P.starProjection (U x)-P.starProjection (V x)‖ ≤ δ*‖x‖

theorem twin_norm (U V : Rot E) (x : E) :
    ‖twin U V x‖ = 1/2*‖U x-V x‖ := by
  change ‖(1/2:ℝ) • ((U⁻¹*V) x-x)‖ = _
  rw [norm_smul,Real.norm_of_nonneg (by norm_num),← U.norm_map ((U⁻¹*V) x-x),
    map_sub,show (U⁻¹*V) x = U.symm (V x) from rfl,U.apply_symm_apply,norm_sub_rev]

variable [FiniteDimensional ℝ E]

theorem little_tail (u : ‖Pᗮ.starProjection (U x)‖ ≤ δ)
    (h : ‖Pᗮ.starProjection x‖ ≤ δ) :
    ‖U x - P.starProjection (U (P.starProjection x))‖ ≤ 2*δ := by
  have a (y : E) : y - P.starProjection y = Pᗮ.starProjection y :=
    sub_eq_of_eq_add' (starProjection_add_starProjection_orthogonal (K := P) y).symm
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.starProjection (U x)) _).trans ?_
  rw [a,← map_sub,← map_sub,a,two_mul]
  exact add_le_add u ((P.norm_starProjection_apply_le _).trans
    ((U.norm_map _).le.trans h))

theorem twin_small (dp : 0 ≤ δ) (ds : δ ≤ 1/100) (pair : RecordedPair P U W δ)
    (nx : ‖x‖ = 1) (h : ‖Pᗮ.starProjection x‖ ≤ δ)
    (u : ‖Pᗮ.starProjection (U x)‖ ≤ δ) (w : ‖Pᗮ.starProjection (W x)‖ ≤ δ) :
    ‖twin U W x‖^2 ≤ δ := by
  let y := P.starProjection x
  have m := (pair y (P.starProjection_apply_mem _)).trans
    ((mul_le_mul_of_nonneg_left ((P.norm_starProjection_apply_le _).trans nx.le) dp).trans_eq (mul_one _))
  have z := norm_sub_le_norm_sub_add_norm_sub (U x) (P.starProjection (U y)) (W x)
  have z' := norm_sub_le_norm_sub_add_norm_sub (P.starProjection (U y)) (P.starProjection (W y)) (W x)
  have a := little_tail u h
  have b := little_tail w h
  rw [norm_sub_rev (W x)] at b
  have f : ‖twin U W x‖ ≤ 3*δ := by
    rw [twin_norm]
    unfold y at *
    linarith only [z,z',a,b,m,dp]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) f 2,mul_le_mul_of_nonneg_right ds dp,dp]
end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Uniform contraction through a restart with fixed probability. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

def startLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Law E where
  atoms := {(0,1)}
  mass := fun _ => 1
  pos := fun _ _ => by norm_num
  total := by simp

theorem start_short : (startLaw E).Short H 0 := by
  intro i hi
  have a : i = (0,1) := mem_singleton.mp hi
  subst i
  rw [mem_marks]
  simp

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem SpreadData.fall (r : SpreadData law μ H P δ θ)
    (u : U ∈ H) (w : W ∈ H) (pair : RecordedPair P U W δ)
    (rate : 2*‖frame (twin U W)‖^2+2*δ ≤ a)
    (cap : ∀ y, beam ν (twin U W) y ≤ a*‖y‖^2) (nx : ‖x‖ = 1) :
    beam (restarted μ ν r.tp.le (r.ts.trans (by norm_num))) (twin U W) x ≤
      θ*δ + (1-θ)*a := by
  rw [beam_update]
  have nb : ‖twin U W‖ ≤ 1 := step_bound _
  have pos : 0 ≤ 1-θ := by linarith only [r.ts]
  by_cases h : a - 2*θ ≤ smoothBeam μ ν (twin U W) x
  · have xx := r.peak nb rate cap nx (by linarith only [h,r.tp])
    have ux := r.peak_at nb rate cap nx h u
    have wx := r.peak_at nb rate cap nx h w
    refine add_le_add (mul_le_mul_of_nonneg_left
      (twin_small r.dp.le r.ds pair nx xx ux wx) r.tp.le) (mul_le_mul_of_nonneg_left ?_ pos)
    apply Law.mean_le
    intro V
    simpa only [LinearIsometryEquiv.norm_map,nx,one_pow,mul_one] using cap (V⁻¹ x)
  have m := (spread_contraction nb x).trans nx.le
  have z := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) m (n := 2)) r.tp.le
  have p := mul_le_mul_of_nonneg_left (le_of_not_ge h) pos
  linarith only [z,p,mul_le_mul_of_nonneg_left r.ts r.tp.le,mul_nonneg r.tp.le r.dp.le]

def spreadRate (B : E →L[ℝ] E) (δ θ : ℝ) (i : ℕ) :=
  2*‖frame B‖^2+2*δ+(1-θ)^i

theorem SpreadData.iterate (r : SpreadData law μ H P δ θ)
    (one : 1 ∈ H) (short : μ.Short H q) (i : ℕ) :
    ∃ ν : Law E, ν.Short H (i*(q+1)) ∧ ∀ U ∈ H, ∀ W ∈ H,
      RecordedPair P U W δ → ∀ x, beam ν (twin U W) x ≤ spreadRate (twin U W) δ θ i * ‖x‖^2 := by
  have ps : 0 ≤ 1-θ := by linarith only [r.ts]
  induction i with
  | zero =>
    rw [zero_mul]
    refine ⟨startLaw E,start_short,?_⟩
    intro U _ W _ _
    apply beam_cap
    intro x nx
    have nb : ‖twin U W‖ ≤ 1 := step_bound _
    refine (le_abs_self _).trans ((beam_unit _ nb nx.le).trans ?_)
    unfold spreadRate
    rw [pow_zero]
    linarith only [r.dp,sq_nonneg ‖frame (twin U W)‖]
  | succ i ih =>
    obtain ⟨ν,t,c⟩ := ih
    rw [Nat.succ_mul,show i*(q+1)+(q+1) = q+i*(q+1)+1 by omega]
    refine ⟨_,restarted_short one r.tp.le (r.ts.trans (by norm_num)) short t,?_⟩
    intro U u W w pair
    apply beam_cap
    intro x nx
    have a := c U u W w pair
    refine (r.fall u w pair (by unfold spreadRate; exact le_add_of_nonneg_right (pow_nonneg ps i)) a nx).trans ?_
    unfold spreadRate
    rw [pow_succ' (1-θ) i]
    linarith only [mul_nonneg r.tp.le (sq_nonneg ‖frame (twin U W)‖),mul_nonneg r.tp.le r.dp.le]
end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A single law mixes every small relative element of one compression cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]
variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem spread_columns (C : E →L[ℝ] E) (bound : ∀ y, beam ν B y ≤ a*‖y‖^2) :
    ν.mean (fun V => ‖frame (B*op V⁻¹*C)‖^2) ≤ a*‖frame C‖^2 := by
  apply le_of_mul_le_mul_left _ (dR_pos (E := E))
  rw [← expect_scale,mul_left_comm (dR E) a,← vec_scale]
  let b := stdOrthonormalBasis ℝ E
  simp_rw [← vec_scale,vec_norm b]
  rw [expect_sum,mul_sum]
  exact sum_le_sum fun i _ => bound (C (b i))

omit [Nontrivial E] in
theorem mix_reverse (X Y V : Rot E) :
    ‖frame ((op X-1)*op V⁻¹*(op Y⁻¹-1))‖^2 = tau (defect Y*spun (defect X) V) := by
  rw [← step_identity Y X V⁻¹]
  simp only [spun,adj_op_inv,inv_inv]
  rw [← mul_assoc (defect X),← mul_assoc (defect X),
    mul_assoc (defect X*op V⁻¹),tau_comm (defect X*op V⁻¹)]
  simp only [mul_assoc]

theorem spread_step (bound : ∀ y, beam ν (twin U W) y ≤ a*‖y‖^2) (le : a ≤ r) :
    StepMix ν r (U⁻¹ * W) := by
  intro Y
  have m := spread_columns (op Y⁻¹-1) bound
  simp only [twin,smul_mul_assoc,step_half,mix_reverse,expect_scale] at m
  rw [frame_square,defect_right,defect_inv,defect_trace] at m
  linarith only [m,mul_le_mul_of_nonneg_right le (sq_nonneg ‖vector Y‖),sq_nonneg r]

theorem SpreadData.mixing [DecidableEq (Rot E)] (r : SpreadData law μ H P δ θ)
    (one : 1 ∈ H) (short : μ.Short H q) (i : ℕ) (tiny : (1-θ)^i ≤ δ) :
    ∃ ν : Law E, ν.Short H (i*(q+1)) ∧ ∀ U ∈ H, ∀ W ∈ H,
      RecordedPair P U W δ → ∀ b, ‖vector (U⁻¹ * W)‖^2 + 4*δ ≤ b → StepMix ν b (U⁻¹ * W) := by
  obtain ⟨ν,k,h⟩ := r.iterate one short i
  refine ⟨ν,k,?_⟩
  intro U u W w pair b le
  refine spread_step (h U u W w pair) ?_
  rw [spreadRate,twin,step_half,← vector_eq]
  linarith only [le,sq_nonneg ‖vector (U⁻¹ * W)‖,tiny,r.dp]
end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Numerical costs of contraction by repeated convolution and restarts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

section
variable {w : ℝ}

theorem restart_small (h : 100 ≤ w) :
    0 < w⁻¹ ∧ w⁻¹ ≤ 1/100 ∧ 0 < (w^5)⁻¹ ∧ (w^5)⁻¹ ≤ 1/2 ∧
    (w^5)⁻¹ ≤ w⁻¹ ∧ 20*(w^5)⁻¹ ≤ w⁻¹*(w⁻¹)^2 := by
  have wp : 0 < w := by linarith
  have hi : w ≤ w^5 := le_self_pow₀ (by linarith) (by decide)
  refine ⟨by positivity,by rw [one_div];exact inv_anti₀ (by norm_num) h,by positivity,
    by rw [one_div];exact inv_anti₀ (by norm_num) (by linarith),inv_anti₀ wp hi,?_⟩
  rw [← pow_succ' (w⁻¹) 2,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  rw [show w^5=w^3*w^2 by ring,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  exact (by linarith : 20 ≤ w).trans (le_self_pow₀ (by linarith) (by decide))

theorem restart_decay (n : ℕ) (h : 100 ≤ (n:ℝ)) :
    (1-((n:ℝ)^5)⁻¹)^(n^6) ≤ (n:ℝ)⁻¹ := by
  let θ := ((n:ℝ)^5)⁻¹
  obtain ⟨_,_,p,s,_,_⟩ := restart_small h
  have np : 0 < (n:ℝ) := by linarith only [h]
  have tp : 0 < θ := p
  have t : 0 ≤ 1-θ := by unfold θ; linarith only [s]
  have a : (n:ℝ) ≤ (1+θ)^(n^6) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith only [tp] : -2 ≤ θ) (n^6))
    rw [Nat.cast_pow,pow_succ' (n:ℝ) 5]
    unfold θ
    rw [mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
    linarith
  change (1-θ)^(n^6) ≤ (n:ℝ)⁻¹
  rw [← one_div,le_div_iff₀ np]
  refine (mul_le_mul_of_nonneg_left a (pow_nonneg t _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (by nlinarith only [sq_nonneg θ])

theorem restart_length {l d : ℕ} (lo : 100 ≤ n) (le : l ≤ n) (small : d ≤ n) :
    n^5*((5*l+2)*d^2+0+1) ≤ n^9 := by
  rw [show n^9=n^5*n^4 by ring]
  apply Nat.mul_le_mul_left
  have p : 1 ≤ n^2 := one_le_pow₀ (by omega)
  have r : 5*l+3 ≤ n^2 := (show 5*l+3 ≤ 100*n by omega).trans
    ((Nat.mul_le_mul_right _ lo).trans_eq (sq _).symm)
  rw [show n^4=n^2*n^2 by ring]
  have k' := Nat.mul_le_mul_right (5*l+2 : ℕ) (Nat.pow_le_pow_left small 2)
  have u := Nat.mul_le_mul_right (n^2) r
  rw [show 5*l+3=5*l+2+1 by omega,add_mul,one_mul] at u
  rw [mul_comm (d^2),mul_comm (n^2) (5*l+2)] at k'
  omega
end
end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The uniform starting convolution costs a polynomial in the inverse accuracy. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem spread_box {l : ℕ} (h : 100 ≤ n) (eq : n = 2^l) :
    2+((n:ℝ)^5)⁻¹ ≤ 2^(5*l+2)*((n:ℝ)^5)⁻¹ := by
  have b : (100:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  have e : (n:ℝ) = 2^l := by exact_mod_cast eq
  have c : (2:ℝ)^(5*l+2) = 4*(n:ℝ)^5 := by
    rw [pow_add,mul_comm 5,pow_mul,← e];ring
  have p : 0 < (n:ℝ) := by linarith
  obtain ⟨_,_,_,small,_,_⟩ := restart_small b
  rw [c,mul_assoc,mul_inv_cancel₀ (by positivity)]
  linarith only [small]

variable [FiniteDimensional ℝ E]

theorem spread_law {l : ℕ} (H : Finset (Rot E)) (h : 100 ≤ n) (eq : n = 2^l)
    (dim : finrank ℝ E ≤ n) :
    ∃ μ : Law E, μ.Short H (n^9) ∧ μ.Compares H ((n:ℝ)^5)⁻¹ ((n:ℝ)^5)⁻¹ ((n:ℝ)^5)⁻¹ := by
  have p : 0 < n := by omega
  have q : 0 < ((n:ℝ)^5)⁻¹ := by positivity
  have f : (1:ℝ) ≤ (↑(n^5:ℕ):ℝ)*((n:ℝ)^5)⁻¹ := by
    rw [Nat.cast_pow,mul_inv_cancel₀ (by positivity)]
  have k : l ≤ n := eq ▸ (Nat.lt_two_pow_self (n := l)).le
  obtain ⟨μ,a,b⟩ := short_law (a := 0) (q := n^9) (j := n^5) (l := 5*l+2) H q q (spread_box h eq) f (restart_length h k dim)
  refine ⟨μ,a,?_⟩
  simpa only [pow_zero,inv_one,mul_one] using b

theorem spread_budget (h : 100 ≤ n) : n^6*(n^9+1) ≤ n^16 := by
  have a : 1 ≤ n^9 := one_le_pow₀ (by omega)
  have b := Nat.mul_le_mul_right (n^9) (show 2 ≤ n by omega)
  rw [show n^16=n^6*(n*n^9) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem spreading {l : ℕ} [Nontrivial E] (high : 100 ≤ n) (eq : n = 2^l)
    (size : finrank ℝ E ≤ n) (one : 1 ∈ H) (letters : ∀ i ∈ law.atoms, i.2⁻¹ ∈ H)
    (big : 6000001 ≤ t) (mom : MomentLaw law t Q J K) (s : ScalarList J K)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E) (p : P = forbidden J K Q)
    (dust : dR E*(tower t 493810)⁻¹ ≤ ((n:ℝ)^5)⁻¹) :
    ∃ ν : Law E, ν.Short H (n^16) ∧ ∀ U ∈ H, ∀ W ∈ H,
      RecordedPair P U W (n:ℝ)⁻¹ → ∀ b, ‖vector (U⁻¹ * W)‖^2 + 4*(n:ℝ)⁻¹ ≤ b →
        StepMix ν b (U⁻¹ * W) := by
  obtain ⟨μ,a,b⟩ := spread_law H high eq size
  have hn : (100:ℝ) ≤ (n:ℝ) := by exact_mod_cast high
  obtain ⟨dp,ds,tp,ts,td,root⟩ := restart_small hn
  have data : SpreadData law μ H P (n:ℝ)⁻¹ ((n:ℝ)^5)⁻¹ :=
    ⟨dp,ds,tp,ts,td,root,b,letters,t,Q,J,K,big,mom,s,dim,p,dust⟩
  obtain ⟨ν,h,m⟩ := data.mixing one a _ (restart_decay n hn)
  refine ⟨ν,?_,m⟩
  intro i hi
  have u := mem_marks.mp (h hi)
  exact mem_marks.mpr ⟨u.1.trans (spread_budget high),u.2⟩

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Mix the squared displacement of a letter that almost fixes the exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)] in
theorem step_mean (law : Law E) (B : E →L[ℝ] E) (p : ‖B‖ ≤ 1)
    (small : ‖frame (P.starProjection*C)‖^2 ≤ δ^2) :
    law.mean (fun U => ‖frame (B*op U*C)‖^2) ≤
      2*law.mean (fun U => ‖frame (B*op U*(Pᗮ.starProjection*C))‖^2)+2*δ^2 := by
  rw [← expect_scale,← law.mean_const (2*δ^2),← Law.mean_add]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (step_discard _ p i.2 small) (law.pos _ hi)

omit [DecidableEq (Rot E)] in
theorem step_law [Nontrivial E] (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (sym : Reversible law) (u : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (b : ‖B‖ ≤ 1) (small : ‖frame ((forbidden J K Q).starProjection*C)‖^2 ≤ r^2)
    (size : ‖frame C‖^2 ≤ r) (dust : dR E*(tower t 493810)⁻¹ ≤ r) :
    law.mean (fun U => ‖frame (B*op U*C)‖^2) ≤ 4*r*‖frame B‖^2+4*r^2 := by
  let P := forbidden J K Q
  have l := ray_operator (C := Pᗮ.starProjection*C) big h u dim b
    (fun x => Pᗮ.starProjection_apply_mem (C x))
  rw [sym (fun U => ‖frame (B*op U*(Pᗮ.starProjection*C))‖^2)] at l
  have a := (ray_frame_left Pᗮ.starProjection_norm_le C).trans size
  have e := mul_le_mul a (add_le_add (le_refl (2*‖frame B‖^2)) dust)
    (add_nonneg (by positivity) (mul_nonneg (dR_nonneg _) (inv_pos.mpr (tower_pos _ _)).le))
    ((sq_nonneg _).trans size)
  refine (step_mean law _ b small).trans ?_
  change 2*law.mean (fun U => ‖frame (B*op U*(Pᗮ.starProjection*C))‖^2)+_ ≤ _
  linarith only [l.trans e]

variable [Finite I]

theorem step_good (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (h : ∀ v ∈ forbidden J K Q, ‖X v-v‖ ≤ r*‖v‖)
    (size : ‖vector X‖^2 ≤ r) (dust : dR E*(tower t 493810)⁻¹ ≤ r) : StepMix law r X := by
  let := Ready.nontrivial p
  intro Y
  have g : ‖frame (op X⁻¹-1)‖^2 ≤ r := by
    rw [frame_square,defect_right,defect_inv,defect_trace]
    exact size
  have m := step_law big d.moments d.sym p.units (ray_capacity p d)
    (step_bound Y) (step_input h ((sq_nonneg _).trans size)) g dust
  simp only [smul_mul_assoc,step_half,← vector_eq] at m
  rw [expect_scale] at m
  simp only [step_identity]
  linarith only [m]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Using the product law in the selected block. The ambient family may be enlarged without requiring it to preserve the exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
  {i h : ℕ} {big : 6000001 ≤ t}

theorem ready_spreading (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (one : 1 ∈ H) (inside : ∀ j ∈ law.atoms, j.2⁻¹ ∈ H) :
    ∃ ν : Law E, ν.Short H (2^(t^4)) ∧ ∀ U ∈ H, ∀ W ∈ H,
      RecordedPair (forbidden J K Q) U W (tower t 3)⁻¹ → ∀ b,
        ‖vector (U⁻¹ * W)‖^2 + 4*(tower t 3)⁻¹ ≤ b → StepMix ν b (U⁻¹ * W) := by
  let := Ready.nontrivial p
  let n : ℕ := 2^(t^3)
  have e : (n:ℝ) = tower t 3 := by
    unfold n tower
    push_cast
    rfl
  have lo : (100:ℝ) ≤ (n:ℝ) := e.symm ▸ ((by norm_num : (100:ℝ) ≤ 80000).trans
    (tower_big big 3 (by decide)))
  have size : dR E ≤ (n:ℝ) := by
    rw [e]
    exact (Nat.cast_le.mpr p.dim).trans (polynomial_le_tower big (by decide) _ (by decide))
  have dust : dR E*(tower t 493810)⁻¹ ≤ ((n:ℝ)^5)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div ((n:ℝ)^5),div_le_div_iff₀ (tower_pos _ _) (pow_pos (by linarith : 0 < (n:ℝ)) 5),
      one_mul]
    refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
    rw [← pow_succ',e]
    exact tower_raise big (by decide) (by omega)
  obtain ⟨ν,z,a⟩ := spreading (n := n) (l := t^3) (by exact_mod_cast lo) rfl
    (by unfold dR at size;exact_mod_cast size) one inside big d.moments p.units (ray_capacity p d) rfl dust
  rw [e] at a
  have high : n^16 ≤ 2^(t^4) := by
    unfold n
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ (by omega : 16 ≤ t)).trans_eq
      (pow_succ t 3).symm)
  refine ⟨ν,?_,a⟩
  intro j hj
  have u := mem_marks.mp (z hj)
  exact mem_marks.mpr ⟨u.1.trans high,u.2⟩
end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A large subpacking whose differences fix the chosen exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)] in
theorem step_partition (g : I → ℕ) (large : (s.image g).card*N < s.card) :
    ∃ a ⊆ s, N < a.card ∧ ∀ x ∈ a, ∀ y ∈ a, g x = g y := by
  classical
  by_contra bad
  have step (b) (_ : b ∈ s.image g) : (s.filter (fun i => g i = b)).card ≤ N :=
    le_of_not_gt fun more => bad ⟨_,filter_subset _ _,more,fun x hx y hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  apply large.not_ge
  rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, g x ∈ s.image g from fun x hx => mem_image_of_mem g hx)]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum step

variable [Finite I]

theorem step_record (p : Ready big i h S R J K) (sub : s ⊆ S)
    (many : 2^(finrank ℝ E*t^2094995) < s.card)
    (rank : finrank ℝ P ≤ 4*t^(splitSize t (finrank ℝ E)))
    (stable : Fixed (relatives S R) id P.starProjection (blockTrack t i h*tower t 493975)) :
    ∃ a ⊆ s, 2^(finrank ℝ E*t^2094994) < a.card ∧
      ∀ X ∈ relatives a R, ∀ v ∈ P, ‖X v-v‖ ≤ (tower t 9)⁻¹*‖v‖ := by
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  let F := fun a => (R x)⁻¹*R a
  have f : Fixed s F P.starProjection (tower t 493750)⁻¹ := by
    intro a ha
    have y := stable (F a) (mem_image.mpr ⟨(x,a),mem_product.mpr ⟨sub hx,sub ha⟩,rfl⟩)
    refine y.trans ((mul_le_mul_of_nonneg_left (tower_mono big (by decide : 493975 ≤ 494010))
      (turn_positive big i h).le).trans (turn_tiny big p.index p.stage))
  have v := stable_charge big (Nat.zero_le (t^2094939)) (stable_square big p.rank rank)
  rw [zero_mul,mul_zero,add_zero] at v
  obtain ⟨g,b,l⟩ := record f (inv_pos.mpr (tower_pos _ _)).le (freeze_precision big) v
  have u : finrank ℝ E*t^2094968+finrank ℝ E*t^2094994 ≤ finrank ℝ E*t^2094995 := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (power_add (by omega) (by decide) (by decide))
  obtain ⟨a,inc,large,same⟩ := step_partition g
    ((Nat.mul_le_mul_right (2^(finrank ℝ E*t^2094994)) b).trans_lt (by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) u).trans_lt many))
  refine ⟨a,inc,large,?_⟩
  intro X hX z hz
  obtain ⟨⟨y,w⟩,h,rfl⟩ := mem_image.mp hX
  obtain ⟨hy,hw⟩ := mem_product.mp h
  have m := l w (inc hw) y (inc hy) (same w hw y hy) ⟨z,hz⟩
  change ‖(R x).symm (R w z)-(R x).symm (R y z)‖ ≤ (tower t 9)⁻¹*‖z‖ at m
  rw [← map_sub,LinearIsometryEquiv.norm_map] at m
  change ‖(R y).symm (R w z)-z‖ ≤ _
  rwa [← (R y).norm_map ((R y).symm (R w z)-z),map_sub,LinearIsometryEquiv.apply_symm_apply]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A compression record may be used for products that move the exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000


variable [FiniteDimensional ℝ E] {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
  {i h : ℕ} {big : 6000001 ≤ t}

theorem compressed_fibre {L : Type} [Finite L] {U : Finset I} {s : Finset L} {V : L → Rot E}
    (p : Ready big i h U R J K)
    (rank : finrank ℝ P ≤ 4*t^(splitSize t (finrank ℝ E)))
    (many : 2^(finrank ℝ E*t^2094989) < s.card) :
    ∃ D ⊆ s, 2^(finrank ℝ E*t^2094988) < D.card ∧
      ∀ u ∈ D, ∀ w ∈ D, RecordedPair P (V u) (V w) (tower t 3)⁻¹ := by
  let F := fun a => compression P (V a)
  let δ := (tower t 3)⁻¹
  have bound : cost s F δ ≤ 2^(finrank ℝ E*t^2094968) := by
    have u := stable_charge big (Nat.zero_le (t^2094939)) (stable_square big p.rank rank)
    rw [zero_mul,mul_zero,add_zero,sq] at u
    apply le_trans (compression_cost P s V (t^3))
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 3 ≤ 10)) _)) u
  obtain ⟨g,B,c⟩ := realization s F δ
  have u : finrank ℝ E*t^2094968+finrank ℝ E*t^2094988 ≤ finrank ℝ E*t^2094989 := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (power_add (by omega) (by decide) (by decide))
  obtain ⟨D,inc,large,same⟩ := step_partition g
    ((Nat.mul_le_mul_right (2^(finrank ℝ E*t^2094988)) (B.trans bound)).trans_lt (by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) u).trans_lt many))
  refine ⟨D,inc,large,?_⟩
  intro a ha b hb x hx
  by_cases w : a=b
  · subst b
    rw [sub_self,_root_.norm_zero]
    exact mul_nonneg (inv_pos.mpr (tower_pos _ _)).le (norm_nonneg _)
  have e := c _ (inc ha) _ (inc hb) w (same a ha b hb)
  exact ((F a-F b).le_opNorm (⟨x,hx⟩ : P)).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))

theorem spread_fibre (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (many : 2^(finrank ℝ E*t^2094989) < S.card) :
    ∃ A ⊆ S, 2^(finrank ℝ E*t^2094988) < A.card ∧
      ∀ u ∈ A, ∀ w ∈ A, RecordedPair (forbidden J K Q) u w (tower t 3)⁻¹ := by
  obtain ⟨D,a,b,c⟩ := compressed_fibre (V := fun x : S => x.val) (s := S.attach) p
    ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left _ d.rank)) (by simpa using many)
  refine ⟨D.image Subtype.val,?_,?_,?_⟩
  · intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact w.property
  · rwa [card_image_of_injective _ Subtype.val_injective]
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact c _ hx _ hy

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Averaging the two signs leaves only the squared displacement. Two independent rotations estimate the norm of the remaining drift. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}

theorem Pool.smul {A W : Type} [AddCommGroup W] [Module ℝ W] (p : Pool A)
    (c : ℝ) (f : A → W) : p.avg (fun a => c • f a) = c • p.avg f := by
  rw [Pool.avg,Pool.avg,Finset.smul_sum]
  exact sum_congr rfl (fun _ _ => smul_comm _ _ _)

theorem defect_sum (X : Rot E) : vector X⁻¹ + vector X = -frame (defect X) := by
  rw [vector_eq,vector_eq,defect_expand,add_comm]
  have vn (M : E →L[ℝ] E) : vec (-M) = -vec M := by
    apply mat_injective
    rw [map_neg,mat_vec,mat_vec]
  simp only [frame,vn,vec_add,smul_neg,smul_add,neg_neg]

theorem coin_vector (X : Rot E) (a : Mark E) :
    fair.avg (fun b => action (a,b) (vector X)) = (-(1/2:ℝ)) • frame (spun (defect X) a.2) := by
  rw [fair_avg,action_vector,action_vector,← defect_action,neg_smul,← smul_neg,← defect_sum]
  simp only [signed,flip,ite_true,Bool.false_eq_true,ite_false,mul_inv_rev,inv_inv,mul_assoc]

theorem drift_formula (X : Rot E) (law : Law E) :
    ((sample law).avg action) (vector X) =
      (-(1/2:ℝ)) • (lawPool law).avg (fun a => frame (spun (defect X) a.2)) := by
  rw [← Pool.apply,sample,Pool.avg_pair]
  simp only [coin_vector,Pool.smul]

theorem StepMix.drift (h : StepMix law r X) (size : ‖vector X‖^2 ≤ 4*r) :
    ‖((sample law).avg action) (vector X)‖^2 ≤ 16*r^2 := by
  have bb (a : Mark E) : ⟪frame (spun (defect X) a.2),
      (lawPool law).avg (fun v => frame (spun (defect X) v.2))⟫ ≤
        4*r*‖vector X‖^2+16*r^2 := by
    rw [← Pool.right]
    exact h.cross a.2
  have b := (lawPool law).bound (fun a _ => bb a)
  let F := fun a : Mark E => frame (spun (defect X) a.2)
  have d := ((lawPool law).left F ((lawPool law).avg F)).symm.trans_le b
  rw [real_inner_self_eq_norm_sq] at d
  unfold F at d
  have a := mul_le_mul_of_nonneg_left size ((sq_nonneg _).trans size)
  rw [drift_formula,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by norm_num),mul_pow]
  linarith only [a,d,sq_nonneg r]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The square of a product of displacements is a symmetric linear trace test. It does not depend on the sign. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}

theorem signed_defect (X : Rot E) (a : Draw E) :
    defect (signed X a) = spun (defect X) a.1.2 := by
  rw [signed,defect_action,flip]
  split
  · rw [defect_inv]
  · rfl

theorem multiply_error (X Y : Rot E) :
    vector (Y*X)-vector Y-vector X = frame ((op Y-1)*(op X-1)) := by
  rw [vector,vector,vector,sub_sub_sub_cancel_right,point,point,point,point,map_one,
    map_mul op,← frame_sub,← frame_sub,← frame_sub,sub_mul,mul_sub,one_mul,mul_one]

theorem noise_value (X Y : Rot E) (a : Draw E) :
    ‖vector (Y*signed X a)-vector Y-action a (vector X)‖^2 =
    tau (defect Y * spun (defect X) a.1.2) := by
  rw [action_vector,multiply_error,frame_square,transpose_mul,mul_assoc,
    ← mul_assoc (adjoint (op Y-1)),defect_right,tau_comm (adjoint (op (signed X a)-1)),
    mul_assoc,← signed_defect X a]
  rfl

theorem StepMix.noise (h : StepMix law r X) (Y : Rot E) :
    (sample law).avg (fun a =>
      ‖vector (Y*signed X a)-vector Y-action a (vector X)‖^2) ≤
        4*r*‖vector Y‖^2+16*r^2 := by
  simp only [noise_value,sample,Pool.avg_pair,Pool.const]
  exact h Y

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
