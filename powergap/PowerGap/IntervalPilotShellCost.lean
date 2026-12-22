/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotBalancedAdjoint
public import PowerGap.IntervalPilotDiscParseval
public import PowerGap.IntervalPilotFlatPair
public import PowerGap.IntervalPilotSampleSelection
public import PowerGap.PilotPrelude
public import PowerGap.Tilt

/-! Iteration on subsets only. Each use of the recording maps has exactly the same length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {r : ℝ} {n : ℕ} {x : B → V}

variable {J : Type} {s : Finset B} {c : Finset J}
  {g : Batch A n → B → J} {z : J → V}

theorem Records.iterate (h : Records p T x g z r c s) (hc : c.Nonempty) (hs : s.Nonempty)
    (k : ℕ) (many : 3*(100000000*c.card)^k ≤ s.card) :
    ‖(Pool.uniform hs).avg x‖^2 + k*(r/4000000) ≤ 4*r := by
  induction k generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact ((Pool.uniform hs).size x).trans ((Pool.uniform hs).bound h.size)
  | succ k ih =>
    have cp := hc.card_pos
    have pos : 0 < 100000000*c.card := by positivity
    have three : 3 ≤ s.card := (Nat.le_mul_of_pos_right _ (pow_pos pos (k+1))).trans many
    obtain ⟨a,ha,sub,card,hi⟩ := h.step hs three
    have b : 3*(100000000*c.card)^k ≤ a.card := by
      apply le_of_mul_le_mul_left _ pos
      rw [mul_comm _ (3*_ ),mul_assoc,← pow_succ]
      exact many.trans card
    have u := ih (h.restrict sub) ha b
    rw [Nat.cast_succ]
    linarith only [u,hi]

theorem Records.count (h : Records p T x g z r c s) (hc : c.Nonempty) :
    s.card < 3*(100000000*c.card)^16000001 := by
  by_contra! many
  have cp := hc.card_pos
  have hs := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) many)
  have b := h.iterate hc hs 16000001 many
  norm_num at b
  linarith only [sq_nonneg ‖(Pool.uniform hs).avg x‖,h.pos,b]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A fair sign symmetrizes the drift of an independent random conjugation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

def lawPool (law : Law E) : Pool (Mark E) := ⟨law.atoms,law.mass,law.pos,law.total⟩

def fair : Pool Bool where
  supp := univ
  weight _ := 1/2
  pos _ _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

def sample (law : Law E) := (lawPool law).pair fair

abbrev Draw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Mark E × Bool

theorem fair_avg {V : Type} [AddCommGroup V] [Module ℝ V] (f : Bool → V) :
    fair.avg f = (1/2:ℝ) • (f true + f false) := by
  simp only [Pool.avg,fair,Fintype.sum_bool,smul_add]

def flip (a : Draw E) (X : Rot E) := if a.2 then X⁻¹ else X

def signed (X : Rot E) (a : Draw E) := a.1.2 * flip a X * a.1.2⁻¹

def action (a : Draw E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  op (adRot a.1.2 * (if a.2 then commIsometry ℝ E E else 1))

def vector (X : Rot E) := point X - point 1

theorem action_iso (law : Law E) : Preserves (sample law) (action (E := E)) := by
  intro a _ v
  exact (adRot a.1.2 * (if a.2 then commIsometry ℝ E E else 1)).norm_map v

theorem swap_point (X : Rot E) :
    commIsometry ℝ E E (point X) = point X⁻¹ := by
  unfold point frame
  rw [map_smul]
  congr 1
  apply mat_injective
  rw [mat_swap,mat_vec,mat_vec,adj_op_inv]

theorem action_point (X : Rot E) (a : Draw E) : action a (point X) = point (signed X a) := by
  unfold action signed flip
  split
  · change adRot a.1.2 (commIsometry ℝ E E (point X)) = _
    rw [swap_point,point,ad_word]
    rfl
  · change adRot a.1.2 (point X) = _
    rw [point,ad_word]
    rfl

theorem action_vector (X : Rot E) (a : Draw E) : action a (vector X) = vector (signed X a) := by
  rw [vector,map_sub,action_point,action_point,show signed 1 a = 1 by simp [signed,flip]]
  rfl

theorem vector_sub (X Y : Rot E) : ‖vector X-vector Y‖ = separation X Y := by
  rw [vector,vector,sub_sub_sub_cancel_right]
  rfl

theorem vector_eq (X : Rot E) : vector X = frame (op X-1) := by
  rw [frame_sub,vector,point,point,map_one]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The displacement of a rotation has identical left and right squared moduli. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

def defect (X : Rot E) := (op X-1)*adjoint (op X-1)

theorem defect_expand (X : Rot E) :
    defect X = -((op X-1)+(op X⁻¹-1)) := by
  rw [defect,map_sub,adj_op_inv,adjoint_one,sub_mul,mul_sub,← map_mul op,
    mul_inv_cancel,map_one,mul_one,one_mul]
  abel

theorem defect_inv (X : Rot E) : defect X⁻¹ = defect X := by
  rw [defect_expand,defect_expand,inv_inv,add_comm]

theorem defect_symm (X : Rot E) : adjoint (defect X) = defect X := by
  rw [defect,transpose_mul,adjoint_adjoint]

theorem defect_right (X : Rot E) : adjoint (op X-1)*(op X-1) = defect X := by
  conv => rhs; rw [← defect_inv,defect]
  simp only [map_sub,adj_op_inv,adjoint_one,inv_inv]

theorem defect_trace (X : Rot E) : tau (defect X) = ‖vector X‖^2 := by
  rw [vector_eq,frame_square,defect_right]

theorem defect_bound (X : Rot E) : ‖defect X‖ ≤ 4 := by
  have b : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  have c : ‖op X-1‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [norm_op X,b])
  rw [defect]
  refine (norm_mul_le _ _).trans ?_
  rw [adjoint.norm_map,← sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) c 2).trans (by norm_num)

theorem defect_action (U X : Rot E) : defect (U*X*U⁻¹) = spun (defect X) U := by
  rw [defect_expand,defect_expand,spun,adj_op_inv,mul_inv_rev,mul_inv_rev,inv_inv,
    ← mul_assoc]
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_neg,neg_mul,mul_one,
    ← map_mul op,mul_inv_cancel,map_one]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Scaling the symmetric first moment test to unnormalized squared displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

def Mixes (law : Law E) (r : ℝ) : Prop :=
  ∀ B M : E →L[ℝ] E, ‖B‖ ≤ 4 → ‖M‖ ≤ 4 → adjoint M = M →
    law.mean (fun U => tau (B*spun M U)) ≤ tau B * tau M + 16*r^2

omit [FiniteDimensional ℝ E] in
theorem quarter (h : ‖B‖ ≤ 4) : ‖(1/4:ℝ) • B‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [h]

theorem scaled_mean (law : Law E) (B M : E →L[ℝ] E) :
    law.mean (fun U => tau (((1/4:ℝ) • B)*spun ((1/4:ℝ) • M) U)) =
      (1/4:ℝ)*((1/4:ℝ)*law.mean (fun U => tau (B*spun M U))) := by
  simp only [spun,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,law.factor]

variable {t i h q : ℕ} {big : 6000001 ≤ t} {Q : Submodule ℝ E}
  {A : Type} [Finite A] [DecidableEq (Rot E)] {s : Finset A} {R : A → Rot E}
  {J K : E →L[ℝ] E}

theorem mixes_of_design (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (tiny : 64*(dR Q+1)*(dR E)⁻¹ ≤ r^2) : Mixes law r := by
  let := Ready.nontrivial p
  intro B M b m s
  have a : adjoint ((1/4:ℝ) • M) = (1/4:ℝ) • M := by
    rw [map_smulₛₗ,conj_trivial,s]
  have e := (le_abs_self _).trans ((d.linear p (quarter m) a (quarter b)).trans tiny)
  rw [scaled_mean,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  linarith only [e]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! For signed mixing only a single squared displacement is tested at a time. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
set_option exponentiation.threshold 1200000

omit [DecidableEq (Rot E)]

def StepMix (law : Law E) (r : ℝ) (X : Rot E) :=
  ∀ Y : Rot E, law.mean (fun U => tau (defect Y*spun (defect X) U)) ≤
    4*r*‖vector Y‖^2+16*r^2

theorem Mixes.step (h : Mixes law r) (size : ‖vector X‖^2 ≤ 4*r) : StepMix law r X := by
  intro Y
  have a := h _ _ (defect_bound Y) (defect_bound X) (defect_symm X)
  rw [defect_trace,defect_trace] at a
  exact a.trans (by linarith only [mul_le_mul_of_nonneg_left size (sq_nonneg ‖vector Y‖)])

theorem StepMix.cross (h : StepMix law r X) (U : Rot E) :
    (lawPool law).avg (fun a =>
      ⟪frame (spun (defect X) U),frame (spun (defect X) a.2)⟫) ≤
        4*r*‖vector X‖^2+16*r^2 := by
  have a := h (U*X*U⁻¹)
  rw [← defect_trace,defect_action,spun_tau,defect_trace] at a
  simp only [frame_inner,spun_symm (defect_symm X)]
  exact a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Averaging the two signs leaves only the squared displacement. Two independent rotations estimate the norm of the remaining drift. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The square of a product of displacements is a symmetric linear trace test. It does not depend on the sign. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Drift and noise estimates for a product of independent signed conjugates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

def leftAction (Y : Rot E) : Rot (E ⊗[ℝ] E) := congrIsometry Y (1 : Rot E)

theorem left_vec (Y : Rot E) (M : E →L[ℝ] E) :
    leftAction Y (vec M) = vec (op Y*M) := by
  apply mat_injective
  ext y
  rw [mat_vec]
  have e := mat_action Y (1 : Rot E) (vec M) y
  rw [mat_vec] at e
  exact e

theorem left_vector (Y Z : Rot E) :
    vector (Y*Z)-vector Y = leftAction Y (vector Z) := by
  rw [vector_eq,vector_eq,vector_eq,← frame_sub,map_mul op,sub_sub_sub_cancel_right,
    frame,frame,map_smul,left_vec,mul_sub,mul_one]

abbrev data (law : Law E) := subtractMean (sample law) action

theorem signed_drift (law : Law E) (X Y : Rot E) :
    (sample law).avg (increment vector (signed X) (data law) (vector X) Y) =
      leftAction Y (((sample law).avg action) (vector X)) := by
  have a := (action_iso law).center.on_vec (vector X)
  unfold increment data
  simp only [left_vector,← action_vector]
  rw [Pool.sub,a,sub_zero]
  exact ((sample law).lin (leftAction Y).toLinearEquiv.toLinearMap
    (fun a => action a (vector X))).trans (congrArg (leftAction Y)
      ((sample law).apply action (vector X)))

theorem signed_error (law : Law E) (X Y : Rot E) (a : Draw E) :
    ‖increment vector (signed X) (data law) (vector X) Y a‖^2 ≤
      2*‖vector (Y*signed X a)-vector Y-action a (vector X)‖^2 +
      2*‖((sample law).avg action) (vector X)‖^2 := by
  rw [increment,data,subtractMean,sub_apply,sub_sub_eq_add_sub,add_sub_right_comm,norm_add_sq_real]
  linarith only [twice_dot (vector (Y*signed X a)-vector Y-action a (vector X))
    (((sample law).avg action) (vector X))]

theorem StepMix.localError (h : StepMix law r X) (size : ‖vector X‖^2 ≤ 4*r) :
    LocalError (sample law) (data law) (vector X) vector (signed X) r where
  start := sub_self _
  size := size
  drift Y := by
    rw [signed_drift,(leftAction Y).norm_map]
    exact h.drift size
  noise Y := by
    have b := (sample law).mono (fun a _ => signed_error law X Y a)
    rw [Pool.add,Pool.mul,Pool.const] at b
    linarith only [b,h.noise Y,h.drift size]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Every signed product is short. The bit cost comes entirely from a single net for the full word ball. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}

theorem batch_mem {A G : Type} [Monoid G] [DecidableEq G] {u : A → G} {p : Pool A}
    {d : Finset G} (short : ∀ a ∈ p.supp, u a ∈ d^m) (n : ℕ)
    {b : Batch A n} (hb : b ∈ (p.batch n).supp) : product u n b ∈ d^(n*m) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product,Nat.succ_mul,pow_add]
    have b₀ : b ∈ (p.batch n).supp ×ˢ p.supp := hb
    exact mul_mem_mul (ih (mem_product.mp b₀).1) (short b.2 (mem_product.mp b₀).2)

omit [FiniteDimensional ℝ E] in
theorem signed_mem (sym : D⁻¹ = D) (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (x : X ∈ D)
    (a : Draw E) (ha : a ∈ (sample law).supp) : signed X a ∈ D^(4*q+1) := by
  have a₀ : a ∈ law.atoms ×ˢ fair.supp := ha
  have y : flip a X ∈ D^1 := by
    have w := word_inv sym (show X ∈ D^1 by simpa)
    unfold flip
    split
    · exact w
    · simpa
  rw [show 4*q+1 = 2*q+1+2*q by omega]
  exact turn_word sym y (short _ (mem_product.mp a₀).1)

def readout (f : Rot E → Rot E) (R : I → Rot E) (n : ℕ)
    (b : Batch (Draw E) n) (i : I) := f (product (signed (R i)) n b)

theorem record_net (one : 1 ∈ D) (sym : D⁻¹ = D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (letters : ∀ i ∈ s, R i ∈ D)
    (space : n*(4*q+1) ≤ m) (net : Net (D^m) ε c) :
    ∃ f : Rot E → Rot E, ∀ b ∈ ((sample law).batch n).supp, ∀ i ∈ s,
      readout f R n b i ∈ c ∧
      ‖vector (product (signed (R i)) n b)-vector (readout f R n b i)‖^2 ≤ ε^2 := by
  obtain ⟨f,h⟩ := net.assign
  refine ⟨f,fun b hb i hi => ?_⟩
  have z := h _ (pow_subset_pow_right one space
    (batch_mem (signed_mem sym short (letters _ hi)) n hb))
  refine ⟨z.1,?_⟩
  rw [vector_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) z.2 2

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A small coarse net for a word ball bounds the number of separated rotations in every fine shell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}

def multiplicity (b : ℕ) := 3*(100000000*b)^16000001

theorem inside_shell (hr : 0 < ρ) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (mix : ∀ i ∈ s, ‖vector (R i)‖^2 ≤ 4*ρ^2 → StepMix law r (R i)) (fine : ρ^2 ≤ r)
    (n₀ : 0 < n) (small : 1000000*(n:ℝ)*r ≤ 1)
    (slack : 1000000*(n:ℝ)*r^2 ≤ ρ^2) (room : 1000000*ε^2 ≤ n*ρ^2)
    (space : n*(4*q+1) ≤ m) (net : Net (D^m) ε c)
    (letters : ∀ i ∈ s, R i ∈ D) (ball : ∀ i ∈ s, separation (R i) 1 ≤ 2*ρ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ < separation (R i) (R j)) :
    s.card < multiplicity c.card := by
  have a : ∀ i ∈ s, ‖vector (R i)‖^2 ≤ 4*ρ^2 := by
    intro i hi
    refine (pow_le_pow_left₀ (norm_nonneg _) (ball _ hi) 2).trans ?_
    exact le_of_eq (by ring)
  have u : 1 ≤ (n:ℝ) := by exact_mod_cast n₀
  have nr : 0 ≤ r := (sq_nonneg ρ).trans fine
  have a' (i : I) (hi : i ∈ s) : ‖vector (R i)‖^2 ≤ 4*r :=
    (a i hi).trans (mul_le_mul_of_nonneg_left fine (by norm_num))
  have e : 2048*ρ^2 ≤ 1 := by
    linarith only [small,mul_le_mul_of_nonneg_right u nr,fine,nr]
  have v : 16*r^2 ≤ ρ^2/128 := by
    linarith only [slack,mul_le_mul_of_nonneg_right u (sq_nonneg r),sq_nonneg r]
  obtain ⟨f,hf⟩ := record_net one sym short letters space net
  have w : Records (sample law) action (fun i => vector (R i)) (readout f R n)
      vector (ρ^2) c s := by
    refine ⟨action_iso law,by positivity,e,n₀,a,fun i hi => ((mix i hi (a i hi)).drift (a' _ hi)).trans v,?_,?_,
      fun b hb i hi => (hf b hb i hi).1⟩
    · intro i hi j hj ne
      rw [vector_sub]
      exact pow_lt_pow_left₀ (sep _ hi _ hj ne) hr.le (by decide)
    intro i hi
    exact ((mix i hi (a i hi)).localError (a' i hi)).fit (action_iso law).center nr
      small slack room (fun b hb => (hf b hb i hi).2)
  exact w.count (net.nonempty ⟨1,one_mem_pow one⟩)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Pass from a fine packing of letters to a coarse packing of words by induction on the number of doublings of the radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}

def Separated (R : I → Rot E) (s : Finset I) (ρ : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ < separation (R i) (R j)

omit [DecidableEq (Rot E)] in
theorem partition_step (hr : 0 < ρ)
    (bound : ∀ a ⊆ s, ∀ x ∈ s, (∀ i ∈ a, separation (R i) (R x) ≤ 2*ρ) → a.card ≤ N) :
    ∃ b ⊆ s, Separated R b (2*ρ) ∧ s.card ≤ b.card*N := by
  classical
  obtain ⟨b,sub,ap,cl⟩ := net_exists s (fun i => point (R i)) (show 0 ≤ 2*ρ by positivity)
  refine ⟨b,sub,ap,?_⟩
  rcases s.eq_empty_or_nonempty with e|hs
  · simp [e]
  let : Nonempty I := ⟨hs.choose⟩
  choose! f into near using cl
  rw [card_eq_sum_card_fiberwise into]
  have a : ∀ x ∈ b, (s.filter (fun i => f i = x)).card ≤ N := by
    intro x hx
    refine bound _ (filter_subset _ _) _ (sub hx) ?_
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact near _ (mem_filter.mp hi).1
  simpa only [sum_const,smul_eq_mul] using sum_le_sum a

theorem letter_top (hr : 0 < ρ) (coarse : ε ≤ ρ) (sep : Separated R s ρ)
    (inc : s ⊆ S) (one : 1 ∈ D) (le : 1 ≤ m) (diff : relatives S R ⊆ D)
    (top : ∀ b ⊆ D^m, Apart b ε → b.card ≤ N) : s.card ≤ N := by
  rcases s.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  let f (x : I) := (R i)⁻¹ * R x
  have far : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ρ < separation (f x) (f y) :=
    fun x hx y hy ne => (sep x hx y hy ne).trans_eq (separation_left _ _ _).symm
  rw [← Apart.card_image hr.le far]
  apply top _ _ ((Apart.image far).mono coarse)
  intro V hV
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hV
  apply pow_subset_pow_right one le
  rw [pow_one]
  exact diff (mem_image.mpr ⟨(i,x),mem_product.mpr ⟨inc hi,inc hx⟩,rfl⟩)

theorem ladder (hr : 0 < ρ) (first : δ ≤ ρ) (last : ε ≤ 2^j*ρ)
    (sep : Separated R s ρ) (inc : s ⊆ S) (one : 1 ∈ D) (le : 1 ≤ m)
    (diff : relatives S R ⊆ D) (top : ∀ b ⊆ D^m, Apart b ε → b.card ≤ N)
    (shell : ∀ u, δ ≤ u → u < ε → ∀ a ⊆ S, ∀ x ∈ S, Separated R a u →
      (∀ i ∈ a, separation (R i) (R x) ≤ 2*u) → a.card ≤ multiplicity N) :
    s.card ≤ N*multiplicity N^j := by
  induction j generalizing s ρ with
  | zero =>
    rw [pow_zero,one_mul] at last
    rw [pow_zero,mul_one]
    exact letter_top hr last sep inc one le diff top
  | succ j ih =>
    by_cases a : ε ≤ ρ
    · refine (letter_top hr a sep inc one le diff top).trans (Nat.le_mul_of_pos_right _ ?_)
      have np := top {1} (singleton_subset_iff.mpr (one_mem_pow one))
        (fun _ hi _ hj ne => (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim)
      rw [card_singleton] at np
      unfold multiplicity
      positivity
    obtain ⟨b,sub,hb,k⟩ := partition_step hr
      (fun f sf i hi u => shell ρ first (lt_of_not_ge a) f (sf.trans inc) i (inc hi)
        (fun x hx y hy => sep x (sf hx) y (sf hy)) u)
    rw [pow_succ,mul_assoc] at last
    rw [pow_succ,← mul_assoc]
    exact k.trans (Nat.mul_le_mul_right _
      (ih (by positivity) (by linarith only [first,hr]) last hb (sub.trans inc)))

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Amplifying a packing of letters to a packing of short words at a prescribed coarser scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}

structure Feasible (law : Law E) (q m : ℕ) (ρ ε : ℝ) : Prop where
  length : ∃ (r : ℝ) (n : ℕ), Mixes law r ∧ ρ^2 ≤ r ∧ 0 < n ∧
    1000000*(n:ℝ)*r ≤ 1 ∧ 1000000*(n:ℝ)*r^2 ≤ ρ^2 ∧ 1000000*ε^2 ≤ n*ρ^2 ∧ n*(4*q+1) ≤ m

structure FeasibleOn (law : Law E) (D : Finset (Rot E)) (q m : ℕ) (ρ ε : ℝ) : Prop where
  length : ∃ (r : ℝ) (n : ℕ), (∀ X ∈ D, ‖vector X‖^2 ≤ 4*ρ^2 → StepMix law r X) ∧
    ρ^2 ≤ r ∧ 0 < n ∧
    1000000*(n:ℝ)*r ≤ 1 ∧ 1000000*(n:ℝ)*r^2 ≤ ρ^2 ∧ 1000000*ε^2 ≤ n*ρ^2 ∧ n*(4*q+1) ≤ m

omit [DecidableEq (Rot E)] in
theorem Feasible.expand (u : Feasible law q m ρ ε) (D : Finset (Rot E)) :
    FeasibleOn law D q m ρ ε := by
  obtain ⟨r,n,mix,fine,h,a,b,c,e⟩ := u.length
  exact ⟨r,n,fun _ _ z => mix.step (z.trans (mul_le_mul_of_nonneg_left fine (by norm_num))),
    fine,h,a,b,c,e⟩

theorem multiplicity_mono {b : ℕ} (h : b ≤ N) : multiplicity b ≤ multiplicity N := by
  unfold multiplicity
  have a (j : ℕ) : 3*(100000000*b)^j ≤ 3*(100000000*N)^j := by gcongr
  exact a 16000001

theorem shell_count (hr : 0 < ρ) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (diff : relatives S R ⊆ D) (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (ready : FeasibleOn law (relatives S R) q m ρ ε) (net : Net (D^m) ε c)
    (sub : s ⊆ S) {x : I} (hx : x ∈ S) (sep : Separated R s ρ)
    (close : ∀ i ∈ s, separation (R i) (R x) ≤ 2*ρ) :
    s.card ≤ multiplicity c.card := by
  obtain ⟨r,n,mix,fine,h,a,slack,b,l⟩ := ready.length
  let f := fun i => (R x)⁻¹ * R i
  have u : ∀ i ∈ s, f i ∈ D := fun i hi =>
    diff (mem_image.mpr ⟨(x,i),mem_product.mpr ⟨hx,sub hi⟩,rfl⟩)
  refine (inside_shell hr one sym short
    (fun i hi => mix (f i) (mem_image.mpr ⟨(x,i),mem_product.mpr ⟨hx,sub hi⟩,rfl⟩))
    fine h a slack b l net u ?_ ?_).le
  · intro i hi
    have e := separation_left (R x)⁻¹ (R i) (R x)
    rw [inv_mul_cancel] at e
    exact e.trans_le (close _ hi)
  intro i hi k hk w
  exact (sep _ hi _ hk w).trans_eq (separation_left _ _ _).symm

theorem amplify_on (ep : 0 < ε) (dp : 0 < δ) (last : ε ≤ 2^j*δ)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (le : 1 ≤ m) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (ready : ∀ ρ, δ ≤ ρ → ρ < ε → FeasibleOn law (relatives S R) q m ρ ε)
    (sub : s ⊆ S) (sep : Separated R s δ) (many : N*multiplicity N^j < s.card) :
    ∃ b ⊆ D^m, Apart b ε ∧ N < b.card := by
  by_contra! top
  obtain ⟨c,net⟩ := rot_net (D^m) ep.le
  apply many.not_ge
  refine ladder dp le_rfl last sep sub one le diff top ?_
  intro u du ue a sa x hx far near
  exact (shell_count (dp.trans_le du) one sym diff short (ready u du ue) net sa hx far near).trans
    (multiplicity_mono (top c net.subset net.apart))

theorem amplify (ep : 0 < ε) (dp : 0 < δ) (last : ε ≤ 2^j*δ)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (le : 1 ≤ m) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (ready : ∀ ρ, δ ≤ ρ → ρ < ε → Feasible law q m ρ ε)
    (sub : s ⊆ S) (sep : Separated R s δ) (many : N*multiplicity N^j < s.card) :
    ∃ b ⊆ D^m, Apart b ε ∧ N < b.card := by
  exact amplify_on ep dp last one sym le diff short (fun _ u v => (ready _ u v).expand _) sub sep many

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Choose the product length by rounding up the coarse radius divided by the squared fine radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000

theorem choose_steps (hp : 0 < ρ) (ep : 0 < ε) (small : 2000000*ε ≤ 1) (near : ρ < ε) :
    ∃ n : ℕ, 0 < n ∧ 1000000*(n:ℝ)*ρ^2 ≤ 1 ∧ 1000000*ε^2 ≤ n*ρ^2 := by
  let n := ⌈ε/ρ^2⌉₊
  have y : 0 < ε/ρ^2 := by positivity
  have p : 0 < n := Nat.ceil_pos.mpr y
  have a := (div_le_iff₀ (by positivity : 0 < ρ^2)).mp (Nat.le_ceil (ε/ρ^2))
  have b : (n:ℝ)-1 < ε/ρ^2 := by linarith only [Nat.ceil_lt_add_one y.le]
  rw [lt_div_iff₀ (by positivity)] at b
  have l := pow_le_pow_left₀ hp.le near.le 2
  have c := mul_le_mul_of_nonneg_right small ep.le
  refine ⟨n,p,?_,?_⟩
  · unfold n at *
    linarith only [b,l,small,c,ep]
  unfold n
  linarith only [a,c,ep]

theorem scale_small (big : 6000001 ≤ t) : 2000000*invPower t 100 ≤ 1 := by
  have a := invPower_gain big (by decide : 1 < 100) (by norm_num : (4:ℝ) ≤ 6000001)
  linarith only [a,invPower_tiny big (by decide : 1 ≤ 1)]

theorem steps_fit (big : 6000001 ≤ t) (low : invPower t 6950 ≤ ρ)
    (small : 1000000*(n:ℝ)*ρ^2 ≤ 1) :
    n*(4*1+1) ≤ t^13901 := by
  have a := pow_le_pow_left₀ (invPower_pos big _).le low 2
  rw [sq,invPower_mul,show 6950+6950 = 13900 by decide] at a
  have b : (n:ℝ)*invPower t 13900 ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) n),
      small,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ρ)]
  rw [invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),one_mul] at b
  have d : n ≤ t^13900 := by unfold power at b; exact_mod_cast b
  rw [show 13901 = 13900+1 by decide,pow_succ]
  exact Nat.mul_le_mul d (by omega)

theorem scale_span {a b : ℕ} (big : 6000001 ≤ t) (ha : 1 ≤ a) (hb : b ≤ t) :
    invPower t a ≤ 2^(t^2)*invPower t b := by
  have b' : t^b ≤ (2:ℕ)^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le b).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hb)
  refine (invPower_tiny big ha).trans ((by norm_num : (1:ℝ)/6000001 ≤ 1).trans ?_)
  rw [invPower,← div_eq_mul_inv,one_le_div (power_pos big _)]
  unfold power
  exact_mod_cast b'

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A constant loss in log packing on each doubling, summed over at most t squared doublings. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000

theorem shell_factor (big : 6000001 ≤ t) {k : ℕ} (p : 1 ≤ k) :
    multiplicity (2^k) ≤ 2^(k*t^2) := by
  have e (j : ℕ) : 3*(100000000*2^k)^j ≤ 2^(2+(27+k)*j) := by
    rw [pow_add, pow_mul, pow_add]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) _)
  refine (e 16000001).trans (Nat.pow_le_pow_right (by decide) ?_)
  have a := Nat.mul_le_mul_left k (Nat.pow_le_pow_left big 2)
  exact le_trans (by norm_num; omega) a

theorem full_cost (big : 6000001 ≤ t) {k : ℕ} (p : 1 ≤ k) :
    2^k * multiplicity (2^k)^(t^2) ≤ 2^(k*t^5) := by
  refine (Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left (shell_factor big p) (t^2))).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a : k ≤ k*t^4 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have b := Nat.mul_le_mul_left (k*t^4) (by omega : 2 ≤ t)
  rw [mul_assoc k (t^4) t,← pow_succ] at b
  have h : k*t^2*t^2 = k*t^4 := by ring
  rw [h]
  change k*t^4*2 ≤ k*t^5 at b
  omega

theorem pack_cost (big : 6000001 ≤ t) {d j k : ℕ} (d₀ : 0 < d) (l : j+5 ≤ k) :
    2^(d*t^j) * multiplicity (2^(d*t^j))^(t^2) ≤ 2^(d*t^k) := by
  have tp : 0 < t := by omega
  refine (full_cost big (by positivity : 0 < d*t^j)).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_assoc,← pow_add]
  exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp l)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
