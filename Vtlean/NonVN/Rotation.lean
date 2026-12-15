import Vtlean.NonVN.Walk
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Orthogonal actions and the averaging operator

The shift after revealing a first step with n further steps left is
called jump n. The action is always on the left, while the walk
multiplies successive letters on the right.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking Info
variable {S : Finset G} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar uniform expectation over the generators. -/
def avg (S : Finset G) (f : G → ℝ) := ∑ s ∈ S, uniform S s * f s

omit [Group G] in
theorem avg_add (S : Finset G) (f g : G → ℝ) :
    avg S (fun s => f s+g s) = avg S f + avg S g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

omit [Group G] in
theorem avg_sub (S : Finset G) (f g : G → ℝ) :
    avg S (fun s => f s-g s) = avg S f - avg S g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

omit [Group G] in
theorem avg_mul (S : Finset G) (c : ℝ) (f : G → ℝ) :
    avg S (fun s => c*f s) = c * avg S f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => mul_left_comm _ _ _)

omit [Group G] in
theorem avg_mul_right (S : Finset G) (c : ℝ) (f : G → ℝ) :
    avg S (fun s => f s*c) = avg S f*c := by
  simp only [avg,Finset.sum_mul,mul_assoc]

omit [Group G] in
theorem avg_sum {ι : Type*} (T : Finset ι) (f : G → ι → ℝ) :
    avg S (fun g => ∑ i ∈ T, f g i) = ∑ i ∈ T, avg S (fun g => f g i) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_const (h : Marking S) (c : ℝ) : avg S (fun _ => c) = c := by
  rw [avg,←Finset.sum_mul,h.law_uniform.mass,one_mul]

omit [Group G] in
theorem avg_le {f g : G → ℝ} (h : ∀ t ∈ S, f t ≤ g t) : avg S f ≤ avg S g :=
  Finset.sum_le_sum fun _ ht => mul_le_mul_of_nonneg_left (h _ ht)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

omit [Group G] in
theorem avg_nonneg {f : G → ℝ} (h : ∀ t ∈ S, 0 ≤ f t) : 0 ≤ avg S f :=
  Finset.sum_nonneg fun _ ht => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (h _ ht)

theorem le_card_avg {f : G → ℝ} (h : Marking S) (hf : ∀ t ∈ S, 0 ≤ f t) {s : G} (hs : s ∈ S) :
    f s ≤ S.card * avg S f := by
  have hu : uniform S s * f s ≤ avg S f :=
    Finset.single_le_sum (f:=fun t => uniform S t * f t)
      (fun t ht => mul_nonneg (h.law_uniform.nonneg _ ht) (hf _ ht)) hs
  exact (inv_mul_le_iff₀ h.card_pos).mp hu

theorem avg_inv (h : Marking S) (f : G → ℝ) : avg S (fun x => f x⁻¹) = avg S f := by
  unfold avg
  exact Finset.sum_bij' (fun x _ => x⁻¹) (fun x _ => x⁻¹)
    (fun x hx => h.symm x hx) (fun x hx => h.symm x hx)
    (fun x _ => inv_inv x) (fun x _ => inv_inv x) (fun _ _ => rfl)

/-- A group homomorphism by contractions. It is automatically isometric. -/
structure Rotation (G : Type u) [Group G] (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  act : G →* (E →L[ℝ] E)
  contr : ∀ g, ‖act g‖ ≤ 1

namespace Rotation
variable (a : Rotation G E)

theorem norm_le (x : G) (v : E) : ‖a.act x v‖ ≤ ‖v‖ :=
  ((a.act x).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (a.contr x))

@[simp] theorem cancel (x : G) (v : E) : a.act x⁻¹ (a.act x v) = v := by
  rw [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self]

@[simp] theorem cancel' (x : G) (v : E) : a.act x (a.act x⁻¹ v) = v := by
  simpa using a.cancel x⁻¹ v

@[simp] theorem preserves (x : G) (v : E) : ‖a.act x v‖ = ‖v‖ := by
  apply le_antisymm (a.norm_le _ _)
  simpa only [a.cancel] using a.norm_le x⁻¹ (a.act x v)

@[simp] theorem inner_preserves (x : G) (v z : E) : ⟪a.act x v,a.act x z⟫ = ⟪v,z⟫ := by
  have hh := norm_sub_sq_real (a.act x v) (a.act x z)
  rw [←map_sub,a.preserves,a.preserves,a.preserves,norm_sub_sq_real] at hh
  linarith

theorem pair (x : G) (v z : E) : ⟪z,a.act x v⟫ = ⟪a.act x⁻¹ z,v⟫ := by
  simpa only [a.cancel] using (a.inner_preserves x⁻¹ z (a.act x v)).symm

def step (S : Finset G) : E →L[ℝ] E :=
  ∑ t ∈ S, uniform S t • a.act t

theorem step_apply (S : Finset G) (v : E) :
    a.step S v = ∑ t ∈ S, uniform S t • a.act t v := by
  simp only [step,sum_apply,smul_apply]

theorem step_le (h : Marking S) (v : E) : ‖a.step S v‖ ≤ ‖v‖ := by
  rw [a.step_apply]
  apply (norm_sum_le _ _).trans
  apply le_of_eq
  calc
    _ = ∑ t ∈ S, uniform S t * ‖v‖ := Finset.sum_congr rfl fun t ht => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.law_uniform.nonneg t ht),a.preserves]
    _ = _ := avg_const h _

def delta (v : E) (x : G) := a.act x v-v

def jump (S : Finset G) (v : E) (n : ℕ) (t : G) :=
  a.act t (((a.step S)^n) v) - ((a.step S)^(n+1)) v

theorem step_pair (h : Marking S) (v z : E) : ⟪z,a.step S v⟫ = ⟪a.step S z,v⟫ := by
  simp only [step_apply,inner_sum,sum_inner,real_inner_smul_right,real_inner_smul_left,a.pair]
  exact avg_inv h (fun t => ⟪a.act t z,v⟫)

theorem avg_inner (S : Finset G) (v z : E) :
    avg S (fun t => ⟪z,a.act t v⟫) = ⟪z,a.step S v⟫ := by
  simp only [avg,step_apply,inner_sum,real_inner_smul_right]

theorem energy_identity (h : Marking S) (v : E) :
    avg S (fun t => ‖a.delta v t‖^2) = 2*⟪v,v-a.step S v⟫ := by
  simp only [delta,norm_sub_sq_real,a.preserves]
  have hm : avg S (fun s => ⟪a.act s v,v⟫) = ⟪v,a.step S v⟫ := by
    rw [real_inner_comm (a.step S v) v]
    simp only [avg,step_apply,sum_inner,real_inner_smul_left]
  rw [avg_add,avg_sub,avg_const h,avg_mul,hm,inner_sub_right,
    real_inner_self_eq_norm_sq]
  ring

theorem jump_spread (h : Marking S) (v : E) (n : ℕ) :
    avg S (fun t => ‖a.jump S v n t‖^2) =
      ‖((a.step S)^n) v‖^2 - ‖((a.step S)^(n+1)) v‖^2 := by
  let w := ((a.step S)^n) v
  have he : ((a.step S)^(n+1)) v = a.step S w := by rw [pow_succ',mul_apply_eq_comp]
  unfold jump
  rw [he]
  change avg S (fun t => ‖a.act t w - a.step S w‖^2) = ‖w‖^2 - ‖a.step S w‖^2
  have hm : avg S (fun s => ⟪a.act s w,a.step S w⟫) = ‖a.step S w‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [avg,step_apply,sum_inner,real_inner_smul_left]
  simp only [norm_sub_sq_real, a.preserves]
  rw [avg_add,avg_sub,avg_const h,avg_const h,avg_mul,hm]
  ring

theorem spread_mono (h : Marking S) (v : E) :
    ‖a.step S v‖^2-‖a.step S (a.step S v)‖^2 ≤ ‖v‖^2-‖a.step S v‖^2 := by
  have hh := sq_nonneg ‖v-a.step S (a.step S v)‖
  rw [norm_sub_sq_real,a.step_pair h,real_inner_self_eq_norm_sq] at hh
  linarith

theorem spread_le_energy (h : Marking S) (v : E) :
    ‖v‖^2-‖a.step S v‖^2 ≤ avg S (fun t => ‖a.delta v t‖^2) := by
  rw [a.energy_identity h,inner_sub_right,real_inner_self_eq_norm_sq]
  have hh := sq_nonneg ‖v-a.step S v‖
  rw [norm_sub_sq_real] at hh
  linarith

theorem jump_energy (h : Marking S) (v : E) (n : ℕ) :
    avg S (fun t => ‖a.jump S v n t‖^2) ≤ avg S (fun t => ‖a.delta v t‖^2) := by
  rw [a.jump_spread h]
  induction n with
  | zero => simpa using a.spread_le_energy h v
  | succ n ih =>
    rw [pow_succ' _ (n+1),pow_succ' _ n,mul_apply_eq_comp,mul_apply_eq_comp]
    rw [pow_succ' _ n,mul_apply_eq_comp] at ih
    exact (a.spread_mono h _).trans ih

theorem drift_le (h : Marking S) (v : E) (n : ℕ) :
    ‖((a.step S)^n) v-a.step S (((a.step S)^n) v)‖ ≤ ‖v-a.step S v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,←map_sub]
    exact (a.step_le h _).trans ih

theorem shift_le (h : Marking S) (v : E) (n : ℕ) :
    ‖((a.step S)^n) v-v‖ ≤ n*‖v-a.step S v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ,add_mul,one_mul,add_comm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (((a.step S)^n) v) _).trans
    rw [norm_sub_rev (a.step S _)]
    exact add_le_add (a.drift_le h _ _) ih

/-- The low-energy input only needs a small norm of v−Pv. There is no
spectral-support hypothesis in the estimate below. -/
theorem jump_error (h : Marking S) (v : E) (n : ℕ) :
    avg S (fun t => ‖a.jump S v n t - a.delta v t‖^2) ≤
      8*((n:ℝ)+1)*‖v-a.step S v‖^2 := by
  let u := ((a.step S)^n) v
  let d := ‖v-a.step S v‖
  have hd : 0 ≤ d := norm_nonneg _
  have hw : ‖u-v‖ ≤ n*d := a.shift_le h v n
  have hu : ‖u-a.step S u‖ ≤ d := a.drift_le h v n
  have hx : ‖(u-v)-a.step S (u-v)‖ ≤ 2*d := by
    rw [map_sub,show u-v-(a.step S u-a.step S v) = (u-a.step S u)-(v-a.step S v) by abel,two_mul]
    exact norm_sub_le_of_le hu le_rfl
  have hsum : avg S (fun t => ‖a.delta (u-v) t‖^2) ≤ 4*n*d^2 := by
    rw [a.energy_identity h]
    have he := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hw hx (norm_nonneg _) (by positivity)))
    linarith
  have he : ∀ t, a.jump S v n t - a.delta v t = a.delta (u-v) t - (a.step S u-u) := by
    intro t
    unfold jump delta
    rw [map_sub,pow_succ',mul_apply_eq_comp]
    unfold u
    abel
  simp_rw [he]
  calc
    _ ≤ avg S (fun t => 2*‖a.delta (u-v) t‖^2+2*‖a.step S u-u‖^2) :=
      avg_le (fun _ _ => squared_triangle _ _)
    _ ≤ _ := by
      rw [avg_add,avg_mul,avg_const h,norm_sub_rev (a.step S u)]
      change _ ≤ 8*((n:ℝ)+1)*d^2
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg d]

end Rotation

end Vtlean.NonVN
