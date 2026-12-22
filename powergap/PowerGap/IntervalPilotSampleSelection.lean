/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDesignAscent
public import PowerGap.PilotPrelude

/-! An integer schedule for a factor of 1.999 per round. At each rounding step the loss in cardinality is squared and multiplied by a fixed power of two. -/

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
variable {t j k n w z : ℕ}

def charges (t k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => 2*charges t k i+t^4

theorem charges_id (t k n : ℕ) : charges t k n+t^4 = 2^n*(k+t^4) := by
  induction n with
  | zero => simp [charges]
  | succ n ih => rw [charges,pow_succ' 2 n,mul_assoc,← ih]; omega

theorem charges_room (p : 0 < t) (lc : k+t^4 ≤ t^j) (nsmall : 2^n ≤ t^z)
    (lm : w ≤ n) : charges t k w+1 ≤ t^(z+j) := by
  have u : 1 ≤ t^4 := pow_pos p _
  refine (Nat.add_le_add_left u _).trans ?_
  rw [charges_id,pow_add]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) lm).trans nsmall) lc

def rounds (t w : ℕ) := 800*(Nat.log 2 (t^w)/799+1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem rounds_growth (t w : ℕ) :
    power t w < (1999/1000:ℝ)^rounds t w := by
  let b := Nat.log 2 (t^w)/799+1
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t^w)
  have g : t^w < 2^(799*b) :=
    a.trans_le (Nat.pow_le_pow_right (by decide) (by unfold b; omega))
  change power t w < (1999/1000:ℝ)^(800*b)
  have u : power t w < (2:ℝ)^(799*b) := by unfold power; exact_mod_cast g
  refine u.trans_le ?_
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem rounds_length (big : 6000001 ≤ t) (fit : (w+42)*800 ≤ z*799) :
    2^rounds t w ≤ t^z := by
  let b := Nat.log 2 (t^w)/799+1
  have p : 0 < t := by omega
  have a : 2^(799*b) ≤ t^(w+42) := by
    have k := Nat.pow_log_le_self 2 (pow_pos p w).ne'
    unfold b
    rw [mul_add,mul_one,pow_add,pow_add]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)).trans k)
      ((by decide : 2^799 ≤ 6000001^42).trans (Nat.pow_le_pow_left big 42))
  apply (Nat.pow_le_pow_iff_left (by decide : 799 ≠ 0)).mp
  change (2^(800*b))^799 ≤ _
  rw [← pow_mul,show 800*b*799=799*b*800 by omega,pow_mul _ (799*b)]
  refine (Nat.pow_le_pow_left a _).trans ?_
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right p fit

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Finite probability weights and averages of vector-valued functions. -/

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

structure Pool (A : Type) where
  supp : Finset A
  weight : A → ℝ
  pos : ∀ a ∈ supp, 0 ≤ weight a
  total : ∑ a ∈ supp, weight a = 1

namespace Pool

def avg {W : Type} [AddCommMonoid W] [Module ℝ W] (p : Pool A) (f : A → W) : W :=
  ∑ a ∈ p.supp, p.weight a • f a

variable (p : Pool A) {W : Type} [AddCommGroup W] [Module ℝ W]

theorem const (x : W) : p.avg (fun _ => x) = x := by
  rw [avg,← sum_smul,p.total,one_smul]

theorem add (f g : A → W) :
    p.avg (fun a => f a + g a) = p.avg f + p.avg g := by
  simp only [avg,smul_add,sum_add_distrib]

theorem sub (f g : A → W) :
    p.avg (fun a => f a - g a) = p.avg f - p.avg g := by
  simp only [avg,smul_sub,sum_sub_distrib]

theorem mul (r : ℝ) (f : A → ℝ) :
    p.avg (fun a => r*f a) = r*p.avg f := by
  simp only [avg,smul_eq_mul,mul_sum,mul_left_comm r]

theorem lin {U : Type} [AddCommGroup U] [Module ℝ U]
    (T : W →ₗ[ℝ] U) (f : A → W) : p.avg (fun a => T (f a)) = T (p.avg f) := by
  simp only [avg,map_sum,map_smul]

theorem left (f : A → V) (x : V) :
    p.avg (fun a => ⟪f a,x⟫) = ⟪p.avg f,x⟫ := by
  simp only [avg,sum_inner,real_inner_smul_left,smul_eq_mul]

theorem right (x : V) (f : A → V) :
    p.avg (fun a => ⟪x,f a⟫) = ⟪x,p.avg f⟫ := by
  simp only [avg,inner_sum,real_inner_smul_right,smul_eq_mul]

theorem mono {f g : A → ℝ} (h : ∀ a ∈ p.supp, f a ≤ g a) :
    p.avg f ≤ p.avg g := by
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (p.pos a ha)

theorem bound {f : A → ℝ} {r : ℝ} (h : ∀ a ∈ p.supp, f a ≤ r) :
    p.avg f ≤ r := (p.mono h).trans_eq (p.const r)

theorem witness {f : A → ℝ} {r : ℝ} (h : r < p.avg f) :
    ∃ a ∈ p.supp, r < f a := by
  by_contra! fail
  exact h.not_ge (p.bound fail)

theorem swap (q : Pool B) (f : A → B → ℝ) :
    p.avg (fun a => q.avg (f a)) = q.avg (fun b => p.avg (fun a => f a b)) := by
  simp only [avg,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

end Pool

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Independent finite sampling. Each step adds one new draw on the right. -/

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

namespace Pool

def pair (p : Pool A) (q : Pool B) : Pool (A × B) where
  supp := p.supp ×ˢ q.supp
  weight z := p.weight z.1 * q.weight z.2
  pos z hz := mul_nonneg (p.pos _ (mem_product.mp hz).1) (q.pos _ (mem_product.mp hz).2)
  total := by
    rw [sum_product]
    simp only [← mul_sum,q.total,mul_one,p.total]

def single : Pool Unit where
  supp := {()}
  weight _ := 1
  pos _ _ := zero_le_one
  total := by simp

theorem avg_pair {W : Type} [AddCommGroup W] [Module ℝ W]
    (p : Pool A) (q : Pool B) (f : A × B → W) :
    (p.pair q).avg f = p.avg (fun a => q.avg (fun b => f (a,b))) := by
  simp only [avg,pair,sum_product,smul_sum,mul_smul]

theorem avg_single {W : Type} [AddCommGroup W] [Module ℝ W] (f : Unit → W) :
    single.avg f = f () := by simp [single,avg]

theorem orthogonal (p : Pool A) (x : V) (f : A → V) (h : p.avg f = 0) :
    p.avg (fun a => ‖x + f a‖^2) = ‖x‖^2 + p.avg (fun a => ‖f a‖^2) := by
  simp only [norm_add_sq_real,p.add,p.mul,p.right,h,inner_zero_right,mul_zero,p.const]
  ring

theorem centered (p : Pool A) (f : A → V) :
    p.avg (fun a => f a - p.avg f) = 0 := by rw [p.sub,p.const,sub_self]

theorem variance (p : Pool A) (f : A → V) :
    p.avg (fun a => ‖f a - p.avg f‖^2) = p.avg (fun a => ‖f a‖^2) - ‖p.avg f‖^2 := by
  have e := p.orthogonal (p.avg f) _ (p.centered f)
  simp only [add_sub_cancel] at e
  linarith

theorem variance_le (p : Pool A) (f : A → V) :
    p.avg (fun a => ‖f a - p.avg f‖^2) ≤ p.avg (fun a => ‖f a‖^2) := by
  rw [p.variance]
  exact sub_le_self _ (sq_nonneg _)

end Pool

def Batch (A : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Batch A n × A

def Pool.batch (p : Pool A) : (n : ℕ) → Pool (Batch A n)
  | 0 => Pool.single
  | n+1 => (p.batch n).pair p

variable {W : Type} [AddCommGroup W] [Module ℝ W]

theorem draw_zero (p : Pool A) (f : Batch A 0 → W) :
    (p.batch 0).avg f = f () := Pool.avg_single f

theorem draw_succ (p : Pool A) (n : ℕ) (f : Batch A (n+1) → W) :
    (p.batch (n+1)).avg f =
      (p.batch n).avg (fun x => p.avg (fun a => f (x,a))) := Pool.avg_pair _ _ _

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Center finite samples of orthogonal operators. Both sums and adjoint sums have zero cross terms. -/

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

omit [FiniteDimensional ℝ V] in
theorem Pool.apply (p : Pool A) (D : A → V →L[ℝ] V) (x : V) :
    p.avg (fun a => D a x) = (p.avg D) x := by
  simp only [avg,sum_apply,smul_apply]

theorem Pool.star (p : Pool A) (D : A → V →L[ℝ] V) :
    p.avg (fun a => adjoint (D a)) = adjoint (p.avg D) := by
  simp only [avg,map_sum,map_smulₛₗ,starRingEnd_apply,star_trivial]

structure Centered (p : Pool A) (D : A → V →L[ℝ] V) : Prop where
  vanish : p.avg D = 0
  bound : ∀ a ∈ p.supp, ‖D a‖ ≤ 2

omit [FiniteDimensional ℝ V] in
theorem Centered.on_vec (h : Centered p D) (x : V) : p.avg (fun a => D a x) = 0 := by
  rw [p.apply,h.vanish,zero_apply]

theorem Centered.star (h : Centered p D) : Centered p (fun a => adjoint (D a)) where
  vanish := by rw [p.star,h.vanish,map_zero]
  bound a ha := (adjoint.norm_map _).trans_le (h.bound a ha)

def acc (D : A → V →L[ℝ] V) : (n : ℕ) → Batch A n → V →L[ℝ] V
  | 0, _ => 0
  | n+1, y => acc D n y.1 + D y.2

theorem acc_star (D : A → V →L[ℝ] V) (n : ℕ) (z : Batch A n) :
    adjoint (acc D n z) = acc (fun a => adjoint (D a)) n z := by
  induction n with
  | zero => simp [acc]
  | succ n ih => simp only [acc,map_add,ih]

omit [FiniteDimensional ℝ V] in
theorem Centered.second (h : Centered p D) (x : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖acc D n b x‖^2) =
      n*p.avg (fun a => ‖D a x‖^2) := by
  induction n with
  | zero => simp [draw_zero,acc]
  | succ n ih =>
    rw [draw_succ]
    simp only [acc,add_apply,p.orthogonal _ _ (h.on_vec x),Pool.add,Pool.const,
      ih,Nat.cast_succ,add_mul,one_mul]

omit [FiniteDimensional ℝ V] in
theorem Centered.second_le (h : Centered p D) (x : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖acc D n b x‖^2) ≤ 4*n*‖x‖^2 := by
  rw [h.second,mul_comm (4:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine p.bound fun a ha => ?_
  have e := ((D a).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h.bound a ha) (norm_nonneg x))
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq ?_
  ring

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One step for the fourth moment. The mixed terms with a single centered operator vanish before the other terms are bounded. -/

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

omit [FiniteDimensional ℝ V] in
theorem twice_dot (x y : V) : 2*⟪x,y⟫ ≤ ‖x‖^2 + ‖y‖^2 := by
  have h := norm_sub_sq_real x y
  linarith only [h,sq_nonneg ‖x-y‖]

omit [FiniteDimensional ℝ V] in
theorem three_square (x y z : V) :
    ‖x+y+z‖^2 ≤ 4*‖x‖^2 + 4*‖y‖^2 + 2*‖z‖^2 := by
  have a := twice_dot x y
  have b := twice_dot (x+y) z
  rw [norm_add_sq_real] at b
  rw [norm_add_sq_real,norm_add_sq_real]
  linarith only [a,b]

def gramVec (B : V →L[ℝ] V) (x : V) := adjoint B (B x)

theorem gram_step (B Y : V →L[ℝ] V) (x : V) :
    ‖gramVec (B+Y) x‖^2 ≤
      (‖gramVec B x‖^2 + 2*⟪gramVec B x,adjoint B (Y x)⟫ +
        2*⟪gramVec B x,adjoint Y (B x)⟫) +
      (‖B x‖^2 + ‖B (gramVec Y x)‖^2 +
        4*‖adjoint B (Y x)‖^2 + 4*‖adjoint Y (B x)‖^2 + 2*‖gramVec Y x‖^2) := by
  let c := adjoint B (Y x)
  let u := adjoint Y (B x)
  have e : gramVec (B+Y) x = gramVec B x + (c+u+gramVec Y x) := by
    simp only [gramVec,c,u,map_add,add_apply]
    abel
  have h : 2*⟪gramVec B x,gramVec Y x⟫ ≤ ‖B x‖^2 + ‖B (gramVec Y x)‖^2 := by
    rw [gramVec,adjoint_inner_left]
    exact twice_dot _ _
  rw [e,norm_add_sq_real,inner_add_right,inner_add_right]
  dsimp [c,u]
  linarith only [h,three_square (adjoint B (Y x)) (adjoint Y (B x)) (gramVec Y x)]

theorem Centered.step (h : Centered p D) (B : V →L[ℝ] V) (x : V) :
    p.avg (fun a => ‖gramVec (B+D a) x‖^2) ≤
      ‖gramVec B x‖^2 + p.avg (fun a =>
        ‖B x‖^2 + ‖B (gramVec (D a) x)‖^2 +
        4*‖adjoint B (D a x)‖^2 + 4*‖adjoint (D a) (B x)‖^2 + 2*‖gramVec (D a) x‖^2) := by
  refine (p.mono (fun a _ => gram_step B (D a) x)).trans_eq ?_
  rw [p.add,p.add,p.add,p.const,p.mul,p.mul,p.right,p.right]
  have v : p.avg (fun a => adjoint B (D a x)) = 0 := by
    exact (p.lin (adjoint B).toLinearMap (fun a => D a x)).trans (by rw [h.on_vec,map_zero])
  rw [v,h.star.on_vec,inner_zero_right]
  ring

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The fourth moment is controlled uniformly in the dimension by the second moments of the sum and its adjoint. -/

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

omit [FiniteDimensional ℝ V] in
theorem cut_four {U : V →L[ℝ] V} (h : ‖U‖ ≤ 2) (x : V) :
    ‖U x‖^2 ≤ 4*‖x‖^2 := by
  have e := (U.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  exact (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq (by ring)

theorem Centered.extra (h : Centered p D) (x : V) (n : ℕ) {a : A} (ha : a ∈ p.supp) :
    (p.batch n).avg (fun b =>
        ‖acc D n b x‖^2 + ‖acc D n b (gramVec (D a) x)‖^2 +
        4*‖adjoint (acc D n b) (D a x)‖^2 +
        4*‖adjoint (D a) (acc D n b x)‖^2 + 2*‖gramVec (D a) x‖^2) ≤
      (196*n+32)*‖x‖^2 := by
  have r := cut_four (h.bound a ha) x
  have v : ‖gramVec (D a) x‖^2 ≤ 16*‖x‖^2 := by
    unfold gramVec
    linarith only [cut_four (h.star.bound a ha) (D a x),r]
  have m : (p.batch n).avg (fun b => ‖adjoint (D a) (acc D n b x)‖^2) ≤
      4*(4*n*‖x‖^2) := by
    refine ((p.batch n).mono (fun b _ => cut_four (h.star.bound a ha) (acc D n b x))).trans ?_
    rw [Pool.mul]
    exact mul_le_mul_of_nonneg_left (h.second_le x n) (by norm_num)
  rw [Pool.add,Pool.add,Pool.add,Pool.add,Pool.const,Pool.mul,Pool.mul]
  simp only [acc_star]
  linarith only [h.second_le x n,h.second_le (gramVec (D a) x) n,
    h.star.second_le (D a x) n,m,v,
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem Centered.fourth (h : Centered p D) (x : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖gramVec (acc D n b) x‖^2) ≤ 100*n^2*‖x‖^2 := by
  induction n with
  | zero => simp [draw_zero,gramVec,acc]
  | succ n ih =>
    rw [draw_succ]
    refine ((p.batch n).mono (fun b _ => h.step (acc D n b) x)).trans ?_
    rw [Pool.add,Pool.swap (p.batch n) p]
    refine (add_le_add ih (p.bound (fun a ha => h.extra x n ha))).trans ?_
    rw [Nat.cast_succ]
    linarith only [sq_nonneg ‖x‖,mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖x‖)]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Uniform labels, their variance and the lower variance forced by separation. -/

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

namespace Pool

variable {s : Finset A}

def uniform (h : s.Nonempty) : Pool A where
  supp := s
  weight _ := (s.card : ℝ)⁻¹
  pos _ _ := by positivity
  total := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast h.card_pos.ne')

theorem scalar (h : s.Nonempty) (f : A → ℝ) :
    (uniform h).avg f = 𝔼 i ∈ s, f i := by
  rw [expect_eq_sum_div_card,div_eq_inv_mul,mul_sum]
  rfl

theorem size (p : Pool A) (f : A → V) :
    ‖p.avg f‖^2 ≤ p.avg (fun i => ‖f i‖^2) := by
  rw [← sub_nonneg,← p.variance]
  exact (p.const (0:ℝ)).ge.trans (p.mono fun _ _ => sq_nonneg _)

theorem sub_size (p : Pool A) (f : A → V) {r : ℝ}
    (le : ∀ a ∈ p.supp, ‖f a‖^2 ≤ r) {a : A} (ha : a ∈ p.supp) :
    ‖f a - p.avg f‖^2 ≤ 4*r := by
  have b := (p.size f).trans (p.bound le)
  have h := norm_sub_sq_real (f a) (p.avg f)
  have g := norm_add_sq_real (f a) (p.avg f)
  linarith only [b,h,g,le _ ha,sq_nonneg ‖f a + p.avg f‖]

theorem spread {f : A → V} (h : s.Nonempty) (many : 3 ≤ s.card) {r : ℝ} (pos : 0 < r)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < ‖f i-f j‖^2) :
    r/8 ≤ (uniform h).avg (fun i => ‖f i-(uniform h).avg f‖^2) := by
  classical
  by_contra! low
  rw [scalar] at low
  have hh : r/8 = (r/4)/2 := by ring
  rw [hh] at low
  obtain ⟨b,sub,k,z⟩ := half_small (fun _ _ => sq_nonneg _) (by positivity) low.le
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < b.card by omega)
  let v := (uniform h).avg f
  have d : ‖f i-f j‖^2 ≤ 2*‖f i-v‖^2 + 2*‖f j-v‖^2 := by
    rw [← sub_sub_sub_cancel_right (f i) (f j) v,norm_sub_sq_real]
    linarith only [norm_add_sq_real (f i-v) (f j-v),sq_nonneg ‖(f i-v)+(f j-v)‖]
  exact (sep i (sub hi) j (sub hj) ne).not_ge
    (d.trans (by linarith only [z _ hi,z _ hj]))

end Pool

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A quadratic score whose average on a fibre is bounded by its squared barycentre. -/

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

omit [FiniteDimensional ℝ V] in
theorem predict (p : Pool A) (x : A → V) (v z : V) (L : V →L[ℝ] V) :
    p.avg (fun i => ‖L (x i-v)‖^2 - ‖L (x i)-z‖^2) ≤ ‖L (p.avg x-v)‖^2 := by
  let w := z-L v
  have h : (fun i => ‖L (x i-v)‖^2 - ‖L (x i)-z‖^2) =
      (fun i => 2*⟪w,L (x i-v)⟫ - ‖w‖^2) := by
    funext i
    rw [show L (x i)-z = L (x i-v)-w by rw [map_sub]; unfold w; abel,
      norm_sub_sq_real,real_inner_comm]
    ring
  rw [h,p.sub,p.mul,p.const,p.right]
  have e : p.avg (fun i => L (x i-v)) = L (p.avg x-v) := by
    change p.avg (fun i => L.toLinearMap (x i-v)) = _
    rw [p.lin,p.sub,p.const]
    rfl
  rw [e]
  linarith only [twice_dot w (L (p.avg x-v))]

def score (P : ℝ) (v : V) (L : V →L[ℝ] V) (x z : V) : ℝ :=
  P^2*(‖v‖^2 + 2*⟪v,x-v⟫) +
    2*P*(‖L (x-v)‖^2 - ‖L x-z‖^2) - ‖gramVec L (x-v)‖^2

theorem fibre_score (p : Pool A) (x : A → V) (v z : V) (L : V →L[ℝ] V)
    {P : ℝ} (hP : 0 ≤ P) :
    p.avg (fun i => score P v L (x i) z) ≤ P^2*‖p.avg x‖^2 := by
  let y := fun i => x i-v
  have e : p.avg y = p.avg x-v := by rw [show y = (fun i => x i-v) from rfl,p.sub,p.const]
  have u : p.avg (fun i => gramVec L (y i)) = gramVec L (p.avg x-v) := by
    change p.avg (fun i => (adjoint L).toLinearMap (L.toLinearMap (y i))) = _
    rw [p.lin,p.lin,e]
    rfl
  have b := p.size (fun i => gramVec L (y i))
  rw [u] at b
  have c := twice_dot (P • (p.avg x-v)) (gramVec L (p.avg x-v))
  rw [real_inner_smul_left,norm_smul,Real.norm_of_nonneg hP,mul_pow,gramVec,
    adjoint_inner_right,real_inner_self_eq_norm_sq] at c
  have d := mul_le_mul_of_nonneg_left (predict p x v z L) (show 0 ≤ 2*P by positivity)
  have a := congrArg (fun r : ℝ => P^2*r) (norm_add_sq_real v (p.avg x-v))
  rw [add_sub_cancel] at a
  unfold score
  rw [p.sub,p.add,p.mul,p.add,p.const,p.mul,p.right,p.sub,p.const,p.mul]
  unfold y at b
  unfold gramVec at *
  linarith only [a,b,c,d]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A local drift and a local mean-square bound suffice for a linear approximation to a product of independent rotations. -/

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
variable {G : Type} [Monoid G] {f : G → V} {u : A → G} {x : V} {r : ℝ}

def product (u : A → G) : (n : ℕ) → Batch A n → G
  | 0, _ => 1
  | n+1, z => product u n z.1 * u z.2

def increment (f : G → V) (u : A → G) (D : A → V →L[ℝ] V) (x : V) (g : G) (a : A) :=
  f (g*u a) - f g - D a x

structure LocalError (p : Pool A) (D : A → V →L[ℝ] V) (x : V)
    (f : G → V) (u : A → G) (r : ℝ) : Prop where
  start : f 1 = 0
  size : ‖x‖^2 ≤ 4*r
  drift : ∀ g, ‖p.avg (increment f u D x g)‖^2 ≤ 16*r^2
  noise : ∀ g, p.avg (fun a => ‖increment f u D x g a‖^2) ≤ 8*r*‖f g‖^2 + 64*r^2

def discrepancy (f : G → V) (u : A → G) (D : A → V →L[ℝ] V) (x : V)
    (n : ℕ) (z : Batch A n) := f (product u n z) - acc D n z x

omit [FiniteDimensional ℝ V] in
theorem discrepancy_step (f : G → V) (u : A → G) (D : A → V →L[ℝ] V) (x : V)
    (n : ℕ) (z : Batch A n) (a : A) :
    discrepancy f u D x (n+1) (z,a) =
      discrepancy f u D x n z + increment f u D x (product u n z) a := by
  simp only [discrepancy,product,acc,add_apply,increment]
  abel

omit [FiniteDimensional ℝ V] in
theorem expand_error (p : Pool A) (v : V) (e : A → V) {m : ℝ} (mp : 0 ≤ m) :
    m*p.avg (fun a => ‖v+e a‖^2) ≤
      (m+1)*‖v‖^2 + m^2*‖p.avg e‖^2 + m*p.avg (fun a => ‖e a‖^2) := by
  have t := twice_dot v (m • p.avg e)
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg mp,mul_pow] at t
  simp only [norm_add_sq_real,p.add,p.const,p.mul,p.right]
  linarith only [t]

omit [FiniteDimensional ℝ V] in
theorem LocalError.step (h : LocalError p D x f u r) (hr : 0 ≤ r)
    (n : ℕ) (z : Batch A n) {m : ℝ} (mp : 0 ≤ m) :
    m*p.avg (fun a => ‖discrepancy f u D x (n+1) (z,a)‖^2) ≤
      (m+1+16*m*r)*‖discrepancy f u D x n z‖^2 +
      (m^2*16*r^2 + m*64*r^2) + 16*m*r*‖acc D n z x‖^2 := by
  simp only [discrepancy_step]
  have e : ‖f (product u n z)‖^2 ≤
      2*‖discrepancy f u D x n z‖^2 + 2*‖acc D n z x‖^2 := by
    let y := discrepancy f u D x n z
    have a := twice_dot y (acc D n z x)
    have b := norm_add_sq_real y (acc D n z x)
    rw [show y + acc D n z x = f (product u n z) by simp [y,discrepancy]] at b
    linarith only [a,b]
  refine (expand_error p _ _ mp).trans ?_
  have z₁ := mul_le_mul_of_nonneg_left (h.drift (product u n z)) (sq_nonneg m)
  have z₂ := mul_le_mul_of_nonneg_left (h.noise (product u n z)) mp
  have z₃ := mul_le_mul_of_nonneg_left e (show 0 ≤ 8*m*r by positivity)
  linarith only [z₁,z₂,z₃]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The expected squared difference between a product and its centered linear part is at most a constant times the square of the accumulated single-step variance. -/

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
variable {G : Type} [Monoid G] {f : G → V} {u : A → G} {x : V} {r : ℝ}

theorem iteration_room {m r : ℝ} (mp : 0 ≤ m) (small : 64*(m+1)*r ≤ 1) :
    (m+1+1+16*(m+1)*r)*(1000*m^2*r^2) +
      ((m+1)^2*16*r^2+(m+1)*64*r^2) + 16*(m+1)*r*(4*m*(4*r)) ≤
    (m+1)*(1000*(m+1)^2*r^2) := by
  have b : 0 ≤ 478*m^2+2648*m+920 := by positivity
  have c := mul_nonneg b (sq_nonneg r)
  have d := mul_le_mul_of_nonneg_right small (show 0 ≤ 250*m^2*r^2 by positivity)
  linarith only [c,d]

omit [FiniteDimensional ℝ V] in
theorem LocalError.total (h : LocalError p D x f u r) (m : Centered p D) (hr : 0 ≤ r)
    (n : ℕ) (small : 64*(n:ℝ)*r ≤ 1) :
    (p.batch n).avg (fun z => ‖discrepancy f u D x n z‖^2) ≤ 1000*n^2*r^2 := by
  induction n with
  | zero => simp [draw_zero,discrepancy,product,h.start,acc]
  | succ n ih =>
    rw [Nat.cast_succ] at small
    have kp : 0 < (n:ℝ)+1 := by positivity
    have b := ih ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (show (0:ℝ) ≤ 64 by norm_num)) hr).trans small)
    have e := m.second_le x n
    have g := e.trans (mul_le_mul_of_nonneg_left h.size (by positivity))
    rw [draw_succ,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ kp
    rw [← Pool.mul]
    refine ((p.batch n).mono (fun z _ => h.step hr n z kp.le)).trans ?_
    rw [Pool.add,Pool.add,Pool.mul,Pool.const,Pool.mul]
    exact (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left b (by positivity)) le_rfl)
      (mul_le_mul_of_nonneg_left g (by positivity))).trans
        (iteration_room (Nat.cast_nonneg _) small)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Centered isometries preserve the variance up to the squared drift. Rounding costs twice the squared radius. -/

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
variable {G : Type} [Monoid G] {f : G → V} {u : A → G} {x : V} {r : ℝ}

def subtractMean (p : Pool A) (T : A → V →L[ℝ] V) (a : A) := T a - p.avg T

def Preserves (p : Pool A) (T : A → V →L[ℝ] V) : Prop :=
  ∀ a ∈ p.supp, ∀ x, ‖T a x‖ = ‖x‖

theorem Pool.congr {W : Type} [AddCommMonoid W] [Module ℝ W] (p : Pool A) {f g : A → W}
    (h : ∀ a ∈ p.supp, f a = g a) : p.avg f = p.avg g :=
  sum_congr rfl (fun a ha => by rw [h a ha])

omit [FiniteDimensional ℝ V] in
theorem Preserves.avg (h : Preserves p T) (y : V) :
    p.avg (fun a => ‖T a y‖^2) = ‖y‖^2 :=
  (p.congr (g := fun _ => ‖y‖^2) (fun a ha => by rw [h a ha y])).trans (p.const _)

omit [FiniteDimensional ℝ V] in
theorem zero_mean (p : Pool A) (T : A → V →L[ℝ] V) : p.avg (subtractMean p T) = 0 := by
  unfold subtractMean
  rw [p.sub,p.const,sub_self]

omit [FiniteDimensional ℝ V] in
theorem Preserves.operate (h : Preserves p T) {a : A} (ha : a ∈ p.supp) (y : V) :
    ‖subtractMean p T a y‖ ≤ 2*‖y‖ := by
  have b := (p.size (fun a => T a y)).trans_eq (h.avg y)
  rw [p.apply] at b
  have d : ‖(p.avg T) y‖ ≤ ‖y‖ := le_of_sq_le_sq b (norm_nonneg _)
  rw [subtractMean,sub_apply]
  apply (norm_sub_le (T a y) ((p.avg T) y)).trans
  rw [h a ha y,two_mul]
  exact add_le_add le_rfl d

omit [FiniteDimensional ℝ V] in
theorem Preserves.center (h : Preserves p T) : Centered p (subtractMean p T) where
  vanish := zero_mean p T
  bound a ha := (subtractMean p T a).opNorm_le_bound (by norm_num) (h.operate ha)

omit [FiniteDimensional ℝ V] in
theorem Preserves.linear (h : Preserves p T) (y : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖acc (subtractMean p T) n b y‖^2) =
      n*(‖y‖^2-‖(p.avg T) y‖^2) := by
  have a := p.variance (fun a => T a y)
  rw [p.apply,h.avg] at a
  rw [h.center.second,← a]
  rfl

omit [FiniteDimensional ℝ V] in
theorem LocalError.fit (h : LocalError p D x f u r) (m : Centered p D) (hr : 0 ≤ r)
    {n : ℕ} {s : ℝ} (small : 1000000*(n:ℝ)*r ≤ 1) (accurate : 1000000*(n:ℝ)*r^2 ≤ s) {z : Batch A n → V} {ε : ℝ}
    (coarse : 1000000*ε^2 ≤ n*s)
    (close : ∀ b ∈ (p.batch n).supp, ‖f (product u n b)-z b‖^2 ≤ ε^2) :
    (p.batch n).avg (fun b => ‖acc D n b x-z b‖^2) ≤ n*s/32 := by
  have a := h.total m hr n (by linarith only [small])
  have b := (p.batch n).mono (f := fun b => ‖acc D n b x-z b‖^2)
    (g := fun b => 2*‖discrepancy f u D x n b‖^2 + 2*ε^2) (by
      intro b hb
      let v := f (product u n b)-z b
      let w := discrepancy f u D x n b
      have t : ‖v-w‖^2 ≤ 2*‖v‖^2 + 2*‖w‖^2 := by
        rw [norm_sub_sq_real]
        linarith only [norm_add_sq_real v w,sq_nonneg ‖v+w‖]
      rw [show v-w = acc D n b x-z b by unfold v w discrepancy; abel] at t
      have ht : ‖v‖^2 ≤ ε^2 := close _ hb
      apply t.trans
      unfold w
      linarith only [ht])
  rw [Pool.add,Pool.mul,Pool.const] at b
  have d := mul_le_mul_of_nonneg_right accurate (Nat.cast_nonneg n)
  linarith only [a,b,d,coarse,sq_nonneg ε]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Discard fibres containing less than one part in one hundred million of the average size. -/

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

variable {J : Type} [DecidableEq J] {s : Finset A} {c : Finset J}

theorem choose_fibre {g : A → J} {f : A → ℝ} {u : ℝ} (h : s.Nonempty)
    (into : ∀ i ∈ s, g i ∈ c) (pos : 0 ≤ u)
    (bound : ∀ j ∈ c, (s.filter (fun i => g i = j)).Nonempty →
      (𝔼 i ∈ s with g i = j, f i) ≤ 10)
    (hi : u+1/10000000 < 𝔼 i ∈ s, f i) :
    ∃ j ∈ c, (s.filter (fun i => g i = j)).Nonempty ∧
      s.card ≤ (100000000*c.card)*(s.filter (fun i => g i = j)).card ∧
      u < 𝔼 i ∈ s with g i = j, f i := by
  have hc : 0 < c.card := card_pos.mpr ⟨_,into _ h.choose_spec⟩
  have k : 0 < 100000000*c.card := by positivity
  by_contra! z
  have w := sum_le_sum (s := c) fun j hj => small_fibre_bound pos k (bound j hj) (z j hj)
  rw [sum_fiberwise_of_maps_to into,sum_add_distrib,← Finset.sum_mul,sum_const,nsmul_eq_mul,
    ← Nat.cast_sum,card_eq_sum_card_fiberwise into |>.symm,← card_mul_expect] at w
  have r : (c.card:ℝ)*(10*s.card/↑(100000000*c.card)) = s.card*(1/10000000) := by
    push_cast
    have cp : 0 < (c.card:ℝ) := by exact_mod_cast hc
    field_simp
    ring
  rw [r,← mul_add] at w
  exact hi.not_ge (le_of_mul_le_mul_left w (by exact_mod_cast h.card_pos : 0 < (s.card:ℝ)))

theorem gain_fibre {g : A → J} {x : A → V} {z : J → V} {v : V} {L : V →L[ℝ] V}
    {P r : ℝ} (h : s.Nonempty) (into : ∀ i ∈ s, g i ∈ c) (hr : 0 < r) (hp : 0 < P)
    (size : ∀ i ∈ s, ‖x i‖^2 ≤ 4*r)
    (hi : P^2*(‖v‖^2 + r/4000000) + P^2*r/10000000 <
      (Pool.uniform h).avg (fun i => score P v L (x i) (z (g i)))) :
    ∃ a : Finset A, ∃ ha : a.Nonempty, a ⊆ s ∧ s.card ≤ (100000000*c.card)*a.card ∧
      ‖v‖^2+r/4000000 < ‖(Pool.uniform ha).avg x‖^2 := by
  let f := fun i => (P^2*r)⁻¹ * score P v L (x i) (z (g i))
  let u := r⁻¹*(‖v‖^2+r/4000000)
  have hP : 0 < P^2 := by positivity
  have b : ∀ j ∈ c, ∀ h' : (s.filter (fun i => g i = j)).Nonempty,
      (𝔼 i ∈ s with g i = j, f i) ≤ r⁻¹*‖(Pool.uniform h').avg x‖^2 := by
    intro j _ h'
    rw [Finset.expect_congr rfl (g := fun i => (P^2*r)⁻¹ * score P v L (x i) (z j))
      (fun i hi' => by unfold f; rw [(mem_filter.mp hi').2]),← Pool.scalar h',Pool.mul]
    refine (mul_le_mul_of_nonneg_left (fibre_score _ x v (z j) L hp.le)
      (by positivity : 0 ≤ (P^2*r)⁻¹)).trans_eq ?_
    field_simp
  have be : ∀ j ∈ c, (s.filter (fun i => g i = j)).Nonempty →
      (𝔼 i ∈ s with g i = j, f i) ≤ 10 := by
    intro j hj h'
    apply (b _ hj h').trans
    have t := ((Pool.uniform h').size x).trans ((Pool.uniform h').bound
      (fun i hi' => size i (mem_filter.mp hi').1))
    rw [inv_mul_le_iff₀ hr]
    linarith only [t,hr]
  have up : u+1/10000000 < 𝔼 i ∈ s, f i := by
    rw [← Pool.scalar h]
    unfold f u
    rw [Pool.mul,lt_inv_mul_iff₀ (by positivity),mul_add,← mul_assoc,
      mul_assoc (P^2) r r⁻¹,mul_inv_cancel₀ hr.ne',mul_one]
    linarith only [hi]
  obtain ⟨j,hj,h',card,inc⟩ := choose_fibre h into (by unfold u; positivity) be up
  exact ⟨_,h',filter_subset _ _,card,lt_of_mul_lt_mul_left (inc.trans_le (b _ hj h'))
    (by positivity : 0 ≤ r⁻¹)⟩

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The expected linear prediction score records a definite fraction of the variance. -/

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
variable {r : ℝ} {n : ℕ} {x : B → V} {z : Batch A n → B → V}

def floorScore (P n r : ℝ) (v x : V) :=
  P^2*(‖v‖^2 + 2*⟪v,x-v⟫) + (2*P*n)*(‖x-v‖^2 - r/16) - 1600*n^2*r

theorem Preserves.floor (h : Preserves p T) (v x : V) (z : Batch A n → V)
    {P : ℝ} (hp : 0 ≤ P)
    (size : ‖x-v‖^2 ≤ 16*r) (drift : ‖(p.avg T) (x-v)‖^2 ≤ r/32)
    (fit : (p.batch n).avg (fun b => ‖acc (subtractMean p T) n b x-z b‖^2) ≤ n*r/32) :
    floorScore P n r v x ≤
      (p.batch n).avg (fun b => score P v (acc (subtractMean p T) n b) x (z b)) := by
  have a := (h.center.fourth (x-v) n).trans (mul_le_mul_of_nonneg_left size (by positivity))
  have b := mul_le_mul_of_nonneg_left drift (show 0 ≤ 2*P*n by positivity)
  have c := mul_le_mul_of_nonneg_left fit (show 0 ≤ 2*P by positivity)
  unfold score floorScore
  rw [Pool.sub,Pool.add,Pool.const,Pool.mul,Pool.sub,h.linear]
  linarith only [a,b,c]

omit [FiniteDimensional ℝ V] in
theorem floor_total (q : Pool B) (x : B → V) (hr : 0 < r) (hn : 0 < n)
    (spread : r/8 ≤ q.avg (fun i => ‖x i-q.avg x‖^2)) :
    (80000*(n:ℝ))^2*(‖q.avg x‖^2+r/4000000) + (80000*(n:ℝ))^2*r/10000000 <
      q.avg (fun i => floorScore (80000*n) n r (q.avg x) (x i)) := by
  have e := mul_le_mul_of_nonneg_left spread (show 0 ≤ (n:ℝ)^2 by positivity)
  have b : 0 < (n:ℝ)^2*r := by positivity
  unfold floorScore
  rw [q.sub,q.const,q.add,q.mul,q.add,q.const,q.mul,q.right,q.centered,inner_zero_right,
    q.mul,q.sub,q.const]
  linarith only [b,e]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A common batch has a heavy fibre with a squared mean larger by a fixed multiple of the original squared scale. -/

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

structure Records (p : Pool A) (T : A → V →L[ℝ] V) (x : B → V)
    (g : Batch A n → B → J) (z : J → V) (r : ℝ) (c : Finset J) (s : Finset B) : Prop where
  iso : Preserves p T
  pos : 0 < r
  small : 2048*r ≤ 1
  steps : 0 < n
  size : ∀ i ∈ s, ‖x i‖^2 ≤ 4*r
  drift : ∀ i ∈ s, ‖(p.avg T) (x i)‖^2 ≤ r/128
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < ‖x i-x j‖^2
  fit : ∀ i ∈ s, (p.batch n).avg
    (fun b => ‖acc (subtractMean p T) n b (x i)-z (g b i)‖^2) ≤ n*r/32
  code : ∀ b ∈ (p.batch n).supp, ∀ i ∈ s, g b i ∈ c

omit [FiniteDimensional ℝ V] in
theorem Records.restrict (h : Records p T x g z r c s) {a : Finset B} (ha : a ⊆ s) :
    Records p T x g z r c a where
  iso := h.iso
  pos := h.pos
  small := h.small
  steps := h.steps
  size _ hi := h.size _ (ha hi)
  drift _ hi := h.drift _ (ha hi)
  sep _ hi _ hj := h.sep _ (ha hi) _ (ha hj)
  fit _ hi := h.fit _ (ha hi)
  code _ hb _ hi := h.code _ hb _ (ha hi)

theorem Records.step (h : Records p T x g z r c s) (hs : s.Nonempty) (many : 3 ≤ s.card) :
    ∃ a : Finset B, ∃ ha : a.Nonempty, a ⊆ s ∧ s.card ≤ (100000000*c.card)*a.card ∧
      ‖(Pool.uniform hs).avg x‖^2+r/4000000 < ‖(Pool.uniform ha).avg x‖^2 := by
  classical
  let q := Pool.uniform hs
  let P := 80000*(n:ℝ)
  have hn := h.steps
  have hp : 0 < P := by unfold P; positivity
  let F := fun b i => score P (q.avg x) (acc (subtractMean p T) n b) (x i) (z (g b i))
  have bound : ∀ i ∈ q.supp, floorScore P n r (q.avg x) (x i) ≤
      (p.batch n).avg (fun b => F b i) := by
    intro i hi
    apply h.iso.floor _ _ _ hp.le _ _ (h.fit _ hi)
    · have a := q.sub_size x h.size hi
      linarith only [a]
    · have a := q.sub_size (fun j => (p.avg T) (x j)) h.drift hi
      rw [map_sub]
      have b : q.avg (fun j => (p.avg T) (x j)) = (p.avg T) (q.avg x) :=
        q.lin (p.avg T).toLinearMap x
      rw [b] at a
      linarith only [a]
  have total := (floor_total q x h.pos hn (Pool.spread hs many h.pos h.sep)).trans_le (q.mono bound)
  rw [← (p.batch n).swap q F] at total
  obtain ⟨b,hb,good⟩ := (p.batch n).witness total
  exact gain_fibre (L := acc (subtractMean p T) n b) (z := z) (v := q.avg x)
    hs (h.code _ hb) h.pos hp h.size good

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
