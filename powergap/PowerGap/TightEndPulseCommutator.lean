/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Algebra.Algebra.Operations
public import PowerGap.BracketLaw
public import PowerGap.PilotPrelude
public import PowerGap.PulseMatrix
public import PowerGap.TightEndFieldColumn
public import PowerGap.TightEndJointCluster
public import PowerGap.TightEndNearScalar
public import PowerGap.TightEndSpectralMinor

/-! The degree of the order-h elementary symmetric sum costs h times the degree of the input. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

theorem elem_degree [FiniteDimensional ℝ E] (c : OrthonormalBasis A ℝ E)
    (b : I → OrthonormalBasis A ℝ E) (z : I → A → ℝ) {h : ℕ}
    (lim : h ≤ Fintype.card A) (mem : z ∈ liftRows b W) :
    (fun i => elemSum (z i) h) ∈ W ^ h := by
  classical
  let M (i : I) := specMatrix (b i) c (z i)
  let det (s : Finset A) (i : I) :=
    ((M i).submatrix (Subtype.val : s → A) (Subtype.val : s → A)).det
  have e : (fun i => elemSum (z i) h) =
      ∑ s ∈ (univ : Finset A).powersetCard h, det s := by
    ext i
    rw [Finset.sum_apply,← specMatrix_minor (b i) c _ lim]
    rfl
  rw [e]
  apply Submodule.sum_mem
  intro s hs
  let N : Matrix s s (I → ℝ) := Matrix.of fun j k i => M i j k
  have q : N.det ∈ W ^ Fintype.card s :=
    row_det N fun j k => mem (c k) (c j)
  rw [Fintype.card_coe,(mem_powersetCard.mp hs).2] at q
  have r : det s = N.det := by
    ext i
    rw [eval_det]
    rfl
  exact r.symm ▸ q

theorem double_det_degree [FiniteDimensional ℝ E] (c : OrthonormalBasis A ℝ E)
    (b : I → OrthonormalBasis A ℝ E) (g : I → A → A → ℝ)
    (mem : ∀ x y : E,
      (fun i j => ⟪specOp (b i) (g i j) x,y⟫) ∈ liftRows b W) :
    (fun i j => ∏ k, g i j k) ∈ liftRows b (W ^ Fintype.card A) := by
  classical
  let M : Matrix A A (I → A → ℝ) :=
    Matrix.of fun k l i j => specMatrix (b i) c (g i j) k l
  have q : M.det ∈ (liftRows b W) ^ Fintype.card A :=
    row_det M fun k l => mem (c l) (c k)
  have e : M.det = fun i j => ∏ k, g i j k := by
    ext i j
    rw [eval_det,eval_det,← specMatrix_det (b i) c (g i j)]
    rfl
  rw [← e]
  exact liftRows_pow b _ q

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A polynomial divided difference of the Chebyshev recurrence, including equal arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {k n : ℕ} {x y : ℝ}

def turnCos : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*turnCos (n+1) x - turnCos n x

def turnSlope : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 1
  | n+2, x, y => 2*x*turnSlope (n+1) x y - turnSlope n x y + 2*turnCos (n+1) y

theorem turnSlope_eq (n : ℕ) (x y : ℝ) :
    (x-y)*turnSlope n x y = turnCos n x-turnCos n y := by
  induction n using Nat.twoStepInduction with
  | zero => simp [turnSlope,turnCos]
  | one => simp [turnSlope,turnCos]
  | more n u v =>
    rw [turnSlope,turnCos,turnCos]
    linear_combination 2*x*v-u

theorem turnCos_one (n : ℕ) : turnCos n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n u v => rw [turnCos,u,v]; norm_num

theorem turnSlope_one (n : ℕ) : turnSlope n 1 1 = (n:ℝ)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [turnSlope]
  | one => simp [turnSlope]
  | more n u v =>
    rw [turnSlope,u,v,turnCos_one]
    push_cast
    ring

theorem turnCos_energy (n : ℕ) (x : ℝ) :
    (turnCos (n+1) x-x*turnCos n x)^2 + (1-x^2)*(turnCos n x)^2 = 1-x^2 := by
  induction n with
  | zero => simp [turnCos]
  | succ n ih =>
    rw [turnCos]
    linear_combination ih

theorem turnCos_le (n : ℕ) (a : |x| ≤ 1) : |turnCos n x| ≤ 1 := by
  have b : x^2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have e := turnCos_energy n x
  rcases b.eq_or_lt with h|h
  · clear e
    induction n with
    | zero => simp [turnCos]
    | succ n ih =>
      have q := turnCos_energy n x
      rw [h,sub_self,zero_mul,add_zero,sq_eq_zero_iff,sub_eq_zero] at q
      rw [q,abs_mul]
      exact (mul_le_mul_of_nonneg_left ih (abs_nonneg x)).trans (by simpa using a)
  · have z : (turnCos n x)^2 ≤ 1 :=
      le_of_mul_le_mul_left (by nlinarith only [e,sq_nonneg (turnCos (n+1) x-x*turnCos n x)]) (sub_pos.mpr h)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A recurrence in moving coordinates costs at most one additional degree per step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

omit [Fintype A] in
theorem row_power_mono (unit : (1 : I → ℝ) ∈ W) (h : m ≤ n) :
    W ^ m ≤ W ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  intro x hx
  simpa only [one_pow,mul_one] using Submodule.mul_mem_mul hx (W.pow_mem_pow unit k)

variable (b : I → OrthonormalBasis A ℝ E)

theorem liftRows_mult [FiniteDimensional ℝ E] {z w : I → A → ℝ}
    (a : z ∈ liftRows b (W^m)) (p : w ∈ liftRows b (W^n)) :
    z*w ∈ liftRows b (W^(m+n)) := by
  rw [pow_add]
  exact liftRows_mul b (Submodule.mul_mem_mul a p)

theorem liftRows_step [FiniteDimensional ℝ E] {z w : I → A → ℝ}
    (a : z ∈ liftRows b W) (p : w ∈ liftRows b (W^n)) :
    z*w ∈ liftRows b (W^(n+1)) := by
  rw [pow_succ']
  exact liftRows_mul b (Submodule.mul_mem_mul a p)

theorem turnCos_degree [FiniteDimensional ℝ E] (unit : (1 : I → ℝ) ∈ W)
    (z : I → A → ℝ) (p : z ∈ liftRows b W) (k : ℕ) :
    (fun i j => turnCos k (z i j)) ∈ liftRows b (W^k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero]
    exact liftRows_one b (Submodule.one_le.mp le_rfl)
  | one =>
    rw [pow_one]
    exact p
  | more k u v =>
    have q := liftRows_step b p v
    have r := liftRows_mono b (row_power_mono unit (show k ≤ k+2 by omega)) u
    have w := (liftRows b (W^(k+2))).sub_mem ((liftRows b (W^(k+2))).smul_mem (2:ℝ) q) r
    convert w using 1
    ext i j
    simp only [turnCos,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A stable energy bound for the divided difference on the whole square. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {k n : ℕ} {x y : ℝ}

theorem slope_step (x u v t w : ℝ) (a : |x| ≤ 1) (b : |t| ≤ 1) (p : 0 ≤ w)
    (h : (v-x*u)^2+(1-x^2)*u^2 ≤ w^2) :
    ((2*x*v-u+2*t)-x*v)^2 + (1-x^2)*v^2 ≤ (w+2)^2 := by
  have xx : 0 ≤ 1-x^2 := by nlinarith [sq_abs x, abs_nonneg x]
  have e : (x*v-u)^2+(1-x^2)*v^2 ≤ w^2 := by linear_combination h
  have f : |x*v-u| ≤ w := by
    rw [← sq_le_sq₀ (abs_nonneg _) p,sq_abs]
    exact (le_add_of_nonneg_right (mul_nonneg xx (sq_nonneg v))).trans e
  have g : (x*v-u)*t ≤ w :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul f b (abs_nonneg _) p)
  have k : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  linear_combination e + 4*g + 4*k

theorem turnSlope_energy (n : ℕ) (a : |x| ≤ 1) (b : |y| ≤ 1) :
    (turnSlope (n+1) x y - x*turnSlope n x y)^2 +
      (1-x^2)*(turnSlope n x y)^2 ≤ (2*(n:ℝ)+1)^2 := by
  induction n with
  | zero => simp [turnSlope]
  | succ n ih =>
    rw [turnSlope]
    push_cast
    rw [show 2*((n:ℝ)+1)+1 = (2*(n:ℝ)+1)+2 by ring]
    exact slope_step _ _ _ _ _ a (turnCos_le _ b) (by positivity) ih

theorem turnSlope_le (n : ℕ) (a : |x| ≤ 1) (b : |y| ≤ 1) :
    |turnSlope n x y| ≤ (n:ℝ)^2 := by
  induction n with
  | zero => simp [turnSlope]
  | succ n ih =>
    have xx : 0 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    have z : |turnSlope (n+1) x y-x*turnSlope n x y| ≤ 2*(n:ℝ)+1 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
      exact (le_add_of_nonneg_right (mul_nonneg xx (sq_nonneg _))).trans (turnSlope_energy n a b)
    have u := abs_sub_abs_le_abs_sub (turnSlope (n+1) x y) (x*turnSlope n x y)
    rw [abs_mul] at u
    have v := mul_le_mul a ih (abs_nonneg _) (by norm_num)
    push_cast
    linarith only [z,u,v]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The divided difference acts in two slots. Multiplication by the first variable and the degree bound on the second give total degree at most q minus one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

theorem slope_entry_rec (b : OrthonormalBasis A ℝ E) (z : A → ℝ) (v : ℝ)
    (k : ℕ) (x y : E) :
    ⟪specOp b (fun l => turnSlope (k+2) v (z l)) x,y⟫ =
    2*v*⟪specOp b (fun l => turnSlope (k+1) v (z l)) x,y⟫ -
      ⟪specOp b (fun l => turnSlope k v (z l)) x,y⟫ +
      2*⟪specOp b (fun l => turnCos (k+1) (z l)) x,y⟫ := by
  have e : specOp b (fun l => turnSlope (k+2) v (z l)) =
      (2*v) • specOp b (fun l => turnSlope (k+1) v (z l)) -
      specOp b (fun l => turnSlope k v (z l)) +
      (2:ℝ) • specOp b (fun l => turnCos (k+1) (z l)) := by
    apply specOp_ext
    intro i
    simp only [add_apply,sub_apply,smul_apply,specOp_apply,turnSlope,smul_smul,
      sub_smul,add_smul]
  rw [e,add_apply,sub_apply,smul_apply,smul_apply,inner_add_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left]

theorem turnSlope_degree [FiniteDimensional ℝ E] (b : I → OrthonormalBasis A ℝ E)
    (unit : (1 : I → ℝ) ∈ W) (z : I → A → ℝ) (p : z ∈ liftRows b W)
    (k : ℕ) (x y : E) :
    (fun i j => ⟪specOp (b i) (fun l => turnSlope k (z i j) (z i l)) x,y⟫)
      ∈ liftRows b (W^(k-1)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp [turnSlope,specOp]
    exact Submodule.zero_mem _
  | one =>
    have e (i : I) (j : A) :
        specOp (b i) (fun l => turnSlope 1 (z i j) (z i l)) = 1 :=
      specOp_one
    simp_rw [e]
    have q := liftRows_one b (Submodule.one_le.mp le_rfl :
      (1 : I → ℝ) ∈ (1 : Submodule ℝ (I → ℝ)))
    rw [Nat.sub_self,pow_zero]
    convert (liftRows b 1).smul_mem ⟪x,y⟫ q using 1
    ext
    simp
  | more k u v =>
    rw [Nat.add_sub_cancel] at v
    have q := liftRows_step b p v
    have r := liftRows_mono b (row_power_mono unit (show k-1 ≤ k+1 by omega)) u
    have h := liftRows_scalar b ((turnCos_degree b unit z p (k+1)) x y)
    let V := liftRows b (W^(k+1))
    have w := V.add_mem (V.sub_mem (V.smul_mem (2:ℝ) q) r) (V.smul_mem (2:ℝ) h)
    rw [show k+2-1=k+1 by omega]
    convert w using 1
    ext i j
    simp only [slope_entry_rec,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A normalized determinant polynomial at a prescribed power. Its degree is at most h times d times (q minus one), also in moving eigenbases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

def anglePeak (q : ℕ) (x y : ℝ) : ℝ := ((q:ℝ)^2)⁻¹ * turnSlope q x y

def peakRow (q : ℕ) (z : A → ℝ) (i : A) : ℝ := ∏ j, anglePeak q (z i) (z j)

def powerFilter (h q : ℕ) (z : A → ℝ) : ℝ :=
  ((Fintype.card A).choose h : ℝ)⁻¹ * elemSum (peakRow q z) h

theorem peak_degree [FiniteDimensional ℝ E] (b : I → OrthonormalBasis A ℝ E)
    (unit : (1 : I → ℝ) ∈ W) (z : I → A → ℝ) (p : z ∈ liftRows b W)
    (q : ℕ) (x y : E) :
    (fun i j => ⟪specOp (b i) (fun l => anglePeak q (z i j) (z i l)) x,y⟫)
      ∈ liftRows b (W^(q-1)) := by
  have e (i : I) (j : A) :
      specOp (b i) (fun l => anglePeak q (z i j) (z i l)) =
      ((q:ℝ)^2)⁻¹ • specOp (b i) (fun l => turnSlope q (z i j) (z i l)) := by
    apply specOp_ext
    intro k
    rw [smul_apply,specOp_apply,smul_smul,anglePeak]
  simp_rw [e,smul_apply,real_inner_smul_left]
  exact Submodule.smul_mem _ _ (turnSlope_degree b unit z p q x y)

theorem filter_degree [FiniteDimensional ℝ E] (c : OrthonormalBasis A ℝ E)
    (b : I → OrthonormalBasis A ℝ E) (unit : (1 : I → ℝ) ∈ W)
    (z : I → A → ℝ) (p : z ∈ liftRows b W) (h q : ℕ) (lim : h ≤ Fintype.card A) :
    (fun i => powerFilter h q (z i)) ∈ W ^ ((q-1)*Fintype.card A*h) := by
  have e := double_det_degree c b (fun i j l => anglePeak q (z i j) (z i l)) (peak_degree b unit z p q)
  rw [pow_mul,pow_mul]
  exact Submodule.smul_mem _ _ (elem_degree c b (fun i => peakRow q (z i)) lim e)

omit [Fintype A] in
theorem peak_le {q : ℕ} (pos : 0 < q) {x y : ℝ} (a : |x| ≤ 1) (b : |y| ≤ 1) :
    |anglePeak q x y| ≤ 1 := by
  rw [anglePeak,abs_mul,abs_of_pos (by positivity : 0 < ((q:ℝ)^2)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (turnSlope_le q a b) (by positivity)).trans
    (inv_mul_cancel₀ (by positivity)).le

omit [Fintype A] in
theorem peak_one {q : ℕ} (pos : 0 < q) : anglePeak q 1 1 = 1 := by
  rw [anglePeak,turnSlope_one,inv_mul_cancel₀ (by positivity)]

theorem filter_one {q h : ℕ} (pos : 0 < q) (lim : h ≤ Fintype.card A) :
    powerFilter h q (1 : A → ℝ) = 1 := by
  have d : (0:ℝ) < (Fintype.card A).choose h := by
    exact_mod_cast Nat.choose_pos lim
  simp only [powerFilter,elemSum,peakRow,Pi.one_apply,peak_one pos,prod_const_one,
    sum_const,card_powersetCard,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ d.ne']

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Quantitative decay for products and normalized sums of principal minors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {A : Type} {s r : Finset A} {z : A → ℝ}
  {h q m k : ℕ} {a u : ℝ}

theorem peak_product (unit : ∀ i ∈ s, |z i| ≤ 1) (sub : r ⊆ s)
    (small : ∀ i ∈ r, |z i| ≤ a) (many : m ≤ r.card)
    (lo : 0 ≤ a) (hi : a ≤ 1) :
    |∏ i ∈ s, z i| ≤ a^m := by
  rw [← prod_sdiff sub,abs_mul]
  have e : |∏ i ∈ s \ r, z i| ≤ 1 := by
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i hi => unit i (mem_sdiff.mp hi).1)
  have f : |∏ i ∈ r, z i| ≤ a ^ r.card := by
    rw [Finset.abs_prod,← prod_const]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) small
  exact (mul_le_mul e f (abs_nonneg _) (by norm_num)).trans (by
    rw [one_mul]
    exact pow_le_pow_of_le_one lo hi many)

variable [Fintype A]

theorem elem_mean_bound (lim : h ≤ Fintype.card A)
    (all : ∀ s : Finset A, s.card = h → |∏ i ∈ s, z i| ≤ a) :
    |((Fintype.card A).choose h : ℝ)⁻¹*elemSum z h| ≤ a := by
  have d : (0:ℝ) < (Fintype.card A).choose h := by
    exact_mod_cast Nat.choose_pos lim
  rw [abs_mul,abs_of_pos (inv_pos.mpr d),inv_mul_le_iff₀ d,elemSum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have u := sum_le_sum (s := (univ : Finset A).powersetCard h)
    fun s hs => all s (mem_powersetCard.mp hs).2
  simpa only [sum_const,card_powersetCard,card_univ,nsmul_eq_mul] using u

theorem filter_decay (lim : h ≤ Fintype.card A) (unit : ∀ i, |z i| ≤ 1)
    (pos : 0 < q) (bad : Finset A) (size : bad.card + k ≤ h)
    (small : ∀ i ∉ bad, |peakRow q z i| ≤ a) (lo : 0 ≤ a) (hi : a ≤ 1) :
    |powerFilter h q z| ≤ a^k := by
  apply elem_mean_bound lim
  intro s hs
  refine peak_product ?_ (sdiff_subset : s \ bad ⊆ s) ?_ ?_ lo hi
  · intro i _
    rw [peakRow,Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => peak_le pos (unit i) (unit j))
  · exact fun i u => small i (mem_sdiff.mp u).2
  · exact le_trans (by omega : k ≤ s.card - bad.card) (le_card_sdiff _ _)

theorem filter_unit (lim : h ≤ Fintype.card A) (unit : ∀ i, |z i| ≤ 1)
    (pos : 0 < q) : |powerFilter h q z| ≤ 1 := by
  apply elem_mean_bound lim
  intro s _
  rw [Finset.abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [peakRow,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => peak_le pos (unit i) (unit j))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A near coincidence of q-th powers suppresses an entire determinant at many separated arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {A : Type} {s r : Finset A} {z : A → ℝ}
  {h q m k : ℕ} {a u : ℝ}

theorem peak_far {x y : ℝ} (p : 0 < q) (far : u ≤ |x-y|)
    (pos : 0 < u) (near : |turnCos q x-turnCos q y| ≤ a*u) :
    |anglePeak q x y| ≤ a := by
  have d : 1 ≤ (q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast p)
  rw [anglePeak,abs_mul,abs_of_pos (by positivity : 0 < ((q:ℝ)^2)⁻¹)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ d)).trans ?_
  apply le_of_mul_le_mul_right _ pos
  rw [← turnSlope_eq,abs_mul,mul_comm] at near
  exact (mul_le_mul_of_nonneg_left far (abs_nonneg _)).trans near

variable [Fintype A]

theorem pk_row_small (unit : ∀ i, |z i| ≤ 1) (p : 0 < q)
    (pos : 0 < u) (lo : 0 ≤ a) (hi : a ≤ 1)
    (bad : Finset A) (i : A)
    (near : ∀ j ∉ bad, |turnCos q (z i)-turnCos q (z j)| ≤ a*u)
    (sep : m + bad.card ≤ (univ.filter fun j => u ≤ |z i-z j|).card) :
    |peakRow q z i| ≤ a^m := by
  let t := univ.filter fun j => u ≤ |z i-z j|
  have q₀ : m ≤ (t \ bad).card :=
    le_trans (Nat.le_sub_of_add_le sep) (le_card_sdiff _ _)
  have hu : ∀ j ∈ t, u ≤ |z i-z j| := fun j hj => (Finset.mem_filter.mp hj).2
  exact peak_product (fun j _ => peak_le p (unit i) (unit j)) (subset_univ (t \ bad))
    (fun j hj => peak_far p (hu j (Finset.mem_sdiff.mp hj).1) pos
      (near j (mem_sdiff.mp hj).2)) q₀ lo hi

theorem filter_kill (lim : h ≤ Fintype.card A) (unit : ∀ i, |z i| ≤ 1) (p : 0 < q)
    (pos : 0 < u) (lo : 0 ≤ a) (hi : a ≤ 1)
    (bad : Finset A) (few : bad.card + k ≤ h)
    (near : ∀ i ∉ bad, ∀ j ∉ bad, |turnCos q (z i)-turnCos q (z j)| ≤ a*u)
    (sep : ∀ i, m + bad.card ≤ (univ.filter fun j => u ≤ |z i-z j|).card) :
    |powerFilter h q z| ≤ a^(m*k) := by
  rw [pow_mul]
  refine filter_decay lim unit p bad few (fun i good => ?_) (pow_nonneg lo _)
    (pow_le_one₀ lo hi)
  exact pk_row_small unit p pos lo hi bad i (near i good) (sep i)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The eigenvalues of the symmetric part of a rotation evolve by the real Chebyshev recurrence. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

def cosOp (U : Rot E) : E →L[ℝ] E := (2:ℝ)⁻¹ • (op U + op U⁻¹)

theorem cosOp_symm (U : Rot E) : (cosOp U).toLinearMap.IsSymmetric := by
  have e : adjoint (cosOp U) = cosOp U := by
    rw [cosOp,map_smulₛₗ,map_add,counit,counit,starRingEnd_apply,star_trivial]
    change (2:ℝ)⁻¹ • (op U⁻¹+op U⁻¹⁻¹) = _
    rw [inv_inv,add_comm]
  intro x y
  change ⟪cosOp U x,y⟫ = ⟪x,cosOp U y⟫
  rw [← adjoint_inner_left,e]

omit [FiniteDimensional ℝ E] in
theorem cosOp_contract (U : Rot E) : ‖cosOp U‖ ≤ 1 := by
  rw [cosOp,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
  have y := (norm_add_le (op U) (op U⁻¹)).trans (add_le_add (norm_op _) (norm_op _))
  linarith

omit [FiniteDimensional ℝ E] in
theorem cosOp_one : cosOp (1 : Rot E) = 1 := by
  rw [cosOp,inv_one,map_one]
  module

theorem cosOp_trace (U : Rot E) : tau (cosOp U) = tau (op U) := by
  have e : op U⁻¹ = adjoint (op U) := (counit U).symm
  rw [cosOp,e,map_smul,map_add,tau_adj,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
theorem cosOp_rec (U : Rot E) (n : ℕ) :
    cosOp (U^(n+2)) = (2:ℝ) • (cosOp (U^(n+1))*cosOp U) - cosOp (U^n) := by
  have a : U^(n+1)*U⁻¹ = U^n := by rw [pow_succ,mul_inv_cancel_right]
  have d : (U^(n+1))⁻¹*U = (U^n)⁻¹ := by
    rw [pow_succ',mul_inv_rev,inv_mul_cancel_right]
  have e : (U^(n+1))⁻¹*U⁻¹ = (U^(n+2))⁻¹ := by
    rw [← mul_inv_rev,← pow_succ']
  unfold cosOp
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_add,
    ← map_mul,← map_mul,← map_mul,← map_mul,a,d,e,← pow_succ]
  module

omit [FiniteDimensional ℝ E] in
theorem cosOp_eval (g : Diagonal b (cosOp U) z) (n : ℕ) (i : A) :
    cosOp (U^n) (b i) = turnCos n (z i) • b i := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero,cosOp_one,turnCos,one_smul]; rfl
  | one => rw [pow_one,turnCos,g.eval]
  | more n u v =>
    rw [cosOp_rec,sub_apply,smul_apply]
    change (2:ℝ) • cosOp (U^(n+1)) (cosOp U (b i)) - _ = _
    rw [g.eval,map_smul,v,u,turnCos,smul_smul,smul_smul,sub_smul,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem cosOp_unit (g : Diagonal b (cosOp U) z) (i : A) : |z i| ≤ 1 := by
  have e := (cosOp U).le_of_opNorm_le (cosOp_contract U) (b i)
  rwa [g.eval,norm_smul,b.orthonormal.norm_eq_one,mul_one,mul_one,Real.norm_eq_abs] at e

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A rank bound for a real matrix, with no symmetry or positivity requirement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I}

variable [Fintype I]

theorem row_projected_trace (W : Submodule ℝ (EuclideanSpace ℝ I)) (f : I → W) :
    (∑ i, (f i).val i)^2 ≤
      (finrank ℝ W:ℝ) * ∑ i, ∑ j, ((f i).val j)^2 := by
  let b := stdOrthonormalBasis ℝ W
  have di (i : I) :
      ∑ j, (b j).val i * ⟪b j,f i⟫ = (f i).val i := by
    let g := (EuclideanSpace.proj i).comp (W.subtypeL)
    have q := congrArg g (b.sum_repr' (f i))
    rw [map_sum] at q
    simp only [map_smul, smul_eq_mul] at q
    have z (y : W) : g y = y.val i := rfl
    simpa only [z,mul_comm] using q
  have e := sum_mul_sq_le_sq_mul_sq (univ : Finset (I × Fin (finrank ℝ W)))
    (fun x => (b x.2).val x.1) (fun x => ⟪b x.2,f x.1⟫)
  simp only [Fintype.sum_prod_type,di,OrthonormalBasis.sum_sq_inner_right] at e
  have a : (∑ i, ∑ j, ((b j).val i)^2) = (finrank ℝ W:ℝ) := by
    rw [sum_comm]
    simp only [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe,
      OrthonormalBasis.norm_eq_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [a] at e
  simpa only [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe] using e

theorem row_trace (W : Submodule ℝ (I → ℝ)) (f : I → I → ℝ)
    (mem : ∀ i, f i ∈ W) :
    (∑ i, f i i)^2 ≤ (finrank ℝ W:ℝ) * ∑ i, ∑ j, (f i j)^2 := by
  let g := (EuclideanSpace.equiv I ℝ).symm.toLinearEquiv
  let V := W.map g.toLinearMap
  let F (i : I) : V := ⟨g (f i),Submodule.mem_map_of_mem (mem i)⟩
  have h := row_projected_trace V F
  dsimp only [V] at h
  rw [g.finrank_map_eq] at h
  exact h

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A rank argument for labelled unit vectors with an auxiliary, possibly asymmetric kernel. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I}

variable [Fintype I] {W : Submodule ℝ (I → ℝ)} {n : ℕ} {a : ℝ}

theorem row_code (p : HasList W n) (K : I → I → ℝ)
    (mem : ∀ i, K i ∈ W) (diag : ∀ i, K i i = 1)
    (pair : ∀ i j, i ≠ j → (K i j)^2 ≤ a) (ha : 0 ≤ a)
    (small : 2*(n:ℝ)*a ≤ 1) : Fintype.card I ≤ 2*n := by
  have row (i : I) : ∑ j, (K i j)^2 ≤ 1 + (Fintype.card I:ℝ)*a := by
    calc
      _ ≤ ∑ j, ((if j = i then 1 else 0) + a) := by
        apply sum_le_sum
        intro j _
        by_cases h : j = i
        · simpa [h,diag] using ha
        · simpa [h] using pair i j (Ne.symm h)
      _ = _ := by simp [sum_add_distrib]
  have h := row_trace W K mem
  simp only [diag,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have e : (Fintype.card I:ℝ)^2 ≤
      n*((Fintype.card I:ℝ)*(1+(Fintype.card I:ℝ)*a)) := by
    refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact_mod_cast p.bound
    · simpa only [sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (s := (univ : Finset I)) (fun i _ => row i)
  have y := mul_le_mul_of_nonneg_left small (sq_nonneg (Fintype.card I:ℝ))
  have z : (Fintype.card I:ℝ) ≤ 2*(n:ℝ) := by
    by_contra! l
    have hpos : 0 < (Fintype.card I:ℝ) := lt_of_le_of_lt (by positivity) l
    nlinarith only [e,y,mul_lt_mul_of_pos_left l hpos]
  exact_mod_cast z

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem sym_row {A : Type} [Fintype A] (b : OrthonormalBasis A ℝ E)
    (v : I → E) (k : ℕ) :
    ∃ V : Submodule ℝ (I → ℝ), HasList V (Fintype.card (Sym A k)) ∧
         ∀ i, (fun j => ⟪v i,v j⟫^k) ∈ V := by
  let f (a : Sym A k) (i : I) := powers b (v i) a
  refine ⟨Submodule.span ℝ (Set.range f),⟨_,inferInstance,f,rfl,le_rfl⟩,fun i => ?_⟩
  have e : (fun j => ⟪v i,v j⟫^k) = ∑ a, f a i • f a := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,powers_dot]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a,rfl⟩)

omit [FiniteDimensional ℝ E] in
theorem polynomial_code {A : Type} [Fintype A] (b : OrthonormalBasis A ℝ E)
    (v : I → E) (unit : ∀ i, ‖v i‖ = 1) (p : HasList W n) (m k : ℕ)
    (K : I → I → ℝ) (mem : ∀ i, K i ∈ W^m) (diag : ∀ i, K i i = 1)
    (pair : ∀ i j, i ≠ j → |⟪v i, v j⟫^k*K i j| ≤ a^k)
    (small : 2*((Fintype.card (Sym A k):ℝ)*(n:ℝ)^m)*(a^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*(Fintype.card (Sym A k)*n^m) := by
  obtain ⟨T,t,ht⟩ := sym_row b v k
  refine row_code (t.mul (p.pow m)) (fun i j => ⟪v i, v j⟫^k*K i j)
    (fun i => Submodule.mul_mem_mul (ht i) (mem i)) ?_ ?_
    (sq_nonneg (a^k)) (by push_cast; exact small)
  · intro i
    rw [diag,real_inner_self_eq_norm_sq,unit,one_pow,one_pow,mul_one]
  · intro i j h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (pair i j h) _

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! All first degree matrix coefficients in a relative rotation use a common space of dimension at most d squared plus one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {I : Type}

omit [FiniteDimensional ℝ E] in
theorem coordinate_space (f : I → Rot E) (c : OrthonormalBasis A ℝ E) :
    ∃ W : Submodule ℝ (I → ℝ), HasList W ((Fintype.card A)^2 + 1) ∧
    1 ∈ W ∧ ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W := by
  let g : Option (A × A) → I → ℝ := fun a =>
    a.elim 1 fun v i => ⟪op (f i) (c v.1),c v.2⟫
  let W := Submodule.span ℝ (Set.range g)
  refine ⟨W,⟨_,inferInstance,g,rfl,by simp [sq]⟩,Submodule.subset_span ⟨none,rfl⟩,?_⟩
  intro x y
  have col (j : A) : (fun i => ⟪op (f i) (c j),y⟫) ∈ W := by
    have h : (fun i => ⟪op (f i) (c j),y⟫) =
        ∑ k, ⟪c k,y⟫ • g (some (j,k)) := by
      ext i
      rw [Finset.sum_apply,← c.sum_inner_mul_inner]
      apply sum_congr rfl
      intro k _
      exact mul_comm _ _
    rw [h]
    exact W.sum_mem fun k _ => W.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
  have h : (fun i => ⟪op (f i) x,y⟫) =
      ∑ j, ⟪c j,x⟫ • (fun i => ⟪op (f i) (c j),y⟫) := by
    ext i
    rw [Finset.sum_apply]
    conv_lhs => rw [← c.sum_repr' x]
    rw [map_sum,sum_inner]
    simp only [map_smul,real_inner_smul_left,Pi.smul_apply,smul_eq_mul]
  rw [h]
  exact W.sum_mem fun j _ => W.smul_mem _ (col j)

theorem cosine_lift {W : Submodule ℝ (I → ℝ)} (f : I → Rot E)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) (b : I → OrthonormalBasis A ℝ E) (z : I → A → ℝ)
    (d : ∀ i, Diagonal (b i) (cosOp (g⁻¹ * f i)) (z i)) :
    z ∈ liftRows b W := by
  intro x y
  have e (i : I) : specOp (b i) (z i) = cosOp (g⁻¹ * f i) :=
    specOp_ext (d i).eval
  have r (i : I) (x y : E) : ⟪op (g⁻¹ * f i) x,y⟫ = ⟪op (f i) x,op g y⟫ := by
    rw [map_mul,← adjoint_inner_left,counit]
    rfl
  have a (i : I) : ⟪op (g⁻¹ * f i)⁻¹ x,y⟫ = ⟪op (g⁻¹ * f i) y,x⟫ := by
    rw [real_inner_comm x,← adjoint_inner_left,counit]
    rfl
  simp_rw [e,cosOp,smul_apply,real_inner_smul_left,add_apply,inner_add_left,a,r]
  exact W.smul_mem _ (W.add_mem (rows x (op g y)) (rows y (op g x)))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Dimension cost for an adaptive commutator entry. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

theorem finite_from_list {I : Type} {D : Submodule ℝ (I → ℝ)} {m : ℕ} (h : HasList D m) :
    FiniteDimensional ℝ D := by
  obtain ⟨A,_,u,rfl,_⟩ := h
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range u)

theorem bracket_budget (μ : Law E) (g : Rot E → Rot E → ℝ) {c : ℝ} (pos : 0 ≤ c)
    (h : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ∃ A B : E →L[ℝ] E, ∃ x z : E,
      g r.2 s.2 ≤ (bracketEntry A B x z r.2 s.2)^2 ∧
      twoDraw μ (fun R S => (bracketEntry A B x z R S)^2) ≤ c) :
    twoDraw μ g ≤ ((finrank ℝ E:ℝ)^2+1)^4*c := by
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨W,a,_,w⟩ := coordinate_space (fun p : Rot E × Rot E => p.1) e
  obtain ⟨T,b,_,v⟩ := coordinate_space (fun p : Rot E × Rot E => p.2) e
  have l := (a.mul a).mul (b.mul b)
  have := finite_from_list l
  refine (restricted_bracket_bound μ W T w v g pos h).trans
    (mul_le_mul_of_nonneg_right ?_ pos)
  have d := l.bound
  rw [Fintype.card_fin] at d
  exact_mod_cast d.trans_eq (show (_ : ℕ) = (finrank ℝ E ^ 2 + 1)^4 by ring)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Pass from a group commutator to a quadratic matrix expression with a cubic error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

variable {h q : ℝ} {Q : Submodule ℝ E} {μ : Law E} {Y R S : Rot E}

def pulse (Y R S : Rot E) :=
  (R⁻¹*Y*R) * (S⁻¹*Y*S) * (R⁻¹*Y*R)⁻¹ * (S⁻¹*Y*S)⁻¹

theorem pulse_bounds (a : ‖offset Y‖ ≤ h) (R S : Rot E) :
    ‖offset (pulse Y R S)‖ ≤ 2*h^2 ∧
    ‖offset (pulse Y R S) - lieDelta (back R (offset Y)) (back S (offset Y))‖ ≤ 4*h^3 := by
  have w (U : Rot E) : ‖op (U⁻¹*Y*U)-1‖ ≤ h := by
    rw [shift_back]
    exact (back_bound _ _).trans a
  have c := pulse_remainder (w R) (w S)
  rw [shift_back,shift_back] at c
  exact c

theorem pulse_estimate (a : ‖offset Y‖ ≤ h)
    (m : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, OnPairs J K Q (offset (pulse Y r.2 s.2)) q)
    (p : LinePair J K Q x z) :
    twoDraw μ (fun R S => bracketEntry (offset Y) (offset Y) x z R S ^ 2) ≤
      (q+4*h^3)^2 := by
  refine (two_draw_le μ (g := fun _ _ => (q+4*h^3)^2) ?_).trans_eq ?_
  · intro r hr s hs
    have b := (pulse_bounds a r.2 s.2).2
    rw [norm_sub_rev] at b
    exact (sq_abs _).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) ((m r hr s hs).perturb b _ _ p) 2)
  · simp only [twoDraw,Law.mean_const]

theorem offset_adj_error (Y : Rot E) :
    ‖offset Y + adjoint (offset Y)‖ ≤ ‖offset Y‖^2 := by
  have u : adjoint (op Y)*op Y = 1 := by
    rw [reverse_adj,← map_mul,inv_mul_cancel,map_one]
  have i : offset Y + adjoint (offset Y) = -(adjoint (offset Y) * offset Y) := by
    rw [offset,map_sub,adjoint_one,sub_mul,mul_sub,u,mul_one,one_mul]
    abel
  rw [i,norm_neg,sq]
  exact (norm_mul_le _ _).trans_eq (by rw [adjoint.norm_map])

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
