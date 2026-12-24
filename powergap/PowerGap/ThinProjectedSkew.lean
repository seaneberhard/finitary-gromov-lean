/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ThinWordTest

/-! The derivative of U Z U* along a left rotation is the commutator with its generator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

def spun (Z : E →L[ℝ] E) (U : Rot E) := op U * Z * adjoint (op U)

omit [FiniteDimensional ℝ E] in
theorem mul_small (a : ‖X‖ ≤ 1) (b : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)

theorem spun_small (a : ‖Z‖ ≤ 1) (U : Rot E) : ‖spun Z U‖ ≤ 1 :=
  mul_small (mul_small (norm_op _) a) ((adjoint.norm_map _).le.trans (norm_op _))

theorem MatrixWord.adj (p : MatrixWord V t m f F) :
    MatrixWord V t m (fun U => adjoint (f U)) (fun U => adjoint (F U)) := by
  refine ⟨p.test.adj,fun U => (adjoint.norm_map _).le.trans (p.jet.val U),
    fun U => (adjoint.norm_map _).le.trans (p.jet.der U),?_⟩
  intro U
  have j := p.jet.rem U
  rw [← adjoint.norm_map (f (V*U)-f U-stride t • F U),map_sub,map_sub,map_smulₛₗ] at j
  simpa using j

theorem Tangent.matrix (h : Tangent Q J K H) (t : ℕ) :
    MatrixWord (h.cayley (stride t)) t 1 op (fun U => H*op U) := by
  refine ⟨test_op.weaken le_rfl (wordBudget_one _ _),
    fun U => (norm_op U).trans (wordBudget_one _ _),
    fun U => (mul_small h.bound (norm_op U)).trans (wordBudget_one _ _),?_⟩
  intro U
  rw [map_mul]
  have e : op (h.cayley (stride t))*op U - op U - stride t • (H*op U) =
      (op (h.cayley (stride t))-1-stride t • H)*op U := by
    rw [sub_mul,sub_mul,one_mul,smul_mul_assoc]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul (h.remainder _) ((norm_op _).trans
    (wordBudget_one _ _)) (norm_nonneg _) (sq_nonneg _))

theorem spun_deriv (h : Tangent Q J K H) (U : Rot E) :
    (H*op U*Z+op U*0)*adjoint (op U) + op U*Z*adjoint (H*op U) =
      H*spun Z U - spun Z U*H := by
  rw [transpose_mul,h.skew,mul_neg,mul_neg,mul_zero,add_zero,spun,sub_eq_add_neg]
  simp only [mul_assoc]

theorem Tangent.spun (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (z : ‖Z‖ ≤ 1) :
    MatrixWord (h.cayley (stride t)) t 4 (Sketch.spun Z)
      (fun U => H*Sketch.spun Z U - Sketch.spun Z U*H) := by
  have c := (((h.matrix t).mul (MatrixWord.fixed z) big dim).mul (h.matrix t).adj big dim)
  simp_rw [spun_deriv h] at c
  exact c

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! Inserting the commutator at each occurrence of the moving letter in an alternating product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {J K H X Y Z B : E →L[ℝ] E} {k m : ℕ}

def altWord (X Y : E →L[ℝ] E) (k : ℕ) := Y*(X*Y)^k

def insertTerm (X Y H : E →L[ℝ] E) (i j : ℕ) :=
  (Y*X)^i*H*altWord X Y j - altWord X Y i*H*(X*Y)^j

def insertions (X Y H : E →L[ℝ] E) (k : ℕ) : E →L[ℝ] E :=
  ∑ i ∈ range (k+1), insertTerm X Y H i (k-i)

theorem alt_zero (X Y : E →L[ℝ] E) : altWord X Y 0 = Y := by
  simp [altWord]

theorem alt_succ (X Y : E →L[ℝ] E) (k : ℕ) :
    altWord X Y (k+1) = Y*X*altWord X Y k := by
  rw [altWord,altWord,pow_succ']
  simp only [mul_assoc]

theorem alt_reverse (X Y : E →L[ℝ] E) (k : ℕ) :
    altWord X Y k = (Y*X)^k * Y := by
  induction k with
  | zero => simp [alt_zero]
  | succ k ih => rw [alt_succ,ih,pow_succ']; simp only [mul_assoc]

theorem alt_power (X Y : E →L[ℝ] E) (k : ℕ) :
    X * altWord X Y k = (X*Y)^(k+1) := by
  rw [altWord,← mul_assoc,← pow_succ']

theorem insert_zero (X Y H : E →L[ℝ] E) : insertions X Y H 0 = H*Y - Y*H := by
  simp [insertions,insertTerm,alt_zero]

theorem insertTerm_step (X Y H : E →L[ℝ] E) (i j : ℕ) :
    insertTerm X Y H (i+1) j = Y*X*insertTerm X Y H i j := by
  rw [insertTerm,insertTerm,pow_succ',alt_succ]
  simp only [mul_sub,mul_assoc]

theorem insert_succ (X Y H : E →L[ℝ] E) (k : ℕ) :
    insertions X Y H (k+1) =
      (H*Y-Y*H)*(X*altWord X Y k)+Y*(X*insertions X Y H k) := by
  rw [insertions,sum_range_succ',add_comm,insertions,← mul_assoc Y X,Finset.mul_sum]
  congr 1
  · rw [Nat.sub_zero,insertTerm,pow_zero,one_mul,alt_zero,alt_succ,alt_power,sub_mul,
      ← alt_power]
    simp only [mul_assoc]
  apply sum_congr rfl
  intro i _
  rw [Nat.succ_sub_succ_eq_sub,insertTerm_step]

theorem alt_small (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (k : ℕ) :
    ‖altWord X Y k‖ ≤ 1 := by
  induction k with
  | zero => rwa [alt_zero]
  | succ k ih => rw [alt_succ]; exact mul_small (mul_small y x) ih

theorem pow_small (x : ‖X‖ ≤ 1) (k : ℕ) : ‖X^k‖ ≤ 1 := by
  induction k with
  | zero => simpa only [pow_zero,map_one] using norm_op (1 : Rot E)
  | succ k ih => rw [pow_succ]; exact mul_small ih x

def SmallTracePairing (H : E →L[ℝ] E) (ε : ℝ) :=
  ∀ D : E →L[ℝ] E, ‖D‖ ≤ 1 → |tau (D*H)| ≤ ε

variable {ε : ℝ}

theorem SmallTracePairing.sandwich (h : SmallTracePairing H ε) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    |tau (X*H*Y)| ≤ ε := by
  rw [tau_comm,← mul_assoc]
  exact h _ (mul_small y x)

theorem SmallTracePairing.term (h : SmallTracePairing H ε) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (b : ‖B‖ ≤ 1) (i j : ℕ) :
    |tau (B*insertTerm X Y H i j)| ≤ 2*ε := by
  rw [insertTerm,mul_sub,map_sub,two_mul]
  simp only [← mul_assoc]
  exact (abs_sub _ _).trans (add_le_add
    (h.sandwich (mul_small b (pow_small (mul_small y x) _)) (alt_small x y j))
    (h.sandwich (mul_small b (alt_small x y i)) (pow_small (mul_small x y) _)))

theorem SmallTracePairing.insert (h : SmallTracePairing H ε) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (b : ‖B‖ ≤ 1) (k : ℕ) :
    |tau (B*insertions X Y H k)| ≤ (k+1:ℝ)*(2*ε) := by
  rw [insertions,mul_sum,map_sum]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h.term x y b i (k-i)).trans_eq
    (by simp))

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! Integration by parts for alternating words with a controlled weight in the moment law. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

variable {ε η : ℝ}

theorem Tangent.alt (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (k : ℕ) :
    MatrixWord (h.cayley (stride t)) t (5*k+4) (fun U => altWord X (Sketch.spun Z U) k)
      (fun U => insertions X (Sketch.spun Z U) H k) := by
  induction k with
  | zero =>
    simp only [mul_zero,zero_add,alt_zero,insert_zero]
    exact h.spun big dim z
  | succ k ih =>
    have a := (h.spun big dim z).mul (.fixed_mul x ih) big dim
    rw [show 5*(k+1)+4 = 4+(5*k+4)+1 by omega]
    simp only [alt_succ,insert_succ,mul_assoc] at a ⊢
    exact a

def Weight (V : Rot E) (t m : ℕ) (D : ℝ) (f : Rot E → ℝ) :=
  ∃ v, RealWord V t m f v ∧ ∀ U, |v U| ≤ D

omit [FiniteDimensional ℝ E] in
theorem Weight.weaken (p : Weight V t m C u) (l : m ≤ n) (c : C ≤ D) : Weight V t n D u := by
  obtain ⟨v,h,b⟩ := p
  exact ⟨v,h.weaken l,fun U => (b _).trans c⟩

omit [FiniteDimensional ℝ E] in
theorem weight_const {a : ℝ} (ha : |a| ≤ 1) :
    Weight (V : Rot E) t 0 0 (fun _ => a) := by
  have h := ha.trans (wordBudget_one t 0)
  exact ⟨fun _ => 0,⟨PolyTest.const _ h,Jet.const (by rwa [Real.norm_eq_abs])⟩,
    fun _ => by simp⟩

variable [Nontrivial E]

theorem Tangent.trace (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (k : ℕ) :
    RealWord (h.cayley (stride t)) t (5*k+4)
      (fun U => tau (B*altWord X (Sketch.spun Z U) k))
      (fun U => tau (B*insertions X (Sketch.spun Z U) H k)) :=
  (MatrixWord.fixed_mul b (h.alt big dim x z k)).tr

theorem Tangent.weight (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (l : SmallTracePairing H ε) (k : ℕ) :
    Weight (h.cayley (stride t)) t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*altWord X (Sketch.spun Z U) k)) :=
  ⟨_,h.trace big dim x z b k,fun U => l.insert x (spun_small z U) b k⟩

theorem Tangent.weighted (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (a : MomentLaw law t Q J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (l : SmallTracePairing B ε) (k : ℕ)
    (w : Weight (h.cayley (stride t)) t m D u) (ord : m + (5*k+4) + 1 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => u U * tau (B*insertions X (Sketch.spun Z U) H k))| ≤
      (tower t 175770)⁻¹ + D*ε := by
  obtain ⟨v,p,c⟩ := w
  have r := (p.mul (h.trace big dim x z b k) big).mean big a
    (h.admissible _) ord
  rw [Law.mean_add] at r
  have y : |law.mean (fun U => v U * tau (B*altWord X (Sketch.spun Z U) k))| ≤ D*ε := by
    rw [← expect_eq]
    apply expect_bound
    intro U
    rw [abs_mul]
    rw [tau_comm]
    exact mul_le_mul (c U) (l _ (alt_small x (spun_small z U) k))
      (abs_nonneg _) ((abs_nonneg _).trans (c U))
  have aux {a b r s : ℝ} (e : |a+b| ≤ r) (f : |a| ≤ s) : |b| ≤ r+s := by
    simpa only [add_sub_cancel_left] using (abs_sub (a+b) a).trans (add_le_add e f)
  exact aux r y

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! Differentiable weights built from normalized traces. The cost of one insertion is measured by its trace against contractions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

variable {ε η : ℝ}

section
omit [FiniteDimensional ℝ E]
theorem Weight.mul (p : Weight V t m C u) (q : Weight V t n D v) (big : 6000001 ≤ t)
    (a : ∀ U, |u U| ≤ 1) (b : ∀ U, |v U| ≤ 1) :
    Weight V t (m+n+1) (C+D) (fun U => u U*v U) := by
  obtain ⟨w,h,c⟩ := p
  obtain ⟨z,k,d⟩ := q
  refine ⟨_,h.mul k big,fun U => (abs_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b _)).trans (c _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (a _)).trans (d _)

theorem Weight.sub (p : Weight V t m C u) (q : Weight V t m D v) (big : 6000001 ≤ t) :
    Weight V t (m+1) (C+D) (fun U => u U-v U) := by
  obtain ⟨w,h,c⟩ := p
  obtain ⟨z,k,d⟩ := q
  exact ⟨_,h.sub k big,fun U => (abs_sub _ _).trans (add_le_add (c _) (d _))⟩

theorem weight_sum {I : Type} (a : Finset I) {x : I → Rot E → ℝ}
    (p : ∀ i ∈ a, Weight V t m C (x i)) (c : (a.card:ℝ) ≤ tower t 4) :
    Weight V t (m+1) (a.card*C) (fun U => ∑ i ∈ a, x i U) := by
  choose! w h b using p
  refine ⟨_,real_word_sum a h c,fun U => (abs_sum_le_sum_abs _ _).trans ?_⟩
  exact (sum_le_sum fun i hi => b i hi U).trans_eq (by simp)
end

variable [Nontrivial E]

theorem Tangent.power_right (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (e : 0 ≤ ε) (l : SmallTracePairing H ε) (k : ℕ) :
    Weight (h.cayley (stride t)) t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*(X*Sketch.spun Z U)^k)) := by
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (weight_const ((tau_bound _).trans b)).weaken (by omega) (by positivity)
  | succ k =>
    simp_rw [← alt_power,← mul_assoc B X]
    exact (h.weight big dim x z (mul_small b x) l k).weaken (by omega)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem tau_reverse_succ (B X Y : E →L[ℝ] E) (k : ℕ) :
    tau (B*(Y*X)^(k+1)) = tau (X*B*altWord X Y k) := by
  rw [pow_succ,← mul_assoc,← mul_assoc,tau_comm _ X,alt_reverse]
  simp only [mul_assoc]

theorem Tangent.power_left (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (e : 0 ≤ ε) (l : SmallTracePairing H ε) (k : ℕ) :
    Weight (h.cayley (stride t)) t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*(Sketch.spun Z U*X)^k)) := by
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (weight_const ((tau_bound _).trans b)).weaken (by omega) (by positivity)
  | succ k =>
    simp_rw [tau_reverse_succ]
    exact (h.weight big dim x z (mul_small x b) l k).weaken (by omega)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! The trace recurrence as a weight in its own differentiation identity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

variable {ε η : ℝ}

variable {S : E →L[ℝ] E} {R : Fin 4 → E →L[ℝ] E}

def loopTerm (S B X Y : E →L[ℝ] E) (i j : ℕ) : ℝ :=
  tau (adjoint S * (Y*X)^i) * tau (B*S*altWord X Y j) -
  tau (adjoint S * altWord X Y i) * tau (B*S*(X*Y)^j)

def loopSum (R : Fin 4 → E →L[ℝ] E) (B X Y : E →L[ℝ] E) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), ∑ r, loopTerm (R r) B X Y i (k-i)

theorem trace_small (b : ‖B‖ ≤ 1) (x : ‖X‖ ≤ 1) : |tau (B*X)| ≤ 1 :=
  (tau_bound _).trans (mul_small b x)

theorem loopTerm_bound (s : ‖S‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (i j : ℕ) : |loopTerm S B X Y i j| ≤ 2 := by
  have a := (adjoint.norm_map _).le.trans s
  have c := mul_small b s
  have aux {u v : ℝ} (p : |u| ≤ 1) (q : |v| ≤ 1) : |u*v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) q).trans p
  refine (abs_sub _ _).trans ((add_le_add
    (aux (trace_small a (pow_small (mul_small y x) i)) (trace_small c (alt_small x y j)))
    (aux (trace_small a (alt_small x y i)) (trace_small c (pow_small (mul_small x y) j)))).trans ?_)
  norm_num

theorem loopSum_bound (r : ∀ i, ‖R i‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (k : ℕ) :
    |loopSum R B X Y k| ≤ (k+1:ℝ) * 8 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      loopTerm_bound (r j) b x y i (k-i))).trans_eq ?_)
  norm_num

variable [Nontrivial E]

theorem Tangent.loop_term (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (s : ‖S‖ ≤ 1) (e : 0 ≤ ε) (l : SmallTracePairing H ε) (i j : ℕ) :
    Weight (h.cayley (stride t)) t (5*(i+j)+10) ((i+j+2:ℝ)*(4*ε))
      (fun U => loopTerm S B X (Sketch.spun Z U) i j) := by
  have a := (adjoint.norm_map _).le.trans s
  have c := mul_small b s
  have p := (h.power_left big dim x z a e l i).mul (h.weight big dim x z c l j) big
    (fun U => trace_small a (pow_small (mul_small (spun_small z U) x) i))
    (fun U => trace_small c (alt_small x (spun_small z U) j))
  have q := (h.weight big dim x z a l i).mul (h.power_right big dim x z c e l j) big
    (fun U => trace_small a (alt_small x (spun_small z U) i))
    (fun U => trace_small c (pow_small (mul_small x (spun_small z U)) j))
  exact (p.sub q big).weaken (by omega) (le_of_eq (by ring))

theorem Tangent.loop_weight (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (r : ∀ i, ‖R i‖ ≤ 1) (e : 0 ≤ ε) (l : SmallTracePairing H ε) (small : k+1 ≤ momentOrder t (finrank ℝ E)) :
    Weight (h.cayley (stride t)) t (5*k+12) ((k+1:ℝ)*(k+2)*16*ε)
      (fun U => loopSum R B X (Sketch.spun Z U) k) := by
  have d : (↑(range (k+1)).card:ℝ) ≤ tower t 4 := by
    rw [card_range]
    exact strong_dim big ((small.trans (moment_order_le big _)).trans (Nat.pow_le_pow_right (by omega) (by decide))) _ (by decide)
  have c : (↑(univ : Finset (Fin 4)).card:ℝ) ≤ tower t 4 := by
    simpa using four_cost big
  have p (i : ℕ) (hi : i ∈ range (k+1)) (j : Fin 4) (_ : j ∈ (univ : Finset (Fin 4))) :
      Weight (h.cayley (stride t)) t (5*k+10) ((k+2:ℝ)*(4*ε))
        (fun U => loopTerm (R j) B X (Sketch.spun Z U) i (k-i)) := by
    have u : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have a := h.loop_term big dim x z b (r j) e l i (k-i)
    rw [Nat.add_sub_of_le u,Nat.cast_sub u,add_sub_cancel] at a
    exact a
  have w := weight_sum (range (k+1)) (fun i hi => weight_sum univ (p i hi) c) d
  exact w.weaken le_rfl (le_of_eq (by simp only [card_range,card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; ring))

theorem Tangent.loop_average (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (a : MomentLaw law t Q J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (r : ∀ i, ‖R i‖ ≤ 1) (e : 0 ≤ ε) (l : SmallTracePairing H ε)
    (s : ‖S‖ ≤ 1) (w : SmallTracePairing (B*S) η) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => loopSum R B X (Sketch.spun Z U) k *
      tau (B*S*insertions X (Sketch.spun Z U) H k))| ≤
        (tower t 175770)⁻¹ + (k+1:ℝ)*(k+2)*16*ε*η :=
  h.weighted big dim a x z (mul_small b s) w k
    (h.loop_weight big dim x z b r e l (by omega)) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! Real matrix units and contractive skew generators. Both trace estimates retain the reciprocal of dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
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

theorem SmallTracePairing.left (h : SmallTracePairing H ε) (x : ‖X‖ ≤ 1) : SmallTracePairing (X*H) ε := by
  intro D d
  rw [← mul_assoc]
  exact h _ (mul_small d x)

theorem SmallTracePairing.right (h : SmallTracePairing H ε) (x : ‖X‖ ≤ 1) : SmallTracePairing (H*X) ε := by
  intro D d
  rw [← mul_assoc]
  exact h.sandwich d x

theorem SmallTracePairing.sub (h : SmallTracePairing H ε) (x : SmallTracePairing X η) : SmallTracePairing (H-X) (ε+η) := by
  intro D d
  rw [mul_sub,map_sub]
  exact (abs_sub _ _).trans (add_le_add (h _ d) (x _ d))

theorem SmallTracePairing.scale (h : SmallTracePairing H ε) (s : ℝ) : SmallTracePairing (s • H) (|s| * ε) := by
  intro D d
  rw [mul_smul_comm,map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ d) (abs_nonneg _)

omit [Fintype I] in
theorem SmallTracePairing.sum (u : Finset I) (T : I → E →L[ℝ] E) (p : ∀ i ∈ u, SmallTracePairing (T i) ε) :
    SmallTracePairing (∑ i ∈ u, T i) (u.card*ε) := by
  intro D d
  rw [mul_sum,map_sum]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => p i hi D d).trans_eq (by simp))

theorem mul_rank (M : E →L[ℝ] E) (x y : E) :
    M*rankOne ℝ x y = rankOne ℝ (M x) y := by
  ext z
  change M (rankOne ℝ x y z) = _
  rw [rankOne_apply,map_smul,rankOne_apply]

theorem rank_sandwich (x y z w : E) (M : E →L[ℝ] E) :
    rankOne ℝ x y * M * rankOne ℝ z w = ⟪y,M z⟫ • rankOne ℝ x w := by
  rw [mul_rank]
  change rankOne ℝ (rankOne ℝ x y (M z)) w = _
  rw [rankOne_apply,map_smul,smul_apply]

def crossGen (x y : E) := (1/2:ℝ) • (rankOne ℝ x y - rankOne ℝ y x)

theorem cross_bound {x y : E} (a : ‖x‖ = 1) (c : ‖y‖ = 1) :
    ‖crossGen x y‖ ≤ 1 := by
  rw [crossGen,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_rankOne,norm_rankOne,a,c]
  norm_num

variable [FiniteDimensional ℝ E]

theorem rank_thin {x y : E} (a : ‖x‖ ≤ 1) (c : ‖y‖ ≤ 1) :
    SmallTracePairing (rankOne ℝ x y) (dR E)⁻¹ := by
  intro D d
  rw [mul_rank,tau_eq,realTr_rank,abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E))]
  apply mul_le_of_le_one_right (inv_nonneg.mpr (dR_nonneg E))
  rw [real_inner_comm]
  exact (inner_estimate _ c).trans ((D.le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) a).trans d))

theorem cross_thin {x y : E} (a : ‖x‖ = 1) (c : ‖y‖ = 1) :
    SmallTracePairing (crossGen x y) (dR E)⁻¹ := by
  have h := ((rank_thin a.le c.le).sub (rank_thin c.le a.le)).scale (1/2)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),show (1/2:ℝ)*((dR E)⁻¹+(dR E)⁻¹) =
    (dR E)⁻¹ by ring] at h
  exact h

theorem cross_skew (x y : E) : adjoint (crossGen x y) = -crossGen x y := by
  simp only [crossGen,map_smulₛₗ,map_sub,adjoint_rankOne]
  simp [← smul_neg,neg_sub]

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! Exact summation of conjugation by all the coordinate skew generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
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

theorem expand_basis (x : E) : ∑ i, ⟪b i,x⟫ • b i = x := by
  simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x

theorem units_id : ∑ i, rankOne ℝ (b i) (b i) = 1 := by
  ext x
  simp only [sum_apply,rankOne_apply,expand_basis]
  rfl

theorem trace_units (M : E →L[ℝ] E) :
    ∑ i, ∑ j, rankOne ℝ (b i) (b j) * M * rankOne ℝ (b j) (b i) =
      realTr M • (1 : E →L[ℝ] E) := by
  have h : ∑ j, ⟪b j,M (b j)⟫ = realTr M :=
    (sum_congr rfl (fun j _ => real_inner_comm _ _)).trans (realTr_basis b M).symm
  simp only [rank_sandwich,← sum_smul,h,← Finset.smul_sum,units_id]

variable [FiniteDimensional ℝ E]

theorem transpose_units (M : E →L[ℝ] E) :
    ∑ i, ∑ j, rankOne ℝ (b i) (b j) * M * rankOne ℝ (b i) (b j) = adjoint M := by
  ext x
  have a (i : I) :
      ∑ j, ⟪b j,M (b i)⟫ * ⟪b j,x⟫ = ⟪b i,adjoint M x⟫ := by
    simp_rw [real_inner_comm (M (b i)),b.sum_inner_mul_inner,adjoint_inner_right]
  simp only [sum_apply,rank_sandwich,smul_apply,rankOne_apply,smul_smul,← sum_smul,a,
    expand_basis]

theorem cross_product_sum (M : E →L[ℝ] E) :
    ∑ i, ∑ j, crossGen (b i) (b j) * M * crossGen (b i) (b j) =
      (1/2:ℝ) • (adjoint M - realTr M • (1 : E →L[ℝ] E)) := by
  have x := sum_comm.trans (transpose_units b M)
  have y := sum_comm.trans (trace_units b M)
  simp only [crossGen,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,sum_sub_distrib,
    ← Finset.smul_sum,transpose_units,trace_units,x,y]
  module

theorem cross_sum_translate (M A C : E →L[ℝ] E) :
    ∑ i, ∑ j, crossGen (b i) (b j) * M * (A * crossGen (b i) (b j) * C) =
      ((1/2:ℝ) • (adjoint (M*A) - realTr (M*A) • (1 : E →L[ℝ] E))) * C := by
  rw [← cross_product_sum b (M*A),sum_mul]
  simp only [sum_mul,mul_assoc]

theorem tau_cross_sum (M A C B D : E →L[ℝ] E) :
    ∑ i, ∑ j, tau (B * (crossGen (b i) (b j) * M *
      (A * crossGen (b i) (b j) * C)) * D) =
      (1/2:ℝ)*(tau (B * adjoint (M*A) * C * D) - realTr (M*A) * tau (B*C*D)) := by
  simp only [← map_sum,← sum_mul,← mul_sum,cross_sum_translate,smul_mul_assoc,
    mul_smul_comm,sub_mul,one_mul,mul_sub,map_smul,map_sub,smul_eq_mul]
  simp only [mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! The exceptional space expanded by the scalar list costs at most four times its rank. Its projection has the corresponding small normalized trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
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

theorem proj_expand (W : Submodule ℝ E) (c : OrthonormalBasis I ℝ W) :
    W.starProjection = ∑ i, rankOne ℝ (c i : E) (c i : E) := by
  ext x
  have h (i : I) : ⟪(c i:E),x⟫ = ⟪c i,W.orthogonalProjectionOnto x⟫ := by
    have e := W.inner_starProjection_left_eq_right (c i : E) x
    rw [starProjection_eq_self_iff.mpr (c i).property] at e
    exact e
  simp only [sum_apply,rankOne_apply,h]
  have v := congrArg (W.subtype : W →ₗ[ℝ] E) (expand_basis c (W.orthogonalProjectionOnto x))
  rw [map_sum] at v
  simp only [map_smul] at v
  exact v.symm

theorem proj_thin (W : Submodule ℝ E) :
    SmallTracePairing W.starProjection (dR W * (dR E)⁻¹) := by
  let c := stdOrthonormalBasis ℝ W
  rw [proj_expand W c]
  have h (i) : ‖(c i:E)‖ ≤ 1 := (c.orthonormal.1 i).le
  simpa only [card_univ,Fintype.card_fin,dR] using
    (SmallTracePairing.sum univ (fun i => rankOne ℝ (c i:E) (c i:E)) (fun i _ => rank_thin (h i) (h i)))

theorem proj_small (W : Submodule ℝ E) : ‖W.starProjection‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact W.norm_starProjection_apply_le _

omit [Fintype I] in
theorem rank_sup_bound (s : Finset I) (U : I → Submodule ℝ E)
    (d : ℕ) (h : ∀ i, finrank ℝ (U i) ≤ d) :
    finrank ℝ ↥(s.sup U) ≤ s.card*d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s a ih =>
    rw [Finset.sup_insert,card_insert_of_notMem a,add_mul,one_mul]
    have m := finrank_sup_add_finrank_inf_eq (U i) (s.sup U)
    have := h i
    omega

def exceptionalHull (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) :=
  univ.sup fun i => Q.map (R i).toLinearMap

theorem hull_rank (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) :
    finrank ℝ ↥(exceptionalHull Q R) ≤ 4 * finrank ℝ Q := by
  have h := rank_sup_bound (univ : Finset (Fin 4))
    (fun i => Q.map (R i).toLinearMap) (finrank ℝ Q) (fun i => finrank_map_le _ _)
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem hull_kill (R : Fin 4 → E →L[ℝ] E) {x : E} (h : x ∈ Q) (i : Fin 4) :
    (exceptionalHull Q R)ᗮ.starProjection (R i x) = 0 := by
  rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
  have m : Q.map (R i).toLinearMap ≤ exceptionalHull Q R :=
    Finset.le_sup (f := fun i => Q.map (R i).toLinearMap) (mem_univ i)
  exact m (show R i x ∈ Q.map (R i).toLinearMap from ⟨x,h,rfl⟩)

theorem SmallTracePairing.adj (h : SmallTracePairing H ε) : SmallTracePairing (adjoint H) ε := by
  intro D d
  rw [← tau_adj,transpose_mul,adjoint_adjoint,tau_comm]
  exact h _ ((adjoint.norm_map D).le.trans d)

structure Shield (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) (P : E →L[ℝ] E) (ε : ℝ) : Prop where
  bound : ‖P‖ ≤ 1
  zero : ∀ x ∈ Q, ∀ i, P (R i x) = 0
  trace : SmallTracePairing (1-P) ε

theorem shield (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) :
    ∃ P, Shield Q R P (4*dR Q*(dR E)⁻¹) := by
  let W := exceptionalHull Q R
  refine ⟨Wᗮ.starProjection,proj_small _,fun _ h => hull_kill R h,?_⟩
  rw [show Wᗮ.starProjection = 1 - W.starProjection from W.starProjection_orthogonal,
    sub_sub_cancel]
  have h : dR W ≤ 4*dR Q := by unfold dR; exact_mod_cast hull_rank Q R
  intro D d
  exact (proj_thin W D d).trans
    (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (dR_nonneg E)))

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! Averaging conjugations by the scalar list. Missing units in the real or complex case are represented by zero. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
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

def units4 (J K : E →L[ℝ] E) : Fin 4 → E →L[ℝ] E := ![1,J,K,J*K]

def plusConj (J D : E →L[ℝ] E) := D + adjoint J * D * J

def fourConj (R : Fin 4 → E →L[ℝ] E) (D : E →L[ℝ] E) :=
  ∑ i, adjoint (R i) * D * R i

theorem double_conj (J K D : E →L[ℝ] E) :
    fourConj (units4 J K) D = plusConj K (plusConj J D) := by
  simp [fourConj,units4,Fin.sum_univ_succ,plusConj,adj_id,transpose_mul,mul_add,add_mul,
    mul_assoc,add_assoc]

theorem scalar_cases (h : ScalarList J K) : (J = 0 ∨ Imaginary J) ∧
    (K = 0 ∨ Imaginary K) ∧ K*J = -(J*K) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨j,rfl⟩ | ⟨j,k,a⟩
  · simp
  · simp [j]
  exact ⟨.inr j,.inr k,a⟩

theorem scalar_norm (h : J = 0 ∨ Imaginary J) : ‖J‖ ≤ 1 := by
  rcases h with rfl|h
  · simp
  exact h.norm

theorem units4_bound (h : ScalarList J K) (i : Fin 4) : ‖units4 J K i‖ ≤ 1 := by
  obtain ⟨j,k,_⟩ := scalar_cases h
  fin_cases i
  · change ‖(1:E →L[ℝ] E)‖ ≤ 1
    simpa only [map_one] using norm_op (1 : Rot E)
  · exact scalar_norm j
  · exact scalar_norm k
  · exact mul_small (scalar_norm j) (scalar_norm k)

theorem plusConj_comm (h : J = 0 ∨ Imaginary J) (D : E →L[ℝ] E) :
    J * plusConj J D = plusConj J D * J := by
  rcases h with rfl|h
  · simp
  rw [plusConj,h.skew,mul_add,add_mul,neg_mul,neg_mul,mul_neg,neg_mul,
    ← mul_assoc,← mul_assoc,h.square,mul_assoc _ J J,h.square]
  simp [add_comm]

theorem plusConj_keeps (h : K = 0 ∨ Imaginary K) (anti : K*J = -(J*K)) (c : J*D = D*J) :
    J * plusConj K D = plusConj K D * J := by
  rcases h with rfl|h
  · simpa [plusConj] using c
  have a : J*K = -(K*J) := by rw [anti,neg_neg]
  rw [plusConj,h.skew,mul_add,add_mul,c,neg_mul,neg_mul,mul_neg,neg_mul,← mul_assoc,
    ← mul_assoc,a,neg_mul,neg_mul,neg_neg]
  rw [mul_assoc K J D,c]
  simp only [mul_assoc,anti,mul_neg,neg_neg]

theorem units4_comm (h : ScalarList J K) (D : E →L[ℝ] E) :
    J * fourConj (units4 J K) D = fourConj (units4 J K) D * J ∧
    K * fourConj (units4 J K) D = fourConj (units4 J K) D * K := by
  rw [double_conj]
  obtain ⟨j,k,a⟩ := scalar_cases h
  exact ⟨plusConj_keeps k a (plusConj_comm j D),plusConj_comm k _⟩

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! Only the infinitesimal direction has to commute with the scalar list. A different skew matrix can be used in the test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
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

def tiltGen (R : Fin 4 → E →L[ℝ] E) (P H : E →L[ℝ] E) :=
  (1/4:ℝ) • ∑ i, adjoint (P*R i) * H * (P*R i)

theorem tiltGen_eq (R : Fin 4 → E →L[ℝ] E) (P H : E →L[ℝ] E) :
    tiltGen R P H = (1/4:ℝ) • fourConj R (adjoint P * H * P) := by
  simp only [tiltGen,fourConj,transpose_mul,mul_assoc]

theorem tiltGen_skew (R : Fin 4 → E →L[ℝ] E) (P : E →L[ℝ] E) (a : adjoint H = -H) :
    adjoint (tiltGen R P H) = -tiltGen R P H := by
  simp only [tiltGen,map_smulₛₗ,map_sum,transpose_mul,a,adjoint_adjoint,mul_neg,neg_mul,
    mul_assoc,sum_neg_distrib,smul_neg]
  simp

theorem tiltGen_small (r : ∀ i, ‖R i‖ ≤ 1) (p : ‖P‖ ≤ 1) (h : ‖H‖ ≤ 1) :
    ‖tiltGen R P H‖ ≤ 1 := by
  have z i := mul_small p (r i)
  have a i := mul_small (mul_small ((adjoint.norm_map _).le.trans (z i)) h) (z i)
  rw [tiltGen,norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => a i)) (norm_nonneg _)).trans ?_
  norm_num

theorem tiltGen_thin (r : ∀ i, ‖R i‖ ≤ 1) (p : ‖P‖ ≤ 1) (h : SmallTracePairing H η) :
    SmallTracePairing (tiltGen R P H) η := by
  have z i := mul_small p (r i)
  have a i := (h.left ((adjoint.norm_map _).le.trans (z i))).right (z i)
  have v := (SmallTracePairing.sum univ _ (fun i _ => a i)).scale (1/4)
  rw [show |(1/4:ℝ)| * ((↑(univ : Finset (Fin 4)).card:ℝ)*η) = η by norm_num; ring] at v
  exact v

theorem Shield.tangent (p : Shield Q (units4 J K) P ε) (h : ScalarList J K)
    (a : adjoint H = -H) (c : ‖H‖ ≤ 1) :
    Tangent Q J K (tiltGen (units4 J K) P H) := by
  have d := units4_comm h (adjoint P*H*P)
  refine ⟨tiltGen_skew _ _ a,tiltGen_small (units4_bound h) p.bound c,?_,?_,?_⟩
  · rw [tiltGen_eq,mul_smul_comm,smul_mul_assoc,d.1]
  · rw [tiltGen_eq,mul_smul_comm,smul_mul_assoc,d.2]
  intro x hx
  have u i : (P*units4 J K i) x = 0 := p.zero x hx i
  rw [tiltGen,smul_apply,sum_apply]
  refine Eq.trans (congrArg (fun z : E => (1/4:ℝ) • z) (sum_eq_zero ?_)) (smul_zero _)
  intro i _
  change (adjoint (P * units4 J K i) * H) ((P*units4 J K i) x) = 0
  rw [u,map_zero]

end Sketch
end BGT.Gap.Power.Rotations.Thin
end
