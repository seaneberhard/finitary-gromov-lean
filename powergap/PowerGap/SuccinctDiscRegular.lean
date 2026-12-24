/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctShieldedRule

/-! An error in either trace is multiplied by the other trace. Keep that factor for the moment recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

theorem pair_change_sum {a b a' b' x y : ℝ} (p : 0 ≤ ε)
    (f : |a-a'| ≤ ε) (g : |b-b'| ≤ ε+ε) (h : |a| ≤ x) (k : |b| ≤ y) :
    |a*b-a'*b'| ≤ 2*ε*(x+y+ε) := by
  have h' := (abs_sub a (a-a')).trans (add_le_add h f)
  rw [sub_sub_cancel] at h'
  rw [show a*b-a'*b'=(a-a')*b+a'*(b-b') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have z := (abs_nonneg _).trans k
  refine (add_le_add (mul_le_mul f k (abs_nonneg _) p)
    (mul_le_mul h' g (abs_nonneg _) ((abs_nonneg _).trans h'))).trans ?_
  linarith only [mul_nonneg p z]

theorem two_trace_change (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε)
    (s : ‖S‖ ≤ 1) (a : ‖A‖ ≤ 1) (d : ‖D‖ ≤ 1) (x : ‖X‖ ≤ 1) :
    |tau (adjoint A*X*S*D)-tau (adjoint (P*A)*X*(P*S)*D)| ≤ ε+ε := by
  have l : Thin (S-P*S) ε := by simpa only [sub_mul,one_mul] using t.right s
  have g : Thin (A-P*A) ε := by simpa only [sub_mul,one_mul] using t.right a
  have h : |tau (adjoint A*X*S*D)-tau (adjoint A*X*(P*S)*D)| ≤ ε := by
    rw [← map_sub,← sub_mul,← mul_sub]
    exact l.sandwich (mul_small ((adjoint.norm_map _).le.trans a) x) d
  have k : |tau (adjoint A*X*(P*S)*D)-tau (adjoint (P*A)*X*(P*S)*D)| ≤ ε := by
    rw [← map_sub,← sub_mul,← sub_mul,← sub_mul,← map_sub,mul_assoc,mul_assoc,tau_comm]
    exact g.adj _ (mul_small x (mul_small (mul_small p s) d))
  exact (abs_sub_le _ _ _).trans (add_le_add h k)

theorem screen_pair (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (x : ‖X‖ ≤ 1) (m : ‖M‖ ≤ 1) (d : ‖D‖ ≤ 1)
    (cx : Commute J X) (cm : Commute J M) (cd : Commute J D)
    {i : Fin 4} (lo : i = 0 ∨ i = 1) (j : Fin 4) :
    |tracePair (units4 J K j) (adjoint (units4 J K i)*X) M D -
      tracePair (screen P (units4 J K) j) (adjoint (screen P (units4 J K) i)*X) M D| ≤
      2*ε*(‖ctau J M‖ + ‖ctau J (X*D)‖ + ε) := by
  refine pair_change_sum ep ?_ (two_trace_change p t (units4_bound s j) (units4_bound s i) d x)
    (unit_entry s cm j) (mixed_entry s cx cd lo j)
  have h : Thin (units4 J K j-P*units4 J K j) ε := by
    simpa only [sub_mul,one_mul] using t.right (units4_bound s j)
  rw [← map_sub,← sub_mul,← map_sub,tau_comm]
  exact h.adj M m

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A pair of single-trace factors. Only the second one depends on the row index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

def leftTest (S : E →L[ℝ] E) (M : ℕ → E →L[ℝ] E) (i : ℕ) : ℝ :=
  tau (adjoint S*M i)

def rightTest (S A B : E →L[ℝ] E) (D : ℕ → E →L[ℝ] E) (i : ℕ) : ℝ :=
  tau (adjoint A*B*S*D i)

def fixedTests (z : ℂ) (N : ℕ) (P S : E →L[ℝ] E) (M : ℕ → E →L[ℝ] E) :=
  ‖realPoly N (leftTest S M) z-realPoly N (leftTest (P*S) M) z‖ ≤ tol

def variedTests (z : ℂ) (N : ℕ) (P S A X : E →L[ℝ] E) (D : ℕ → E →L[ℝ] E) (m : ℕ) :=
  ‖realPoly N (rightTest S A (X^(m+1)) D) z -
    realPoly N (rightTest (P*S) (P*A) (X^(m+1)) D) z‖ ≤ tol*2^m

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Rectangles of scalar products have bounded radial first moments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}

theorem coord_energy (a : m ≤ N) (l : m ≤ 2^h) (f : ℕ → ℝ)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖realPoly m f (z₀ k)‖^2 ≤
      ((h:ℝ)+1)^2*((N:ℝ)*∑ i ∈ range m, (f i)^2) := by
  obtain ⟨A,c,u⟩ := radial_energy a l f
  exact (sum_le_sum fun k hk => (u k hk).2 _ (w k hk)).trans c

omit [FiniteDimensional ℝ E] in
theorem vector_energy {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (a : m ≤ N) (l : m ≤ 2^h) {v : ℕ → E} (p : ∀ j, ‖v j‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ∑ t, ‖realPoly m (fun i => ⟪e t,v i⟫) (z₀ k)‖^2 ≤
      ((h:ℝ)+1)^2*((N:ℝ)*m) := by
  rw [sum_comm]
  refine (sum_le_sum fun t _ => coord_energy a l (fun i => ⟪e t,v i⟫) w).trans ?_
  rw [← mul_sum,← mul_sum,sum_comm]
  simp only [e.sum_sq_inner_right]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using sum_le_sum (s := range m) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (p i) 2)

def hankelSq (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, (f (i+j) : ℂ) * z^(i+j)

omit [FiniteDimensional ℝ E] in
theorem rect_decomp {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {v u : ℕ → E} {f : ℕ → ℝ} (p : ∀ i j, f (i+j) = ⟪v i,u j⟫) (m : ℕ) (z : ℂ) :
    hankelSq m f z = ∑ t, realPoly m (fun i => ⟪e t,v i⟫) z *
      realPoly m (fun j => ⟪e t,u j⟫) z := by
  simp only [hankelSq,realPoly,poly,sum_mul_sum,p]
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun j _ => ?_
  rw [← e.sum_inner_mul_inner,Complex.ofReal_sum,sum_mul,pow_add]
  refine sum_congr rfl fun t _ => ?_
  rw [real_inner_comm (v i),Complex.ofReal_mul]
  ring
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The first moment of a square Hankel sum for a matrix coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}

theorem rect_bound (a : m ≤ N) (l : m ≤ 2^h)
    {v u : ℕ → E} {f : ℕ → ℝ} (p : ∀ i j, f (i+j) = ⟪v i,u j⟫)
    (q : ∀ i, ‖v i‖ ≤ 1) (r : ∀ j, ‖u j‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖hankelSq m f (z₀ k)‖ ≤ ((h:ℝ)+1)^2*((N:ℝ)*m) := by
  let e := stdOrthonormalBasis ℝ E
  have L := vector_energy e a l q w
  have R := vector_energy e a l r w
  have A (k : ℕ) :
      2*‖hankelSq m f (z₀ k)‖ ≤ (∑ t, ‖realPoly m (fun i => ⟪e t,v i⟫) (z₀ k)‖^2) +
        (∑ t, ‖realPoly m (fun j => ⟪e t,u j⟫) (z₀ k)‖^2) := by
    rw [rect_decomp e p,← sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [norm_mul,← mul_assoc]
    exact two_mul_le_add_sq _ _
  have B := sum_le_sum (s := range N) (fun k _ => A k)
  rw [← mul_sum,sum_add_distrib] at B
  linarith only [B,L,R]

def powerCoeff (T : E →L[ℝ] E) (x y : E) (j : ℕ) := ⟪x,(T^j) y⟫

theorem coeff_rect (a : m ≤ N) (l : m ≤ 2^h)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖hankelSq m (powerCoeff T x y) (z₀ k)‖ ≤ ((h:ℝ)+1)^2*((N:ℝ)*m) := by
  apply rect_bound a l (v := fun i => adjoint (T^i) x) (u := fun j => (T^j) y) _ _ _ w
  · intro i j
    rw [powerCoeff,pow_add,adjoint_inner_left]
    rfl
  · intro i
    refine ((adjoint (T^i)).le_opNorm x).trans ?_
    rw [adjoint.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_small q _)).trans r
  intro j
  exact ((T^j).le_opNorm y).trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_small q _)).trans s)
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Splitting the sum of prefixes and its complementary sum into two half-scale sums and a Hankel rectangle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def down (m : ℕ) (f : ℕ → ℝ) (z : ℂ) := ∑ i ∈ range m, realPoly i f z
def up (m : ℕ) (f : ℕ → ℝ) (z : ℂ) := m * realPoly m f z - down m f z

theorem real_append (n m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    realPoly (n+m) f z =
      realPoly n f z + z^n * realPoly m (fun j => f (n+j)) z :=
  poly_append n m (fun j => (f j:ℂ)) z

theorem down_succ (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    down (m+1) f z = down m f z + realPoly m f z := sum_range_succ _ _

theorem up_succ (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    up (m+1) f z = up m f z + (m+1:ℂ) * (f m * z^m) := by
  rw [up,up,down_succ,Nat.cast_succ,realPoly,poly_succ,realPoly]
  ring

theorem rect_diff (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    hankelSq m f z = ∑ i ∈ range m, (realPoly (m+i) f z - realPoly i f z) := by
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm m i,real_append,add_sub_cancel_left,realPoly,poly,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

theorem down_double (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    down (m+m) f z = 2 * down m f z + hankelSq m f z := by
  rw [rect_diff,sum_sub_distrib,down,down,sum_range_add]
  ring

theorem up_double (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    up (m+m) f z = 2 * (z^m * up m (fun j => f (m+j)) z) + hankelSq m f z := by
  have q : hankelSq m f z = m * realPoly m f z +
      z^m * down m (fun j => f (m+j)) z - down m f z := by
    rw [rect_diff,sum_sub_distrib,down,down]
    simp only [real_append m,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  rw [up,up,down_double,real_append,Nat.cast_add,q]
  ring
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! First moment budgets for the two complementary triangles. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}


theorem radial_norm (p : 0 < N) (a : OnRadius (phase N i) z) : ‖z‖ ≤ 1 := by
  obtain ⟨s,x,y,rfl|rfl⟩ := a
  · rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg x,phase_norm p,mul_one]
  rwa [Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_of_nonneg x,phase_norm p,mul_one]

omit [FiniteDimensional ℝ E] in
theorem coeff_unit (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (u : ‖z‖ ≤ 1) (i : ℕ) : ‖(powerCoeff T x y i : ℂ) * z^i‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_real,powerCoeff]
  refine (mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) u)).trans ?_
  refine (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) r).trans ?_)
  exact ((T^i).le_opNorm y).trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_small q i)).trans s)

omit [FiniteDimensional ℝ E] in
theorem coeff_poly (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (u : ‖z‖ ≤ 1) (i : ℕ) : ‖realPoly i (powerCoeff T x y) z‖ ≤ i := by
  unfold realPoly poly
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := range i) fun j _ => coeff_unit q r s u j

def SweepBound (N m : ℕ) (z₀ : ℕ → ℂ) (f : ℕ → ℝ) (C : ℝ) :=
  (∑ k ∈ range N, ‖down m f (z₀ k)‖ ≤ C*m) ∧
  (∑ k ∈ range N, ‖up m f (z₀ k)‖ ≤ C*m)

theorem SweepBound.mono {f : ℕ → ℝ} (p : SweepBound N m z₀ f ε) (a : ε ≤ η) : SweepBound N m z₀ f η :=
  ⟨p.1.trans (mul_le_mul_of_nonneg_right a (by positivity)),
    p.2.trans (mul_le_mul_of_nonneg_right a (by positivity))⟩

theorem step_bound {f g : ℕ → ℂ} {c : ℝ} (a : ∑ k ∈ range N, ‖f k‖ ≤ ε)
    (b : ∀ k ∈ range N, ‖g k‖ ≤ c) :
    ∑ k ∈ range N, ‖f k + g k‖ ≤ ε + N*c := by
  refine (sum_le_sum fun k _ => norm_add_le (f k) (g k)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add a (by simpa using sum_le_sum b)
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Odd rows and doubling operations each cost one quadratic budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}


omit [FiniteDimensional ℝ E] in
theorem SweepBound.next (a : SweepBound N m z₀ (powerCoeff T x y) ε) (p : 0 ≤ ε) (c : (N:ℝ) ≤ η)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    SweepBound N (m+1) z₀ (powerCoeff T x y) (ε+η) := by
  have b (k : ℕ) (hk : k ∈ range N) := radial_norm ((Nat.zero_le _).trans_lt (mem_range.mp hk)) (w k hk)
  have d : ε*m + N*((m:ℝ)+1) ≤ (ε+η)*((m:ℝ)+1) := by
    linarith only [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (m:ℝ)+1),p]
  constructor
  · simp only [down_succ,Nat.cast_succ]
    refine (step_bound a.1 ?_).trans d
    intro k hk
    exact (coeff_poly q r s (b k hk) m).trans (le_add_of_nonneg_right zero_le_one)
  simp only [up_succ,Nat.cast_succ]
  refine (step_bound a.2 ?_).trans d
  intro k hk
  rw [norm_mul,show ‖(m+1:ℂ)‖ = (m:ℝ)+1 by
    norm_cast]
  exact mul_le_of_le_one_right (by positivity) (coeff_unit q r s (b k hk) m)

theorem double_cost {f g c : ℕ → ℂ}
    (a : ∑ k ∈ range N, ‖f k‖ ≤ ε*m) (b : ∑ k ∈ range N, ‖g k‖ ≤ η*m)
    (p : 0 ≤ η) (s : ∀ k ∈ range N, ‖c k‖ ≤ 1) :
    ∑ k ∈ range N, ‖2 * (c k * f k) + g k‖ ≤ (ε+η)*((m+m:ℕ):ℝ) := by
  have t (k : ℕ) (hk : k ∈ range N) :
      ‖2 * (c k * f k) + g k‖ ≤ 2 * ‖f k‖ + ‖g k‖ := by
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (s k hk)) (by norm_num)
  refine (sum_le_sum t).trans ?_
  rw [sum_add_distrib,← mul_sum,Nat.cast_add]
  linarith only [a,b,mul_nonneg p (Nat.cast_nonneg (α := ℝ) m)]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Doubling the complementary triangles and interpolating odd lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}


theorem sweep_both (a : n ≤ N) (l : N ≤ 2^h) (b : n ≤ 2^d)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    SweepBound N n z₀ (powerCoeff T x y) ((2*(d:ℝ)+1) * (((h:ℝ)+1)^2 * N)) := by
  let c := ((h:ℝ)+1)^2 * N
  have p : (N:ℝ) ≤ c := le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by simp))
  have u : 0 ≤ c := (Nat.cast_nonneg N).trans p
  have zero : SweepBound N 0 z₀ (powerCoeff T x y) 0 := by simp [SweepBound,down,up]
  induction d generalizing n y with
  | zero =>
    rw [pow_zero] at b
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · exact zero.mono (by positivity)
    simpa using zero.next (by norm_num) p q r s w
  | succ d ih =>
    let m := n / 2
    have am : m ≤ N := by omega
    have bm : m ≤ 2^d := by rw [pow_succ] at b; omega
    have h₁ := (ih am bm s (by simp [SweepBound,down,up])).1
    have s' : ‖(T^m) y‖ ≤ 1 :=
      ((T^m).le_opNorm y).trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_small q m)).trans s)
    have h₂ := (ih am bm s' (by simp [SweepBound,down,up])).2
    have e : (fun j => powerCoeff T x y (m+j)) = powerCoeff T x ((T^m) y) := by
      funext j
      rw [powerCoeff,add_comm m j,pow_add]
      rfl
    have v : ∑ k ∈ range N, ‖hankelSq m (powerCoeff T x y) (z₀ k)‖ ≤ c*m := by
      exact (coeff_rect am (am.trans l) q r s w).trans_eq (by unfold c;ring)
    have even : SweepBound N (m+m) z₀ (powerCoeff T x y) ((2*(d:ℝ)+1)*c+c) := by
      constructor
      · simp only [down_double]
        simpa using double_cost (c := fun _ => 1) h₁ v u (by simp)
      simp only [up_double,e]
      refine double_cost h₂ v u (fun k hk => ?_)
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (radial_norm ((Nat.zero_le _).trans_lt (mem_range.mp hk)) (w k hk))
    rcases (show n=m+m ∨ n=m+m+1 by omega) with hx|hx
    · rw [hx]
      exact even.mono (by rw [Nat.cast_succ];linarith only [u])
    rw [hx]
    exact (even.next (by positivity) p q r s w).mono (by rw [Nat.cast_succ];exact le_of_eq (by ring))
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! First moment of the radial Fourier sums of an arbitrary contraction coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}


def firstRate (h N : ℕ) : ℝ := 4*((h:ℝ)+1)^3*N

theorem coeff_rate (l : N ≤ 2^h)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖realPoly N (powerCoeff T x y) (z₀ k)‖ ≤ firstRate h N := by
  by_cases p : N = 0
  · simp [p,firstRate]
  obtain ⟨D,U⟩ := sweep_both le_rfl l l q r s w
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  rw [mul_sum]
  have A (k : ℕ) : (N:ℝ)*‖realPoly N (powerCoeff T x y) (z₀ k)‖ ≤
      ‖down N (powerCoeff T x y) (z₀ k)‖ + ‖up N (powerCoeff T x y) (z₀ k)‖ := by
    refine le_trans ?_ (norm_add_le _ _)
    rw [up,add_sub_cancel,norm_mul,Complex.norm_natCast]
  refine (sum_le_sum fun k _ => A k).trans ?_
  rw [sum_add_distrib]
  unfold firstRate
  linarith only [D,U,show 0 ≤ ((h:ℝ)+1)^2*(N:ℝ)^2 by positivity]

omit [FiniteDimensional ℝ E] in
theorem bilinear_norm (e : 0 ≤ ε)
    (q : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ⟪x,M y⟫ ≤ ε) : ‖M‖ ≤ ε := by
  refine opNorm_le_of_unit_norm e (fun y hy => ?_)
  by_cases a : ‖M y‖ = 0
  · exact a.le.trans e
  have r : ‖‖M y‖⁻¹ • M y‖ ≤ 1 := by simp [norm_smul,inv_mul_cancel₀ a]
  have h := q _ _ r hy.le
  rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
    inv_mul_cancel₀ a,one_mul] at h
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Real operator duality for a sum of complex polynomials. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}


variable {u : ℕ → ℂ}

theorem unit_choice (z : ℂ) : ∃ t : ℂ, ‖t‖ ≤ 1 ∧ (t*z).re = ‖z‖ := by
  by_cases p : z = 0
  · exact ⟨0,by simp,by simp [p]⟩
  have b := norm_ne_zero_iff.mpr p
  refine ⟨conj z / ‖z‖,?_,?_⟩
  · simp [div_self b]
  rw [div_mul_eq_mul_div,mul_comm (conj z),multiply_conj,← Complex.ofReal_div,
    Complex.ofReal_re,sq,mul_div_cancel_right₀ _ b]

def dualOp (T : E →L[ℝ] E) (N : ℕ) (u z₀ : ℕ → ℂ) :=
  ∑ k ∈ range N, ∑ i ∈ range N, (u k * (z₀ k)^i).re • T^i

theorem dual_eq (f : ℕ → ℝ) (N : ℕ) (u z₀ : ℕ → ℂ) :
    ∑ k ∈ range N, (u k * realPoly N f (z₀ k)).re =
      ∑ k ∈ range N, ∑ i ∈ range N, (u k * (z₀ k)^i).re * f i := by
  simp only [realPoly,poly,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [mul_comm (↑(f i):ℂ),← mul_assoc,Complex.mul_re]
  simp

theorem dual_norm (l : N ≤ 2^h) (q : ‖T‖ ≤ 1) (s : ∀ k, ‖u k‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ‖dualOp T N u z₀‖ ≤ firstRate h N := by
  refine bilinear_norm (by unfold firstRate; positivity) ?_
  intro x y a b
  refine le_trans ?_ (coeff_rate l q a b w)
  have d : ⟪x,dualOp T N u z₀ y⟫ =
      ∑ k ∈ range N, (u k * realPoly N (powerCoeff T x y) (z₀ k)).re := by
    rw [dual_eq]
    simp only [dualOp,sum_apply,smul_apply,
      inner_sum,real_inner_smul_right,powerCoeff]
  rw [d]
  refine sum_le_sum fun k _ => (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (s k)
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The radial first moment for any trace-class error tested against powers of a contraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}


omit [FiniteDimensional ℝ E] in
theorem thin_dual (p : Thin A ε) (v : 0 < η) (m : ‖M‖ ≤ η) :
    tau (M*A) ≤ η*ε := by
  have r : ‖η⁻¹ • M‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ v,mul_one]
    exact m
  have a := (le_abs_self _).trans (p _ r)
  rwa [smul_mul_assoc,map_smul,smul_eq_mul,inv_mul_le_iff₀ v] at a

def traceSeq (T A : E →L[ℝ] E) (i : ℕ) := tau (T^i*A)

theorem trace_rate (l : N ≤ 2^h) (q : ‖T‖ ≤ 1) (p : Thin A ε)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖realPoly N (traceSeq T A) (z₀ k)‖ ≤ firstRate h N * ε := by
  by_cases n : N = 0
  · simp [n,firstRate]
  choose u s r using fun k => unit_choice (realPoly N (traceSeq T A) (z₀ k))
  refine le_trans ?_ (thin_dual p (by unfold firstRate; positivity) (dual_norm l q s w))
  refine le_of_eq ?_
  simp_rw [← r]
  rw [dual_eq]
  simp only [dualOp,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,traceSeq]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! To ensure goodness on every radius it suffices to bound every independent choice of a point on each one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem choose_arc (F : ℂ → ℝ) (e : ℝ) (w : ℂ) :
    ∃ z, OnRadius w z ∧ (F z ≤ e → ∀ v, OnRadius w v → F v ≤ e) := by
  by_cases a : ∀ v, OnRadius w v → F v ≤ e
  · exact ⟨w,⟨1,zero_le_one,le_rfl,Or.inl (by simp)⟩,fun _ => a⟩
  push Not at a
  obtain ⟨z,p,q⟩ := a
  exact ⟨z,p,fun t => False.elim ((not_le.mpr q) t)⟩

theorem chosen_bound (F : ℂ → ℝ) (p : ∀ z, 0 ≤ F z)
    (v : ∀ z₀ : ℕ → ℂ, (∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) →
      ∑ k ∈ range N, F (z₀ k) ≤ ε) (m : ℕ) :
    Charge N (ε/tol*(1/2)^m) (fun z => F z ≤ tol*2^m) := by
  choose z a b using fun k => choose_arc F (tol*2^m) (phase N k)
  have q := tol_pos
  refine ⟨fun k => F (z k)/tol*(1/2)^m,?_,?_⟩
  · rw [← sum_mul,← sum_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (v z (fun k _ => a k)) q.le) (by positivity)
  intro k _
  refine ⟨mul_nonneg (div_nonneg (p _) q.le) (by positivity),fun t => b k ?_⟩
  dsimp only at t
  rwa [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,
    div_le_iff₀ q,mul_comm _ tol] at t
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Bounds for simultaneous tests on all radii from power sequences with small trace differences. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

def arcDebit (h N : ℕ) (ε : ℝ) := firstRate h N * (2*ε) / tol

def progression (F : ℕ → E →L[ℝ] E) :=
  ∃ S T : E →L[ℝ] E, ‖S‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ ∀ i, F i = S * T^i

omit [FiniteDimensional ℝ E] in
theorem pure_power (q : ‖T‖ ≤ 1) : progression (fun i => T^i) :=
  ⟨1,T,opNorm_le_bound _ zero_le_one (fun x => by simp),q,by simp⟩

omit [FiniteDimensional ℝ E] in
theorem alt_power_series (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) : progression (altWord X Y) :=
  ⟨Y,X*Y,y,mul_small x y,fun _ => rfl⟩

theorem arc_cost {f g : ℕ → ℝ} {F : ℕ → E →L[ℝ] E}
    (l : N ≤ 2^h) (p : progression F) (t : Thin M (2*ε))
    (a : ∀ i, f i-g i = tau (M*F i)) (m : ℕ) :
    Charge N (arcDebit h N ε*(1/2)^m)
      (fun z => ‖realPoly N f z-realPoly N g z‖ ≤ tol*2^m) := by
  obtain ⟨S,T,r,q,b⟩ := p
  have e : (fun i => f i-g i) = traceSeq T (M*S) := by
    funext i
    rw [a,b,← mul_assoc,tau_comm]
    rfl
  apply chosen_bound (fun z => ‖realPoly N f z-realPoly N g z‖) (fun _ => norm_nonneg _)
  intro z₀ w
  simp only [← realPoly_sub,e]
  exact trace_rate l q (t.right r) w
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Simultaneous good-phase hypotheses for all screened terms in one order of the letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

def regular (N : ℕ) (P J K X Y : E →L[ℝ] E) (z : ℂ) : Prop :=
  ∀ l : Fin 4,
    (fixedTests z N P (units4 J K l) (fun i => (Y*X)^i) ∧
     fixedTests z N P (units4 J K l) (altWord X Y)) ∧
    ∀ w : Fin 4,
      (∀ m ≤ N, variedTests z N P (units4 J K l) (units4 J K w) X (altWord X Y) m) ∧
      (∀ m ≤ N, variedTests z N P (units4 J K l) (units4 J K w) X (fun i => (X*Y)^i) m)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
