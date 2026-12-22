/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDiscParseval
public import PowerGap.IntervalPilotPairedErrors
public import PowerGap.PilotPrelude

/-! Any majorant for all prefix sums at a phase is valid on the full radial segment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem poly_succ (n : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    poly (n+1) f z = poly n f z + f n*z^n := sum_range_succ _ _

theorem poly_append (n m : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    poly (n+m) f z = poly n f z + z^n * poly m (fun j => f (n+j)) z := by
  unfold poly
  rw [sum_range_add,mul_sum]
  refine congrArg (_+·) (sum_congr rfl fun i _ => ?_)
  rw [pow_add]
  ring

theorem abel_aux (a : 0 ≤ s) (b : s ≤ 1) {f : ℕ → ℂ}
    (u : ∀ i ≤ n, ‖poly i f z‖ ≤ ε) :
    ‖poly n f (s*z) - (s:ℂ)^n*poly n f z‖ ≤ (1-s^n)*ε := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    have d : 0 ≤ s^n-s^(n+1) := sub_nonneg.mpr (pow_le_pow_of_le_one a b (by omega))
    rw [show poly (n+1) f (s*z) - (s:ℂ)^(n+1)*poly (n+1) f z =
        (poly n f (s*z) - (s:ℂ)^n*poly n f z) +
          (↑(s^n-s^(n+1):ℝ):ℂ)*poly (n+1) f z by
      rw [poly_succ,poly_succ,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_pow,mul_pow]
      ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg d]
    exact (add_le_add (ih fun k hk => u k (by omega))
      (mul_le_mul_of_nonneg_left (u _ le_rfl) d)).trans_eq (by ring)

theorem abel (a : 0 ≤ s) (b : s ≤ 1) {f : ℕ → ℂ}
    (u : ∀ i ≤ n, ‖poly i f z‖ ≤ ε) : ‖poly n f (s*z)‖ ≤ ε := by
  refine (norm_le_norm_sub_add _ ((s:ℂ)^n*poly n f z)).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg a]
  exact (add_le_add (abel_aux a b u)
    (mul_le_mul_of_nonneg_left (u _ le_rfl) (by positivity))).trans_eq (by ring)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Joining two families of maximal partial sums incurs a controlled quadratic cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def joined (H A B C : ℝ) := ((H+1)/H)*(A+B) + (H+1)*C

theorem joined_left {H A B C : ℝ} (p : 0 < H) (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C) :
    A ≤ joined H A B C := by
  have g := (one_le_div p).mpr (show H ≤ H+1 by linarith)
  exact ((le_add_of_nonneg_right b).trans (le_mul_of_one_le_left (add_nonneg a b) g)).trans
    (le_add_of_nonneg_right (by positivity))

theorem joined_right {H A B x y : ℝ} (p : 0 < H) (a : 0 ≤ A) (b : y^2 ≤ B) :
    (x+y)^2 ≤ joined H A B (x^2) := by
  have q : (x+y)^2 ≤ (H+1)/H * (0+y^2) + (H+1)*x^2 := by
    field_simp
    linarith only [sq_nonneg (H*x-y)]
  exact q.trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity)) _)

theorem joined_sum {H x y : ℝ} {A B C : ℕ → ℝ} (p : 0 < H)
    (a : ∑ k ∈ range N, A k ≤ H^2 * x)
    (b : ∑ k ∈ range N, B k ≤ H^2 * y)
    (c : ∑ k ∈ range N, C k ≤ x) (d : 0 ≤ y) :
    ∑ k ∈ range N, joined H (A k) (B k) (C k) ≤ (H+1)^2 * (x+y) := by
  simp only [joined,sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity))
    (mul_le_mul_of_nonneg_left (c.trans (le_add_of_nonneg_right d)) (by positivity))).trans_eq ?_
  field_simp

def Maximal (N n : ℕ) (f : ℕ → ℂ) (A : ℕ → ℝ) :=
  ∀ k ∈ range N, ∀ i ≤ n, ‖poly i f (phase N k)‖^2 ≤ A k

variable {A B : ℕ → ℝ} {f : ℕ → ℂ}

theorem Maximal.join {H : ℝ} (p : 0 < H) (a : Maximal N n f A)
    (b : Maximal N m (fun j => f (n+j)) B) :
    Maximal N (n+m) f (fun k => joined H (A k) (B k) (‖poly n f (phase N k)‖^2)) := by
  intro k hk i hi
  have ap := (sq_nonneg _).trans (a k hk 0 (Nat.zero_le n))
  by_cases l : i ≤ n
  · exact (a k hk i l).trans (joined_left p ap
      ((sq_nonneg _).trans (b k hk 0 (Nat.zero_le m))) (sq_nonneg _))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge l)
  rw [poly_append]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul,norm_pow,phase_norm ((Nat.zero_le k).trans_lt (mem_range.mp hk)),one_pow,one_mul]
  exact joined_right p ap (b k hk j (by omega))

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The Rademacher–Menshov estimate for arbitrary coefficient energies, with an explicit weight for every phase. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem maximal_energy (a : n ≤ N) (l : n ≤ 2^h) {f : ℕ → ℂ} :
    ∃ A : ℕ → ℝ, Maximal N n f A ∧
      ∑ k ∈ range N, A k ≤ ((h:ℝ)+1)^2*((N:ℝ)*∑ j ∈ range n, ‖f j‖^2) := by
  induction h generalizing f n with
  | zero =>
    refine ⟨fun k => ‖poly n f (phase N k)‖^2,?_,?_⟩
    · intro k _ i hi
      rw [pow_zero] at l
      rcases (show i=0 ∨ i=n by omega) with rfl|rfl
      · simp [poly]
      exact le_rfl
    simpa using (parseval a f).le
  | succ h ih =>
    let u := min n (2^h)
    let v := n-u
    have un : u ≤ n := min_le_left _ _
    have uv : u+v=n := by omega
    have len : v ≤ 2^h := by unfold v u; rw [pow_succ] at l; omega
    obtain ⟨A,r,d⟩ := ih (f := f) (un.trans a) (min_le_right _ _)
    obtain ⟨B,s,e⟩ := ih (f := fun i => f (u+i)) (by omega) len
    have p : 0 < (h:ℝ)+1 := by positivity
    refine ⟨_,uv ▸ (Maximal.join p r s),?_⟩
    refine (joined_sum p d e ((parseval (un.trans a) f).le) (by positivity)).trans_eq ?_
    rw [← uv,sum_range_add,Nat.cast_succ]
    ring

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Maximal cost may be used at a phase and its conjugate for a real coefficient sequence. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def realPoly (n : ℕ) (f : ℕ → ℝ) (z : ℂ) := poly n (fun j => (f j : ℂ)) z

theorem realPoly_conj (n : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    realPoly n f (conj z) = conj (realPoly n f z) := by
  simp only [realPoly,poly,map_sum,map_mul,map_pow,Complex.conj_ofReal]

def OnRadius (u z : ℂ) := ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (z=s*u ∨ z=conj (s*u))

theorem OnRadius.conjugate (v : OnRadius z w) : OnRadius z (conj w) := by
  obtain ⟨s,a,b,rfl|rfl⟩ := v
  · exact ⟨s,a,b,Or.inr rfl⟩
  rw [starRingEnd_apply,starRingEnd_apply,star_star]
  exact ⟨s,a,b,Or.inl rfl⟩

theorem radial_energy (a : n ≤ N) (l : n ≤ 2^h) (f : ℕ → ℝ) :
    ∃ A : ℕ → ℝ, (∑ k ∈ range N, A k ≤ ((h:ℝ)+1)^2*((N:ℝ)*∑ i ∈ range n, (f i)^2)) ∧
      ∀ k ∈ range N, 0 ≤ A k ∧ ∀ z, OnRadius (phase N k) z → ‖realPoly n f z‖^2 ≤ A k := by
  obtain ⟨A,c,a⟩ := maximal_energy a l (f := fun i => (f i:ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at a
  refine ⟨A,a,fun k hk => ?_⟩
  have p := (sq_nonneg _).trans (c k hk 0 (Nat.zero_le n))
  refine ⟨p,fun z w => ?_⟩
  obtain ⟨s,x,y,hz⟩ := w
  have u := abel x y (n := n) (ε := √(A k)) (z := phase N k)
    (f := fun i => (f i:ℂ)) (fun i hi => Real.le_sqrt_of_sq_le (c k hk i hi))
  have d : ‖realPoly n f (s*phase N k)‖^2 ≤ A k :=
    (pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq (Real.sq_sqrt p)
  rcases hz with rfl|rfl
  · exact d
  rw [realPoly_conj,Complex.norm_conj]
  exact d
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Additive upper bounds on the total weight of exceptional phases permit simultaneous estimates on an entire radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def Charge (N : ℕ) (c : ℝ) (P : ℂ → Prop) :=
  ∃ A : ℕ → ℝ, (∑ k ∈ range N, A k ≤ c) ∧
    ∀ k ∈ range N, 0 ≤ A k ∧ (A k ≤ 1 → ∀ z, OnRadius (phase N k) z → P z)

variable {P Q : ℂ → Prop} {c a : ℝ}

theorem Charge.mono (p : Charge N c P) (h : c ≤ a) (v : ∀ z, P z → Q z) : Charge N a Q := by
  obtain ⟨A,b,u⟩ := p
  exact ⟨A,b.trans h,fun k hk => ⟨(u k hk).1,fun w z r => v z ((u k hk).2 w z r)⟩⟩

theorem Charge.and (p : Charge N c P) (q : Charge N a Q) :
    Charge N (c+a) (fun z => P z ∧ Q z) := by
  obtain ⟨A,b,u⟩ := p
  obtain ⟨B,d,v⟩ := q
  refine ⟨fun k => A k+B k,by rw [sum_add_distrib];exact add_le_add b d,fun k hk => ?_⟩
  obtain ⟨x,r⟩ := u k hk
  obtain ⟨y,s⟩ := v k hk
  exact ⟨add_nonneg x y,fun w z h =>
    ⟨r ((le_add_of_nonneg_right y).trans w) z h,s ((le_add_of_nonneg_left x).trans w) z h⟩⟩

theorem sum_charge {ι : Type} (s : Finset ι) {f : ι → ℝ} {R : ι → ℂ → Prop}
    (p : ∀ i, Charge N (f i) (R i)) :
    Charge N (∑ i ∈ s, f i) (fun z => ∀ i ∈ s, R i z) := by
  unfold Charge at p
  choose A b u using p
  refine ⟨fun k => ∑ i ∈ s, A i k,?_,?_⟩
  · rw [sum_comm]
    exact sum_le_sum fun i _ => b i
  intro k hk
  have pos (i : ι) (_ : i ∈ s) := (u i k hk).1
  refine ⟨sum_nonneg pos,fun w z hz i hi => ?_⟩
  exact (u i k hk).2 ((single_le_sum pos hi).trans w) z hz

theorem four_charge {R : Fin 4 → ℂ → Prop} (p : ∀ i, Charge N c (R i)) :
    Charge N (4*c) (fun z => ∀ i, R i z) := by
  simpa using sum_charge univ (f := fun _ => c) p

theorem row_charge {R : ℕ → ℂ → Prop} (u : 0 ≤ c)
    (p : ∀ i, Charge N (c*(1/2)^i) (R i)) (d : ℕ) :
    Charge N (2*c) (fun z => ∀ i ≤ d, R i z) := by
  refine (sum_charge (range (d+1)) p).mono ?_ (fun z v i hi => v i (mem_range.mpr (by omega)))
  rw [← mul_sum,mul_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ u
  rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ) - 1 < 0)]
  linarith only [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) (d+1)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The basic tolerance and the difference of two Fourier sums. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def tol : ℝ := 1/100000000

theorem tol_pos : 0 < tol := by norm_num [tol]

theorem realPoly_sub (N : ℕ) (f g : ℕ → ℝ) (z : ℂ) :
    realPoly N (fun i => f i-g i) z = realPoly N f z - realPoly N g z := by
  simp only [realPoly,poly,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control each coordinate of a product of traced matrices before perturbing its scalar factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
set_option exponentiation.threshold 1200000

variable {U : Rot E} {m L : ℕ}

theorem unit_entry (s : ScalarList J K) (c : Commute J M) (j : Fin 4) :
    |tau (adjoint (units4 J K j)*M)| ≤ ‖ctau J M‖ := by
  obtain ⟨h,w⟩ := missing_terms s c.eq
  fin_cases j
  · change |tau (adjoint 1*M)| ≤ _
    rw [adj_id,one_mul]
    exact Complex.abs_re_le_norm (ctau J M)
  · exact Complex.abs_im_le_norm (ctau J M)
  · change |tau (adjoint K*M)| ≤ _
    rw [h,abs_zero]
    exact norm_nonneg _
  change |tau (adjoint (J*K)*M)| ≤ _
  rw [w,abs_zero]
  exact norm_nonneg _

theorem unit_raw (s : ScalarList J K) (c : Commute J M) (j : Fin 4) :
    |tau (units4 J K j*M)| ≤ ‖ctau J M‖ := by
  have a := unit_entry s c j
  by_cases h : j = 0
  · subst j
    simpa only [units4,Matrix.cons_val_zero,adj_id] using a
  rwa [unit_skew s j h,neg_mul,map_neg,abs_neg] at a

theorem unit_action (s : ScalarList J K) {i : Fin 4} (lo : i = 0 ∨ i = 1)
    (M : E →L[ℝ] E) :
    ‖ctau J (adjoint (units4 J K i)*M)‖ ≤ ‖ctau J M‖ := by
  rcases lo with rfl|rfl
  · simp [units4,adj_id]
  change ‖ctau J (adjoint J*M)‖ ≤ _
  rw [scalar_skew (scalar_cases s).1,neg_mul]
  rcases (scalar_cases s).1 with hj|hj
  · simp [hj,ctau_zero]
  have neg : ctau J (-(J*M)) = -ctau J (J*M) := by
    apply Complex.ext <;> simp [ctau]
  rw [neg,norm_neg,ctau_imaginary hj,norm_mul,Complex.norm_I,one_mul]

theorem comm_unit (s : ScalarList J K) {i : Fin 4} (lo : i = 0 ∨ i = 1) :
    Commute J (adjoint (units4 J K i)) := by
  rcases lo with rfl|rfl
  · simp [units4,adj_id]
  change Commute J (adjoint J)
  rw [scalar_skew (scalar_cases s).1]
  exact (Commute.refl _).neg_right

theorem mixed_entry (s : ScalarList J K) (c : Commute J B) (e : Commute J D)
    {i : Fin 4} (lo : i = 0 ∨ i = 1) (j : Fin 4) :
    |tau (adjoint (units4 J K i)*B*units4 J K j*D)| ≤ ‖ctau J (B*D)‖ := by
  let T := adjoint (units4 J K i)*B
  have b : Commute J T := (comm_unit s lo).mul_right c
  have h := unit_raw s (e.mul_right b) j
  rw [← ctau_cycle b.eq (scalar_skew (scalar_cases s).1)] at h
  change |tau (T*units4 J K j*D)| ≤ _
  rw [mul_assoc T (units4 J K j),tau_comm T, mul_assoc (units4 J K j)]
  unfold T at h
  rw [mul_assoc (adjoint _) B D] at h
  exact h.trans (unit_action s lo _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Keep the projection inside both traces when taking the weighted derivative. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
set_option exponentiation.threshold 1500000

variable {U : Rot E} {m L : ℕ}

def screen (P : E →L[ℝ] E) (R : Fin 4 → E →L[ℝ] E) := fun j => P*R j

omit [FiniteDimensional ℝ E] in
theorem screen_bound (p : ‖P‖ ≤ 1) (r : ∀ i, ‖R i‖ ≤ 1) (i : Fin 4) :
    ‖screen P R i‖ ≤ 1 := mul_small p (r i)

theorem screened_diff [Nontrivial E] (p : ‖P‖ ≤ 1) (r : ∀ i, ‖R i‖ ≤ 1)
    (y : ‖B‖ ≤ 1) (m : ‖X‖ ≤ 1) (d : ‖Y‖ ≤ 1) (k : ℕ) :
    |fullDiff b R P B X Y k - loopSum (screen P R) B X Y k| ≤
      (k+1:ℝ)*(8*(2*(4*0*(dR E)⁻¹)+(dR E)⁻¹)) := by
  have h : Shield ⊥ (screen P R) 1 (4*0*(dR E)⁻¹) := by
    refine ⟨?_,?_,?_⟩
    · exact (norm_one (α := E →L[ℝ] E)).le
    · intro x hx i
      change x = 0 at hx
      simp [hx]
    · intro D _
      simp
  simpa only [fullDiff,localDiff,tiltGen,screen,one_mul] using
    fullDiff_bound b (screen_bound p r) h y m d k

variable [Nontrivial E] {c : ℝ}

theorem shielded_rule (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1)
    (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) (i j : I) :
    ∃ g : Rot E → ℝ, (∀ U, |g U| ≤ (k+1:ℝ)*(k+2)*16*(dR E)⁻¹ *
        |tau (B*crossGen (b i) (b j)*altWord X (spun Z U) k)|) ∧
      |law.mean (fun U => g U + loopSum (screen P (units4 J K)) B X (spun Z U) k *
        localDiff (units4 J K) P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ (tower t 20570)⁻¹ := by
  have c := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have r := cross_thin (b.orthonormal.1 i) (b.orthonormal.1 j)
  have h := p.tangent s (cross_skew _ _) c
  obtain ⟨v,u,w⟩ := h.loop_weight (k := k) big dim x z y (screen_bound p.bound (units4_bound s))
    (inv_nonneg.mpr (dR_nonneg E)) (tiltGen_thin (units4_bound s) p.bound r) (by omega)
  refine ⟨fun U => v U * tau (B*crossGen (b i) (b j)*altWord X (spun Z U) k),?_,?_⟩
  · intro U
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (w U) (abs_nonneg _)
  exact (u.mul (h.trace big dim x z (mul_small y c) k) big).mean big a
    (h.admissible _) (by omega)

theorem shielded_collected (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 0 < c) (fit : c^2 ≤ dR E) :
    |law.mean (fun U => loopSum (screen P (units4 J K)) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E*(tower t 20570)⁻¹ + 8*(dR E)⁻¹*((k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E/c)) := by
  choose g h e using shielded_rule b big dim a s p x z y small
  refine collect_double b law _ g e ?_
  intro U
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j U).trans ?_
  simp only [← mul_sum]
  have dp := dR_pos (E := E)
  exact mul_le_mul_of_nonneg_left (skew_mass b cp fit y (alt_small x (spun_small z U) k))
    (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An error in either trace is multiplied by the other trace. Keep that factor for the moment recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
set_option exponentiation.threshold 1200000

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A pair of single-trace factors. Only the second one depends on the row index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Rectangles of scalar products have bounded radial first moments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The first moment of a square Hankel sum for a matrix coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Splitting the sum of prefixes and its complementary sum into two half-scale sums and a Hankel rectangle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! First moment budgets for the two complementary triangles. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end
