/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeriesReserve
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Polynomials on two independent complex matrix variables. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N d e J : ℕ}

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev Cells (N : ℕ) := (Fin N × Fin N) ⊕ (Fin N × Fin N)

def inputs (V W : Mat N) : Cells N → ℂ :=
  Sum.elim (fun a => V a.1 a.2) (fun a => W a.1 a.2)

def Scalar (d : ℕ) (f : Mat N → Mat N → ℂ) :=
  ∃ P : MvPolynomial (Cells N) ℂ,
    P.totalDegree ≤ d ∧ ∀ V W, eval (inputs V W) P = f V W

variable {f g : Mat N → Mat N → ℂ}

theorem scalar_const (N d : ℕ) (c : ℂ) : Scalar d (fun _ _ : Mat N => c) :=
  ⟨C c, by rw [totalDegree_C];omega, fun _ _ => eval_C c⟩

theorem Scalar.raise (a : Scalar d f) (h : d ≤ e) : Scalar e f := by
  obtain ⟨P,l,v⟩ := a
  exact ⟨P,l.trans h,v⟩

theorem Scalar.add (a : Scalar d f) (b : Scalar d g) :
    Scalar d (fun V W => f V W + g V W) := by
  obtain ⟨P,l,v⟩ := a
  obtain ⟨Q,m,u⟩ := b
  exact ⟨P+Q,(totalDegree_add P Q).trans (max_le l m),fun V W => by rw [map_add,v,u]⟩

theorem Scalar.mul (a : Scalar d f) (b : Scalar e g) :
    Scalar (d+e) (fun V W => f V W * g V W) := by
  obtain ⟨P,l,v⟩ := a
  obtain ⟨Q,m,u⟩ := b
  exact ⟨P*Q,(totalDegree_mul P Q).trans (Nat.add_le_add l m),fun V W => by rw [map_mul,v,u]⟩

theorem Scalar.scale (a : Scalar d f) (c : ℂ) :
    Scalar d (fun V W => c * f V W) :=
  ((scalar_const N 0 c).mul a).raise (by omega)

theorem Scalar.sub (a : Scalar d f) (b : Scalar d g) :
    Scalar d (fun V W => f V W - g V W) := by
  simpa only [neg_mul,one_mul,sub_eq_add_neg] using a.add (b.scale (-1))

theorem scalar_sum {ι : Type} (s : Finset ι) {F : ι → Mat N → Mat N → ℂ}
    (a : ∀ i ∈ s, Scalar d (F i)) : Scalar d (fun V W => ∑ i ∈ s, F i V W) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact scalar_const _ _ _
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (a i (mem_insert_self _ _)).add (ih fun j hj => a j (mem_insert_of_mem hj))

end Growth.ScalarGrid.Compression

end

/-! Degree estimates for products, powers and traces of matrices with polynomial entries. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N d e J : ℕ}

def Block (d : ℕ) (f : Mat N → Mat N → Mat N) :=
  ∀ i j, Scalar d (fun V W => f V W i j)

def tr (N : ℕ) : Mat N →+ ℂ := Matrix.traceAddMonoidHom (Fin N) ℂ

variable {f g : Mat N → Mat N → Mat N}

theorem block_const (d : ℕ) (c : Mat N) : Block d (fun _ _ : Mat N => c) :=
  fun i j => scalar_const N d (c i j)

theorem block_left (N : ℕ) : Block 1 (fun V _ : Mat N => V) := by
  intro i j
  exact ⟨X (Sum.inl (i,j)),by rw [totalDegree_X],fun _ _ => eval_X _⟩

theorem block_right (N : ℕ) : Block 1 (fun _ W : Mat N => W) := by
  intro i j
  exact ⟨X (Sum.inr (i,j)),by rw [totalDegree_X],fun _ _ => eval_X _⟩

theorem Block.raise (a : Block d f) (h : d ≤ e) : Block e f :=
  fun i j => (a i j).raise h

theorem Block.sub (a : Block d f) (b : Block d g) :
    Block d (fun V W => f V W - g V W) := fun i j => (a i j).sub (b i j)

theorem Block.mul (a : Block d f) (b : Block e g) :
    Block (d+e) (fun V W => f V W * g V W) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact scalar_sum univ (fun l _ => (a i l).mul (b l j))

theorem Block.power (a : Block d f) (n : ℕ) : Block (d*n) (fun V W => (f V W)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact block_const _ _
  | succ n ih =>
    simp only [pow_succ,Nat.mul_succ]
    exact ih.mul a

theorem Block.trace (a : Block d f) : Scalar d (fun V W => tr N (f V W)) := by
  change Scalar d (fun V W => ∑ i, f V W i i)
  exact scalar_sum univ (fun j _ => a j j)

theorem block_sum {ι : Type} (s : Finset ι) {F : ι → Mat N → Mat N → Mat N}
    (a : ∀ i ∈ s, Block d (F i)) : Block d (fun V W => ∑ i ∈ s, F i V W) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact scalar_sum s (fun l hl => a l hl i j)

end Growth.ScalarGrid.Compression

end

/-! Each inverse index contributes at most two to the ordinary degree. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N d e J : ℕ}

variable {f g : Mat N → Mat N → ℕ → Mat N}

def Graded (J d : ℕ) (f : Mat N → Mat N → ℕ → Mat N) :=
  ∀ n ≤ J, Block (d+2*n) (fun V W => f V W n)

theorem block_pin {F : Mat N → Mat N → Mat N} (a : Block d F) (J : ℕ) :
    Graded J d (fun V W => pin 0 (F V W)) := by
  intro n _
  by_cases e : 0 = n
  · simp only [pin,ite_eq_left e]
    exact a.raise (by omega)
  simp only [pin,ite_eq_right e]
  exact block_const _ _

theorem block_inverse (N J : ℕ) : Graded (N := N) J 1 inverseTerms := by
  intro n _
  have z := (block_const 2 (1 : Mat N)).sub ((block_left N).mul (block_right N))
  exact (block_right N).mul (z.power n)

theorem Graded.mul (a : Graded J d f) (b : Graded J e g) :
    Graded J (d+e) (fun V W => convolution J (f V W) (g V W)) := by
  intro n _
  unfold convolution
  apply block_sum
  intro i hi
  apply block_sum
  intro j hj
  by_cases m : i+j=n
  · simp only [pin,ite_eq_left m]
    exact ((a i (Nat.lt_succ_iff.mp (mem_range.mp hi))).mul
      (b j (Nat.lt_succ_iff.mp (mem_range.mp hj)))).raise (by omega)
  simp only [pin,ite_eq_right m]
  exact block_const _ _

theorem Graded.power (a : Graded J d f) (m : ℕ) :
    Graded J (d*m) (fun V W => seriesPow J (f V W) m) := by
  induction m with
  | zero =>
    simp only [seriesPow,Nat.mul_zero]
    exact block_pin (block_const _ _) _
  | succ m ih =>
    simp only [seriesPow,Nat.mul_succ]
    exact ih.mul a

theorem entry_degree (N J : ℕ) (s : Slot) :
    Graded J (charge s) (fun V W : Mat N => entry J V W s) := by
  have e := ((block_pin (block_left N) J).power s.1).mul ((block_inverse N J).power s.2)
  simpa only [one_mul,charge,entry] using e

end Growth.ScalarGrid.Compression

end

/-! A polynomial in the entries of the two matrices, valid also at singular inputs. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N d e J : ℕ}

variable {f g : Mat N → Mat N → ℕ → ℂ}

def Bounded (J d : ℕ) (f : Mat N → Mat N → ℕ → ℂ) :=
  ∀ n ≤ J, Scalar (d+2*n) (fun V W => f V W n)

theorem Bounded.mul (a : Bounded J d f) (b : Bounded J e g) :
    Bounded J (d+e) (fun V W => convolution J (f V W) (g V W)) := by
  intro n _
  unfold convolution
  apply scalar_sum
  intro i hi
  apply scalar_sum
  intro j hj
  by_cases m : i+j=n
  · simp only [pin,ite_eq_left m]
    exact ((a i (Nat.lt_succ_iff.mp (mem_range.mp hi))).mul
      (b j (Nat.lt_succ_iff.mp (mem_range.mp hj)))).raise (by omega)
  simp only [pin,ite_eq_right m]
  exact scalar_const _ _ _

theorem trace_degree (N J : ℕ) (s : Slot) :
    Bounded J (charge s) (fun V W : Mat N => fun n => tr N (entry J V W s n)) :=
  fun n hn => (entry_degree N J s n hn).trace

theorem expression_degree (N J : ℕ) (f : Expression) :
    Bounded J f.degree (fun V W => coefficients J (tr N) V W f) := by
  induction f with
  | one =>
    intro n _
    rw [Expression.degree]
    simp only [coefficients]
    exact scalar_const _ _ _
  | add f g a b =>
    intro n hn
    simp only [coefficients,Pi.add_apply,Expression.degree]
    exact ((a n hn).raise (by omega)).add ((b n hn).raise (by omega))
  | scale c f a =>
    intro n hn
    simp only [coefficients,Expression.degree]
    exact (a n hn).scale c
  | attach s f a =>
    simp only [coefficients,Expression.degree]
    exact a.mul (trace_degree N J s)

theorem approximation_polynomial (N J : ℕ) (f : Expression) :
    ∃ P : MvPolynomial (Cells N) ℂ, P.totalDegree ≤ f.degree + 2*J ∧
      ∀ V W : Mat N, eval (inputs V W) P = approximate J (tr N) V W f := by
  change Scalar (f.degree + 2*J) (fun V W => approximate J (tr N) V W f)
  unfold approximate take
  apply scalar_sum
  intro i hi
  have h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact (expression_degree N J f i h).raise (by omega)

end Growth.ScalarGrid.Compression

end

/-! Bounds on complex traces in the Euclidean operator norm. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N d e J : ℕ}

theorem entry_le (V : Mat N) (i j : Fin N) : ‖V i j‖ ≤ ‖V‖ := by
  have t := Matrix.l2_opNorm_mulVec V (PiLp.single 2 j (1:ℂ))
  rw [PiLp.ofLp_single,Matrix.mulVec_single_one,PiLp.norm_single,norm_one,mul_one] at t
  exact (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin N) ℂ).symm (V.col j)) i).trans t

theorem tr_le (V : Mat N) : ‖tr N V‖ ≤ (N:ℝ)*‖V‖ := by
  change ‖∑ i, V i i‖ ≤ _
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (g := fun _ => ‖V‖) (fun i _ => entry_le V i i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

open Growth.ScalarGrid.Traces (powerSum term)

def Spectrum (V Y : Mat N) (z : Fin N → ℂ) : Prop :=
  ∀ s : Slot, tr N (V^s.1 * Y^s.2) = powerSum s z

theorem Spectrum.one (N : ℕ) : Spectrum (1 : Mat N) 1 1 := by
  intro s
  simp [tr,Matrix.trace_one,powerSum,term]

theorem Spectrum.eval {V Y : Mat N} {z : Fin N → ℂ} (h : Spectrum V Y z) (f : Expression) :
    evaluate (tr N) V Y f = f.eval z := by
  induction f with
  | one => rfl
  | add f g a b => rw [evaluate,Expression.eval,a,b]
  | scale c f a => rw [evaluate,Expression.eval,a]
  | attach s f a => rw [evaluate,Expression.eval,a,h]

theorem identity (np : 0 < N) (J : ℕ) (f : Expression) :
    approximate J (tr N) 1 1 f = f.eval (1 : Fin N → ℂ) := by
  let : NeZero N := ⟨np.ne'⟩
  have u : (1:ℝ) ≤ N := by exact_mod_cast np
  have e : ‖(1 : Mat N)‖ ≤ 1 := norm_one.le
  exact (exact_bound J f u e e (mul_one _) (mul_one _) tr_le).symm.trans ((Spectrum.one N).eval f)

end Growth.ScalarGrid.Compression

end
