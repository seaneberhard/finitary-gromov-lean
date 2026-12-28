/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeriesCoordinates
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! An ordinary matrix polynomial at all dimensions, conditional only on the input bounds. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N d e J : ℕ}

open Growth.ScalarGrid.Perturb (Inputs Fits)
open Growth.ScalarGrid.Traces (trace_selector)

variable {k A L : ℕ} {ε : ℝ}

def bound (N k L : ℕ) :=
  (Real.exp (8300*(↑(k*L):ℝ)) * (k+1).factorial) * (N:ℝ)^(k+1) * 2^(264978*(k*L))

def smallValue (N k L J : ℕ) (p δ : ℝ) :=
  Real.exp (140789*(↑(k*L):ℝ)) * (4*p)^(J+1) + bound N k L * (2*δ)^(J+1)

theorem finite_polynomial (v : Inputs N k A L J ε) (h : k+1 ≤ N) :
    ∃ P : MvPolynomial (Cells N) ℂ, P.totalDegree ≤ 264978*(k*L)+2*J ∧
      eval (inputs 1 1) P = 1 ∧
      (∀ V W : Mat N, ‖V‖ ≤ 1 → ‖W‖ ≤ 1 → ‖1-V*W‖ ≤ 1 →
        ‖eval (inputs V W) P‖ ≤ 2^J * bound N k L) ∧
      ∀ (V W Y : Mat N) (s : ℕ) (z : Fin N → ℂ) (p δ : ℝ),
        ‖V‖ ≤ 1 → ‖W‖ ≤ 1 → Y*V = 1 → Spectrum V Y z →
        A < s → s ≤ L → 0 ≤ p → p ≤ 1/4 → Fits s z ε p →
        0 < δ → δ ≤ 1/2 → ‖1-V*W‖ ≤ δ →
        ‖eval (inputs V W) P‖ ≤ smallValue N k L J p δ := by
  have np : 0 < N := by omega
  let : NeZero N := ⟨np.ne'⟩
  have u : (1:ℝ) ≤ N := by exact_mod_cast np
  obtain ⟨f,one,fc,d,c,sm⟩ := trace_selector v h
  obtain ⟨P,de,ev⟩ := approximation_polynomial N J f
  have price : estimate N f ≤ bound N k L := by
    apply (estimate_mono u f fc d).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity))
      (by positivity)
  refine ⟨P,de.trans (Nat.add_le_add_right d _),?_,?_,?_⟩
  · rw [ev,identity np,one]
  · intro V W a b w
    rw [ev]
    exact (general_bound J f u a b w tr_le).trans (mul_le_mul_of_nonneg_left price (by positivity))
  intro V W Y s z p δ a b iy eq free sl lo hi fit dp du q
  have e := near_bound J f u a b iy dp du q tr_le
  rw [eq.eval,norm_sub_rev] at e
  rw [ev,smallValue]
  apply le_trans (b := ‖f.eval z‖ + ‖approximate J (tr N) V W f - f.eval z‖)
  · exact (sub_le_iff_le_add'.mp (norm_sub_norm_le _ _))
  exact add_le_add (sm free sl lo hi fit).2 (e.trans
    (mul_le_mul_of_nonneg_right price (by positivity)))

end Growth.ScalarGrid.Compression

end

/-! The first column and the complementary block of a matrix. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

def Lead (V : Mat (n+1)) (a : ℂ) : Prop :=
  ∀ i, V i 0 = (1 : Mat (n+1)) i 0 * a

def cut (V : Mat (n+1)) : Mat n := V.submatrix Fin.succ Fin.succ

variable {V W : Mat (n+1)} {a b : ℂ}

theorem Lead.one (n : ℕ) : Lead (1 : Mat (n+1)) 1 := by
  intro i
  rw [mul_one]

theorem Lead.corner (x : Lead V a) : V 0 0 = a := by
  simpa using x 0

theorem Lead.below (x : Lead V a) (i : Fin n) : V i.succ 0 = 0 := by
  simpa using x i.succ

theorem Lead.column (x : Lead V a) (Y : Mat (n+1)) (i : Fin (n+1)) :
    (Y*V) i 0 = Y i 0 * a := by
  rw [Matrix.mul_apply,Fin.sum_univ_succ,x.corner]
  simp [x.below]

theorem Lead.mul (x : Lead V a) (y : Lead W b) : Lead (V*W) (a*b) := by
  intro i
  rw [y.column,x,mul_assoc]

theorem Lead.inv (x : Lead V a) (eq : W*V = 1) : Lead W a⁻¹ := by
  have e : W 0 0 * a = 1 := by rw [← x.column,eq,Matrix.one_apply_eq]
  have nn : a ≠ 0 := by intro na; simp [na] at e
  intro i
  apply mul_right_cancel₀ nn
  rw [← x.column,eq,mul_assoc,inv_mul_cancel₀ nn,mul_one]

theorem Lead.pow (x : Lead V a) (j : ℕ) : Lead (V^j) (a^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact Lead.one n
  | succ j h => rw [pow_succ,pow_succ]; exact h.mul x

theorem cut_one (n : ℕ) : cut (1 : Mat (n+1)) = 1 := by
  ext i j
  simp [cut,Matrix.one_apply]

theorem Lead.cut_mul (x : Lead V a) (Y : Mat (n+1)) : cut (V*Y) = cut V * cut Y := by
  ext i j
  change (V*Y) i.succ j.succ = _
  rw [Matrix.mul_apply,Fin.sum_univ_succ,x.below,zero_mul,zero_add]
  rfl

theorem Lead.cut_pow (x : Lead V a) (j : ℕ) : cut (V^j) = cut V ^ j := by
  induction j with
  | zero => rw [pow_zero,pow_zero,cut_one]
  | succ j h => rw [pow_succ',pow_succ',x.cut_mul,h]

theorem Lead.split (x : Lead V a) : tr (n+1) V = a + tr n (cut V) := by
  change ∑ i, V i i = _
  rw [Fin.sum_univ_succ,x.corner]
  rfl

end Growth.ScalarGrid.Compression

end

/-! The complementary block is an operator norm contraction. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

def raise (x : Vec n) : Vec (n+1) := WithLp.toLp 2 (Fin.cons 0 x.ofLp)

theorem norm_raise (x : Vec n) : ‖raise x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  simp [raise]

theorem cut_vector (V : Mat (n+1)) (x : Vec n) (i : Fin n) :
    V.mulVec (raise x).ofLp i.succ = (cut V).mulVec x.ofLp i := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  simp [raise,cut,Matrix.mulVec,dotProduct]

theorem cut_le (V : Mat (n+1)) : ‖cut V‖ ≤ ‖V‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg V) ?_
  intro x
  have h := Matrix.l2_opNorm_mulVec V (raise x)
  rw [norm_raise] at h
  apply le_trans _ h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ
      (n := n)]
  refine le_add_of_nonneg_of_le (sq_nonneg _) (le_of_eq ?_)
  change (∑ i, ‖(cut V).mulVec x.ofLp i‖^2) =
    ∑ i : Fin n, ‖V.mulVec (raise x).ofLp i.succ‖^2
  simp_rw [cut_vector]

end Growth.ScalarGrid.Compression

end

/-! Unitary changes of coordinates and taking off a scalar matrix. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

def turn (U V : Mat n) := star U * V * U

variable {U : Mat n}

theorem turn_one (h : U ∈ unitary (Mat n)) : turn U 1 = 1 := by
  rw [turn,mul_one,h.1]

theorem turn_mul (h : U ∈ unitary (Mat n)) (V W : Mat n) :
    turn U (V*W) = turn U V * turn U W := by
  simp only [turn,mul_assoc]
  rw [← mul_assoc U (star U),h.2,one_mul]

theorem turn_pow (h : U ∈ unitary (Mat n)) (V : Mat n) (s : ℕ) :
    turn U (V^s) = turn U V ^ s := by
  induction s with
  | zero => rw [pow_zero,pow_zero,turn_one h]
  | succ s e => rw [pow_succ,pow_succ,turn_mul h,e]

theorem turn_le (h : U ∈ unitary (Mat n)) (V : Mat n) : ‖turn U V‖ ≤ ‖V‖ := by
  by_cases hn : n = 0
  · subst n
    exact (congrArg norm (Subsingleton.elim _ _)).le
  have : NeZero n := ⟨hn⟩
  have r := CStarRing.norm_of_mem_unitary h
  apply (norm_mul_le _ _).trans
  rw [r,mul_one]
  apply (norm_mul_le _ _).trans
  rw [norm_star,r,one_mul]

theorem tr_turn (h : U ∈ unitary (Mat n)) (V : Mat n) : tr n (turn U V) = tr n V := by
  change Matrix.trace (star U * V * U) = Matrix.trace V
  rw [Matrix.trace_mul_comm,← mul_assoc,h.2,one_mul]

theorem turn_scalar (h : U ∈ unitary (Mat n)) (V : Mat n) (a : ℂ) :
    turn U (V - a • (1 : Mat n)) = turn U V - a • (1 : Mat n) := by
  simp only [turn,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,h.1]

theorem cut_scalar (V : Mat (n+1)) (a : ℂ) :
    cut (V - a • (1 : Mat (n+1))) = cut V - a • (1 : Mat n) := by
  rw [← cut_one n]
  rfl

end Growth.ScalarGrid.Compression

end

/-! Choosing a unit eigenvector as the first column of a unitary. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

theorem first_eigenvector (V : Mat (n+1)) :
    ∃ (a : ℂ) (x : Vec (n+1)), ‖x‖ = 1 ∧ V.mulVec x.ofLp = a • x.ofLp := by
  let f : Module.End ℂ (Vec (n+1)) := Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin (n+1)) (n := Fin (n+1)) V
  obtain ⟨a,h⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x,hx⟩ := h.exists_hasEigenvector
  let c : ℂ := (↑‖x‖)⁻¹
  refine ⟨a,c • x,norm_smul_inv_norm hx.2,?_⟩
  have hv : V.mulVec x.ofLp = a • x.ofLp := congrArg (WithLp.ofLp) hx.apply_eq_smul
  change V.mulVec (c • x.ofLp) = a • c • x.ofLp
  rw [Matrix.mulVec_smul,hv,smul_comm]

theorem first_unitary {x : Vec (n+1)} (hx : ‖x‖ = 1) :
    ∃ U : Mat (n+1), U ∈ unitary (Mat (n+1)) ∧ U.col 0 = x.ofLp := by
  let w : Fin (n+1) → Vec (n+1) := fun _ => x
  let s := ({0} : Set (Fin (n+1)))
  have ho : Orthonormal ℂ (s.domRestrict w) := by
    refine ⟨fun _ => hx,?_⟩
    intro i j ne
    exact False.elim (ne (Subtype.ext ((show i.val = 0 from i.property).trans
      (show j.val = 0 from j.property).symm)))
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ)) ho
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℂ
  refine ⟨e.toBasis.toMatrix b,e.toMatrix_orthonormalBasis_mem_unitary b,?_⟩
  funext i
  rw [Matrix.col_apply,Module.Basis.toMatrix_apply,hb 0 (Set.mem_singleton 0),
    OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]

theorem first_lead (V : Mat (n+1)) :
    ∃ (a : ℂ) (U : Mat (n+1)), U ∈ unitary (Mat (n+1)) ∧ Lead (turn U V) a := by
  obtain ⟨a,x,hx,he⟩ := first_eigenvector V
  obtain ⟨U,hU,hu⟩ := first_unitary hx
  rw [← hu] at he
  refine ⟨a,U,hU,?_⟩
  have e : (star U).mulVec (V.mulVec (U.col 0)) =
      a • (star U * U).col 0 := by
    rw [he,Matrix.mulVec_smul]
    rfl
  rw [Matrix.mulVec_mulVec,hU.1] at e
  intro i
  rw [mul_comm]
  exact congrFun e i

end Growth.ScalarGrid.Compression

end
