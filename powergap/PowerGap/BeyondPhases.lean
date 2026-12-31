/- Growth project. A signed estimate for almost involutions in real dimension.
   Apache-2.0.

   For frames v i with D = card d, write M for the matrix of scalar products
   of the columns of v i and v j. A pair passes 'second' when the trace of M
   has modulus at most D/4 and its power sums at exponents t and t+2 differ
   by at most 1/8 through t < D. Under this condition for all pairs outside a
   small-correlation bound, trace_moment controls all even trace moments.
   The more general order_two takes an arbitrary positive semidefinite matrix.
   These are separate finite estimates. No group growth conclusion is asserted.
-/
module
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public noncomputable section
namespace Growth.Signed
open Finset Matrix
open scoped RealInnerProductSpace Matrix
set_option maxHeartbeats 520000
variable {ι : Type*} [Fintype ι]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def pointPower (T : Matrix ι ι ℝ) (m : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => T i j ^ m

omit [Fintype ι] in
theorem power_psd (T : Matrix ι ι ℝ) (h : T.PosSemidef) (m : ℕ) :
    (pointPower T m).PosSemidef := by
  induction m with
  | zero =>
    convert Matrix.posSemidef_gram ℝ (fun _ : ι => (1 : ℝ)) using 1
    ext i j
    simp [pointPower]
  | succ m ih =>
    convert ih.hadamard h using 1
    ext i j
    simp [pointPower, pow_succ]

theorem full_sum {T : Matrix ι ι ℝ} (h : T.PosSemidef) :
    0 ≤ ∑ i, ∑ j, T i j := by
  simpa [dotProduct, Matrix.mulVec] using h.dotProduct_mulVec_nonneg (fun _ => 1)

theorem signed_sum (K G : Matrix ι ι ℝ) (k : K.PosSemidef) (g : G.PosSemidef) :
    (∑ i, ∑ j, G i j) ≤ ∑ i, ∑ j, (1 + K i j) * G i j := by
  have a := full_sum (k.hadamard g)
  simp only [hadamard_apply] at a
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  exact le_add_of_nonneg_right a

/-- K is the excess above the constant kernel. -/
theorem moment_mask (K G : Matrix ι ι ℝ) (k : K.PosSemidef) (g : G.PosSemidef)
    (m : ℕ) (D ε : ℝ) (D0 : 0 ≤ D) (ε0 : 0 ≤ ε)
    (bound : ∀ i j, 1 + K i j ≤ D)
    (diag : ∀ i, |G i i| ≤ 1)
    (pair : ∀ i j, i ≠ j → |G i j| ≤ ε ∨ 1 + K i j ≤ 0) :
    (∑ i, ∑ j, G i j ^ (2*m)) ≤ (Fintype.card ι : ℝ)*D +
        Fintype.card ι * (Fintype.card ι * (D * ε ^ (2*m))) := by
  classical
  refine (signed_sum K (pointPower G (2*m)) k (power_psd G g _)).trans ?_
  have term (i j : ι) : (1 + K i j) * pointPower G (2*m) i j ≤
      (if i = j then D else 0) + D * ε ^ (2*m) := by
    change (1 + K i j) * G i j ^ (2*m) ≤ _
    have n : 0 ≤ G i j ^ (2*m) := by rw [pow_mul]; positivity
    have e : G i j ^ (2*m) = |G i j| ^ (2*m) := by rw [pow_mul, pow_mul, sq_abs]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      refine le_trans (mul_le_mul_of_nonneg_right (bound _ _) n) ?_
      rw [e]
      have u := pow_le_pow_left₀ (abs_nonneg _) (diag i) (2*m)
      rw [one_pow] at u
      exact le_trans (mul_le_of_le_one_right D0 u) (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right h, zero_add]
    rcases pair i j h with lo|hi
    · refine le_trans (mul_le_mul_of_nonneg_right (bound _ _) n) ?_
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) lo _) D0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hi n) (by positivity)
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j) ?_
  simp [Finset.sum_add_distrib]

omit [Fintype ι] in
theorem minor_psd [FiniteDimensional ℝ E] {m : ℕ} (x : ι → Fin m → E) :
    (Matrix.of fun i j => (Matrix.of fun a b => ⟪x i b, x j a⟫).det).PosSemidef := by
  convert Matrix.posSemidef_gram ℝ (fun i => exteriorPower.ιMulti ℝ m (x i)) using 1
  ext i j
  simp [exteriorPower.inner_ιMulti_ιMulti]

omit [Fintype ι] in
theorem exterior_psd [FiniteDimensional ℝ E] {m : ℕ} {J : Type*} (s : Finset J)
    (x : J → ι → Fin m → E) :
    (∑ a ∈ s, Matrix.of fun i j =>
      (Matrix.of fun b c => ⟪x a i c, x a j b⟫).det).PosSemidef :=
  Matrix.posSemidef_sum s fun a _ => minor_psd (x a)


def up (c : ℕ → ℝ) (i : ℕ) : ℝ := (i+1:ℝ) * c (i+1)

def down (D : ℕ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => ((D:ℝ) - i)* c i

def energy (D : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (D+1), (up c i + down D c i)^2

def crossTerm (D : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (D+1), 2 * up c i * down D c i

def mass (D : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (D+1), (c i)^2

theorem left_total (D : ℕ) (c : ℕ → ℝ) (last : c (D+1) = 0) :
    ∑ i ∈ range (D+1), (up c i)^2 = ∑ i ∈ range (D+1), ((i:ℝ)*c i)^2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i : ℕ => ((i:ℝ)*c i)^2)]
  simp [up, last]

theorem right_total (D : ℕ) (c : ℕ → ℝ) :
    ∑ i ∈ range (D+1), (down D c i)^2 =
      ∑ i ∈ range (D+1), (((D:ℝ)-i)*c i)^2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i : ℕ => (((D:ℝ)-i)*c i)^2)]
  simp [down]

theorem square_split (D : ℕ) (c : ℕ → ℝ) (last : c (D+1) = 0) :
    (D:ℝ)^2/2 * mass D c + crossTerm D c ≤ energy D c := by
  have e : energy D c =
      (∑ i ∈ range (D+1), (up c i)^2) +
      (∑ i ∈ range (D+1), (down D c i)^2) + crossTerm D c := by
    unfold energy crossTerm
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [e, left_total D c last, right_total D c]
  apply add_le_add_left
  rw [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [sq_nonneg (((D:ℝ)-2*i)*c i)]

theorem second_sign (D : ℕ) (c : ℕ → ℝ) (big : 2 ≤ D)
    (first : c 0 = 1) (last : c (D+1) = 0)
    (h : energy D c ≤ (D:ℝ)^2/4 * mass D c) :
    1 + crossTerm D c ≤ 0 := by
  have m : 1 ≤ mass D c := by
    rw [mass, Finset.sum_range_succ', first]
    have hn : 0 ≤ ∑ i ∈ range D, (c (i+1))^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have b : 2 ≤ (D:ℝ) := by exact_mod_cast big
  have g : 1 ≤ (D:ℝ)^2/4 := by nlinarith
  have u := mul_le_mul g m (by norm_num) (by positivity)
  linarith only [square_split D c last,h,u]

def upM (c : ℕ → Matrix ι ι ℝ) (i : ℕ) := (i+1:ℝ) • c (i+1)

def downM (D : ℕ) (c : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 0
  | i+1 => ((D:ℝ)-i) • c i

def excess (D : ℕ) (c : ℕ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ i ∈ range (D+1), (2:ℝ) • (upM c i ⊙ downM D c i)

omit [Fintype ι] in
theorem excess_apply (D : ℕ) (c : ℕ → Matrix ι ι ℝ) (x y : ι) :
    excess D c x y = crossTerm D (fun i => c i x y) := by
  rw [excess, Matrix.sum_apply, crossTerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i <;> simp [upM,downM,up,down,mul_assoc]; ring

omit [Fintype ι] in
theorem excess_psd (D : ℕ) (c : ℕ → Matrix ι ι ℝ)
    (ps : ∀ i, (c i).PosSemidef) : (excess D c).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun i hi => ?_
  have h : (upM c i).PosSemidef := (ps _).smul (by positivity : 0 ≤ (i+1:ℝ))
  have p : (downM D c i).PosSemidef := by
    cases i with
    | zero => exact PosSemidef.zero
    | succ j =>
      have le : j ≤ D := by have := mem_range.mp hi; omega
      exact (ps _).smul (sub_nonneg.mpr (by exact_mod_cast le : (j:ℝ) ≤ D))
  exact (h.hadamard p).smul (by norm_num : (0:ℝ) ≤ 2)


/-- Use the ordinary unnormalized power sums, so p 0 = D. -/
def Newton (D : ℕ) (c p : ℕ → ℝ) : Prop :=
  ∀ i ≤ D, up c i =
    ∑ j ∈ range (i+1), c j * ((-1:ℝ)^(i-j) * p (i-j+1))

def errTerm (c p : ℕ → ℝ) (i j : ℕ) : ℝ :=
  c j * ((-1:ℝ)^(i-j) * (p (i-j+1)-p (i-j-1)))

theorem companion (D : ℕ) (c p : ℕ → ℝ) (h : Newton D c p) (zero : p 0 = D)
    (i : ℕ) (hi : i ≤ D) :
    (∑ j ∈ range i, c j * ((-1:ℝ)^(i-j) * p (i-j-1))) = -down D c i := by
  cases i with
  | zero => simp [down]
  | succ i =>
    rw [sum_range_succ]
    have k : (∑ j ∈ range i, c j * ((-1:ℝ)^(i+1-j) * p (i+1-j-1))) =
        (i:ℝ) * c i := by
      cases i with
      | zero => simp
      | succ l =>
        have w := h l (by omega)
        rw [up] at w
        rw [Nat.cast_succ, w]
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        rw [show l+1+1-j-1 = l-j+1 by omega, show l+1+1-j = l-j+2 by omega,
            pow_add, show (-1:ℝ)^2 = 1 by norm_num, mul_one]
    rw [k, show i+1-i = 1 by omega, show 1-1 = (0:ℕ) by rfl, zero, down]
    ring

theorem recurrence (D : ℕ) (c p : ℕ → ℝ) (h : Newton D c p) (zero : p 0 = D)
    (i : ℕ) (hi : i ≤ D) :
    up c i + down D c i = c i * p 1 + ∑ j ∈ range i, errTerm c p i j := by
  have u := companion D c p h zero i hi
  rw [h i hi, sum_range_succ]
  simp only [errTerm, mul_sub, sum_sub_distrib, u, Nat.sub_self, zero_add,
             pow_zero, one_mul]
  ring

theorem mass_floor (D : ℕ) (c : ℕ → ℝ) (i : ℕ) (hi : i ≤ D) :
    ∑ j ∈ range i, c j ^ 2 ≤ mass D c := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : i ≤ D+1))
    (fun _ _ _ => sq_nonneg _)

theorem err_square (D : ℕ) (c p : ℕ → ℝ)
    (close : ∀ t < D, |p (t+2) - p t| ≤ 1 / 8)
    (i : ℕ) (hi : i ≤ D) :
    (∑ j ∈ range i, errTerm c p i j)^2 ≤ mass D c * (D/64) := by
  let f (j : ℕ) := (-1:ℝ)^(i-j) * (p (i-j+1)-p (i-j-1))
  have small (j : ℕ) (hj : j ∈ range i) : (f j)^2 ≤ 1/64 := by
    have := mem_range.mp hj
    have a := close (i-j-1) (by omega)
    rw [show i-j-1+2 = i-j+1 by omega] at a
    have b : |f j| ≤ 1/8 := by simpa [f, abs_mul] using a
    have u := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at u
    norm_num at u ⊢
    exact u
  have v : (∑ j ∈ range i, (f j)^2) ≤ (D:ℝ)/64 := by
    refine (sum_le_sum small).trans ?_
    have : (i:ℝ) ≤ D := by exact_mod_cast hi
    simp
    linarith
  refine (sum_mul_sq_le_sq_mul_sq (range i) c f).trans ?_
  exact mul_le_mul (mass_floor D c i hi) v (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem from_power_sums (D : ℕ) (c p : ℕ → ℝ) (big : 2 ≤ D)
    (first : c 0 = 1) (last : c (D+1) = 0) (newton : Newton D c p)
    (zero : p 0 = D) (trace : |p 1| ≤ D/4)
    (close : ∀ t < D, |p (t+2) - p t| ≤ 1/8) :
    1 + crossTerm D c ≤ 0 := by
  have point (i : ℕ) (hi : i ∈ range (D+1)) :
      (up c i + down D c i)^2 ≤
       (D:ℝ)^2/8 * (c i)^2 + mass D c * (D/32) := by
    have l : i ≤ D := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [recurrence D c p newton zero i l]
    have u := pow_le_pow_left₀ (abs_nonneg _) trace 2
    rw [sq_abs] at u
    have v := mul_le_mul_of_nonneg_left u (sq_nonneg (c i))
    linarith only [v,err_square D c p close i l,
      sq_nonneg (c i * p 1 - ∑ j ∈ range i, errTerm c p i j)]
  apply second_sign D c big first last
  refine (Finset.sum_le_sum point).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
  have a : (2:ℝ) ≤ D := by exact_mod_cast big
  have b : 0 ≤ mass D c := sum_nonneg (fun _ _ => sq_nonneg _)
  have u := mul_le_mul_of_nonneg_right (show (D:ℝ)+1 ≤ 4*D by linarith)
      (show 0 ≤ (D:ℝ) * mass D c by positivity)
  rw [Nat.cast_succ]
  unfold mass at *
  linarith only [u]


section Determinants
open Polynomial
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem jacobi (B : Matrix d d ℝ[X]) :
    derivative B.det = Matrix.trace (B.adjugate * B.map (derivative (R := ℝ))) := by
  rw [det_apply', map_sum, Matrix.trace]
  simp_rw [derivative_mul, derivative_intCast, zero_mul, zero_add,
           derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  change _ = (B.adjugate *ᵥ (fun i => derivative (B i j))) j
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_erase_mul _ (fun i => B.updateCol j (fun l => derivative (B l j))
    (σ i) i) (mem_univ j), Matrix.updateCol_self]
  congr 2
  refine Finset.prod_congr rfl fun i h => ?_
  simp [(mem_erase.mp h).1]

def pencil (M : Matrix d d ℝ) : Matrix d d ℝ[X] :=
  1 + (X : ℝ[X]) • M.map C

def ec (M : Matrix d d ℝ) (k : ℕ) : ℝ := (pencil M).det.coeff k

def traceFactor (M : Matrix d d ℝ) (q : ℕ) : ℝ[X] :=
  Matrix.trace ((pencil M).adjugate * (M.map C)^q)

theorem derivative_pencil (M : Matrix d d ℝ) :
    derivative (pencil M).det = traceFactor M 1 := by
  rw [jacobi, traceFactor, pow_one]
  have h : (pencil M).map (derivative (R := ℝ)) = M.map C := by
    ext i j
    by_cases p : i = j <;> simp [pencil, p, derivative_mul]
  rw [h]

theorem factor_step (M : Matrix d d ℝ) (q : ℕ) :
    traceFactor M q + X * traceFactor M (q+1) =
      (pencil M).det * C (Matrix.trace (M^q)) := by
  have u : Matrix.trace ((M.map C)^q) = C (Matrix.trace (M^q)) := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
    simp [Matrix.trace]
  have w : (pencil M).adjugate * (M.map C)^q +
      (X:ℝ[X]) • ((pencil M).adjugate * (M.map C)^(q+1)) =
      (pencil M).det • (M.map C)^q := by
    calc
      _ = ((pencil M).adjugate * pencil M) * (M.map C)^q := by
        rw [Matrix.mul_assoc, pow_succ', show pencil M * (M.map C)^q =
             (M.map C)^q + (X:ℝ[X]) • (M.map C * (M.map C)^q) by
               rw [pencil, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]]
        rw [Matrix.mul_add, Matrix.mul_smul]
      _ = _ := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have v := congrArg Matrix.trace w
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, u] at v
  exact v

theorem factor_coeff (M : Matrix d d ℝ) (i q : ℕ) :
    (traceFactor M q).coeff i =
      ∑ j ∈ range (i+1), ec M j * ((-1:ℝ)^(i-j) * Matrix.trace (M^(i-j+q))) := by
  induction i generalizing q with
  | zero =>
    have f := congrArg (fun P : ℝ[X] => P.coeff 0) (factor_step M q)
    simpa [ec] using f
  | succ i ih =>
    have f := congrArg (fun P : ℝ[X] => P.coeff (i+1)) (factor_step M q)
    simp only [coeff_add, coeff_X_mul, coeff_mul_C, ih (q+1)] at f
    rw [sum_range_succ, Nat.sub_self, zero_add, pow_zero, one_mul]
    have e :
        (∑ j ∈ range (i+1), ec M j * ((-1:ℝ)^(i+1-j) * Matrix.trace (M^(i+1-j+q)))) =
        -(∑ j ∈ range (i+1), ec M j * ((-1:ℝ)^(i-j) * Matrix.trace (M^(i-j+(q+1))))) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [show i+1-j = i-j+1 by omega, show i-j+1+q = i-j+(q+1) by omega,
          pow_succ (-1:ℝ)]
      ring
    rw [e]
    unfold ec at *
    linarith only [f]

theorem matrix_newton (M : Matrix d d ℝ) :
    Newton (Fintype.card d) (ec M) (fun i => Matrix.trace (M^i)) := by
  intro i _
  have h := factor_coeff M i 1
  rw [← derivative_pencil, coeff_derivative, mul_comm] at h
  exact h

theorem ec_zero (M : Matrix d d ℝ) : ec M 0 = 1 := by
  rw [ec, pencil, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  simp

theorem ec_last (M : Matrix d d ℝ) :
    ec M (Fintype.card d + 1) = 0 := by
  rw [ec, pencil, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  apply sum_eq_zero
  intro s hs
  have u := (Finset.mem_powersetCard.mp hs).2
  have v := card_le_univ s
  omega

end Determinants


section Kernels
variable {d : Type*} [Fintype d] [DecidableEq d]

def relative (v : ι → d → E) (i j : ι) : Matrix d d ℝ :=
  Matrix.of fun a b => ⟪v i b, v j a⟫

def table (v : ι → d → E) (k : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ec (relative v i j) k

omit [Fintype ι] [Fintype d] in
theorem principal [FiniteDimensional ℝ E] (v : ι → d → E) (s : Finset d) (i j : ι) :
    ((relative v i j).submatrix (Subtype.val : s → d) Subtype.val).det =
    ⟪exteriorPower.ιMulti ℝ (Fintype.card s) (fun a => v i ((Fintype.equivFin s).symm a).val),
      exteriorPower.ιMulti ℝ (Fintype.card s) (fun a => v j ((Fintype.equivFin s).symm a).val)⟫ := by
  rw [exteriorPower.inner_ιMulti_ιMulti]
  exact (Matrix.det_submatrix_equiv_self (Fintype.equivFin s).symm
    ((relative v i j).submatrix (Subtype.val : s → d) Subtype.val)).symm

omit [Fintype ι] in
theorem table_psd [FiniteDimensional ℝ E] (v : ι → d → E) (k : ℕ) :
    (table v k).PosSemidef := by
  let f (s : Finset d) (i : ι) := exteriorPower.ιMulti ℝ (Fintype.card s)
      (fun a => v i ((Fintype.equivFin s).symm a).val)
  have u : table v k = ∑ s ∈ (univ : Finset d).powersetCard k, Matrix.gram ℝ (f s) := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [table, Matrix.of_apply, ec, pencil, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    exact Finset.sum_congr rfl fun s _ => principal v s i j
  rw [u]
  exact Matrix.posSemidef_sum _ fun s _ => Matrix.posSemidef_gram ℝ (f s)

omit [Fintype ι] [Fintype d] in
theorem principal_unit (v : ι → d → E) (on : ∀ i, Orthonormal ℝ (v i))
    (s : Finset d) (i : ι) :
    ((relative v i i).submatrix (Subtype.val : s → d) Subtype.val).det = 1 := by
  have u : (relative v i i).submatrix (Subtype.val : s → d) (Subtype.val : s → d) = 1 := by
    ext a b
    simp [relative, Matrix.one_apply, orthonormal_iff_ite.mp (on i), eq_comm]
  rw [u, det_one]

omit [Fintype ι] [Fintype d] in
theorem principal_bound [FiniteDimensional ℝ E] (v : ι → d → E)
    (on : ∀ i, Orthonormal ℝ (v i)) (s : Finset d) (i j : ι) :
    |((relative v i j).submatrix (Subtype.val : s → d) Subtype.val).det| ≤ 1 := by
  let f (a : ι) := exteriorPower.ιMulti ℝ (Fintype.card s)
      (fun b => v a ((Fintype.equivFin s).symm b).val)
  have u (a : ι) : ‖f a‖ = 1 := by
    have h : ⟪f a, f a⟫ = 1 := (principal v s a a).symm.trans (principal_unit v on s a)
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (f a)]
  rw [principal]
  exact (abs_real_inner_le_norm (f i) (f j)).trans (by rw [u, u, mul_one])

omit [Fintype ι] in
theorem table_bound [FiniteDimensional ℝ E] (v : ι → d → E)
    (on : ∀ i, Orthonormal ℝ (v i)) (k : ℕ) (i j : ι) :
    |table v k i j| ≤ (2:ℝ)^(Fintype.card d) := by
  simp only [table, Matrix.of_apply, ec, pencil, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun s _ => principal_bound v on s i j).trans ?_
  have h : ((Finset.univ : Finset d).powersetCard k).card ≤ 2 ^ (Fintype.card d) := by
    have q : (Finset.univ : Finset d).powersetCard k ⊆ (univ : Finset d).powerset :=
      fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    simpa using card_le_card q
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h

end Kernels


def price (D : ℕ) : ℝ :=
  1 + (D + 1:ℝ) * (2 * ((D+1:ℝ) * 2^D) * ((D+1:ℝ) * 2^D))

theorem cross_upper (D : ℕ) (c : ℕ → ℝ) (h : ∀ i, |c i| ≤ 2^D) :
    1 + crossTerm D c ≤ price D := by
  let L : ℝ := (D+1:ℝ)*2^D
  have bound (i : ℕ) (hi : i ∈ range (D+1)) :
      2 * up c i * down D c i ≤ 2 * L * L := by
    have le : i ≤ D := Nat.le_of_lt_succ (mem_range.mp hi)
    have u : |up c i| ≤ L := by
      rw [up, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i+1:ℝ))]
      exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right le 1) (h _)
        (abs_nonneg _) (by positivity)
    have v : |down D c i| ≤ L := by
      cases i with
      | zero => simp [down, L]; positivity
      | succ j =>
        have a : (j:ℝ) ≤ D := by exact_mod_cast (by omega : j ≤ D)
        rw [down, abs_mul, abs_of_nonneg (sub_nonneg.mpr a)]
        exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) j]) (h _)
          (abs_nonneg _) (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num)) v (abs_nonneg _)
      (by unfold L; positivity)
  unfold price crossTerm
  apply add_le_add_right
  refine (sum_le_sum bound).trans ?_
  simp [L]

def second {d : Type*} [Fintype d] [DecidableEq d] (M : Matrix d d ℝ) : Prop :=
    |Matrix.trace M| ≤ Fintype.card d / (4:ℝ) ∧
    ∀ t < Fintype.card d, |Matrix.trace (M^(t+2)) - Matrix.trace (M^t)| ≤ 1/8

theorem second_nonpos {d : Type*} [Fintype d] [DecidableEq d]
    (big : 2 ≤ Fintype.card d) (M : Matrix d d ℝ) (h : second M) :
    1 + crossTerm (Fintype.card d) (ec M) ≤ 0 := by
  refine from_power_sums _ _ _ big (ec_zero M) (ec_last M) (matrix_newton M) ?_ ?_ h.2
  · simp
  · simpa using h.1

/-- All off-diagonal exceptions are removed by a test on powers of the
relative matrices. The Gram matrix tested need not be the trace kernel. -/
theorem order_two {d : Type*} [Fintype d] [DecidableEq d] [FiniteDimensional ℝ E]
    (v : ι → d → E) (on : ∀ i, Orthonormal ℝ (v i)) (big : 2 ≤ Fintype.card d)
    (G : Matrix ι ι ℝ) (g : G.PosSemidef) (m : ℕ) (ε : ℝ) (ε0 : 0 ≤ ε)
    (diag : ∀ i, |G i i| ≤ 1)
    (pair : ∀ i j, i ≠ j → |G i j| ≤ ε ∨ second (relative v i j)) :
    (∑ i, ∑ j, G i j ^ (2*m)) ≤ (Fintype.card ι : ℝ)*price (Fintype.card d) +
        Fintype.card ι * (Fintype.card ι * (price (Fintype.card d) * ε ^ (2*m))) := by
  refine moment_mask _ _ (excess_psd (Fintype.card d) (table v) (table_psd v)) g _ _ _
    (by unfold price; positivity) ε0 ?_ diag ?_
  · intro i j
    rw [excess_apply]
    exact cross_upper _ _ (fun k => table_bound v on k i j)
  · intro i j h
    rw [excess_apply]
    exact (pair i j h).imp_right (second_nonpos big _)


def traceGram {d : Type*} [Fintype d] (v : ι → d → E) : Matrix ι ι ℝ :=
  (Fintype.card d : ℝ)⁻¹ • (∑ a : d, Matrix.gram ℝ (fun i => v i a))

omit [Fintype ι] in
theorem traceGram_apply {d : Type*} [Fintype d] (v : ι → d → E) (i j : ι) :
    traceGram v i j = Matrix.trace (relative v i j) / (Fintype.card d:ℝ) := by
  simp [traceGram, Matrix.sum_apply, Matrix.trace, relative, div_eq_inv_mul]

omit [Fintype ι] in
theorem traceGram_psd {d : Type*} [Fintype d] (v : ι → d → E) :
    (traceGram v).PosSemidef := by
  apply Matrix.PosSemidef.smul
  · exact posSemidef_sum _ fun a _ => Matrix.posSemidef_gram ℝ (fun i => v i a)
  · positivity

omit [Fintype ι] in
theorem traceGram_orthonormal {d : Type*} [Fintype d] (v : ι → d → E)
    (on : ∀ i, Orthonormal ℝ (v i)) (big : 2 ≤ Fintype.card d) (i : ι) :
    traceGram v i i = 1 := by
  rw [traceGram_apply]
  have nz : (Fintype.card d:ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card d ≠ 0)
  classical
  simp [Matrix.trace, relative, orthonormal_iff_ite.mp (on i), nz]

theorem trace_moment {d : Type*} [Fintype d] [DecidableEq d] [FiniteDimensional ℝ E]
    (v : ι → d → E) (on : ∀ i, Orthonormal ℝ (v i)) (big : 2 ≤ Fintype.card d)
    (m : ℕ) (ε : ℝ) (ε0 : 0 ≤ ε)
    (pair : ∀ i j, i ≠ j →
      |Matrix.trace (relative v i j) / (Fintype.card d:ℝ)| ≤ ε ∨ second (relative v i j)) :
    (∑ i, ∑ j, (Matrix.trace (relative v i j) / (Fintype.card d:ℝ)) ^ (2*m)) ≤
      (Fintype.card ι : ℝ)*price (Fintype.card d) +
        Fintype.card ι * (Fintype.card ι * (price (Fintype.card d) * ε ^ (2*m))) := by
  have u := order_two v on big (traceGram v) (traceGram_psd v) m ε ε0
    (fun i => by simp [traceGram_orthonormal v on big])
    (fun i j h => by rw [traceGram_apply]; exact pair i j h)
  simpa only [traceGram_apply] using u

end Growth.Signed
end


/- Growth project. Complex square returns and high trace moments.
   Apache-2.0.

   For a family of complex orthonormal frames the relative matrix has
   entries M a b = ⟪v i a, v j b⟫. A large-trace pair may have its own
   phase in the approximate relation M^2 = ξ I. The theorem return_moment
   treats |tr M|/D, with D = card d. The more general order_two treats
   any real positive semidefinite correlation matrix, assuming second.
   These estimates concern individual powers. They do not imply a
   group growth theorem on their own.
-/

@[expose] public noncomputable section
namespace Growth.PhasePair
open Finset Matrix ComplexConjugate
open scoped ComplexOrder Matrix InnerProductSpace
set_option maxHeartbeats 640000
variable {ι : Type*} [Fintype ι]


theorem real_psd {A : Matrix ι ι ℂ} (h : A.PosSemidef) :
    (Matrix.of fun i j => (A i j).re).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold IsHermitian
    ext i j
    have a := congrArg Complex.re (h.isHermitian.apply i j)
    simpa using a
  intro x
  have q := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (fun i => (x i : ℂ)))).1
  simpa [dotProduct, Matrix.mulVec, Complex.re_sum, Complex.mul_re, Complex.mul_im] using q

omit [Fintype ι] in
theorem constant_one :
    (Matrix.of (fun (_ _ : ι) => (1:ℂ))).PosSemidef := by
  convert Matrix.posSemidef_gram ℂ (fun _ : ι => (1 : ℂ)) using 1
  ext i j
  simp

omit [Fintype ι] in
theorem prod_psd {α : Type*} (s : Finset α) (A : α → Matrix ι ι ℂ)
    (h : ∀ a, (A a).PosSemidef) :
    (Matrix.of fun i j => ∏ a ∈ s, A a i j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant_one (ι := ι))
  | @insert a s ha ih =>
    convert (h a).hadamard ih using 1
    ext i j
    simp [ha]

section Minors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {d : Type*} [Fintype d] [DecidableEq d]

def rel (x : ι → d → E) (i j : ι) : Matrix d d ℂ :=
  Matrix.of fun a b => inner ℂ (x i a) (x j b)

def tensorGram (x : ι → d → E) :
    Matrix (ι × Equiv.Perm d) (ι × Equiv.Perm d) ℂ :=
  Matrix.of fun u v => ∏ a, inner ℂ (x u.1 (u.2 a)) (x v.1 (v.2 a))

def antisym [DecidableEq ι] (d : Type*) [Fintype d] [DecidableEq d] :
    Matrix (ι × Equiv.Perm d) ι ℂ :=
  Matrix.of fun u i => if u.1 = i then (Equiv.Perm.sign u.2 : ℤ) else 0

omit [Fintype ι] [DecidableEq d] in
theorem tensor_psd (x : ι → d → E) : (tensorGram x).PosSemidef :=
  prod_psd univ
    (fun a => Matrix.gram ℂ (fun z : ι × Equiv.Perm d => x z.1 (z.2 a)))
    (fun _ => Matrix.posSemidef_gram ℂ _)

omit [Fintype ι] in
theorem perm_second (x : ι → d → E) (i j : ι) (τ : Equiv.Perm d) :
    ∑ σ : Equiv.Perm d, (Equiv.Perm.sign σ : ℤ) * tensorGram x (i,σ) (j,τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * (rel x i j).det := by
  rw [← Matrix.det_permute' τ (rel x i j), Matrix.det_apply']
  rfl

theorem perm_eval [DecidableEq ι] (x : ι → d → E) (i j : ι) :
    ((antisym (ι := ι) d)ᴴ * tensorGram x * antisym (ι := ι) d) i j =
      (Fintype.card (Equiv.Perm d) : ℂ) * (rel x i j).det := by
  have first (l : ι) (τ : Equiv.Perm d) :
      ((antisym (ι := ι) d)ᴴ * tensorGram x) i (l,τ) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * (rel x i l).det := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, ← perm_second x i l τ]
    rw [Finset.sum_eq_single i]
    · simp [antisym]
    · intro b _ h
      simp [antisym,h]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [first]
  have s (τ : Equiv.Perm d) :
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * (rel x i j).det *
       ((Equiv.Perm.sign τ : ℤ) : ℂ) = (rel x i j).det := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [Finset.sum_eq_single j]
  · simp [antisym,s]
  · intro b _ h
    simp [antisym,h]
  · simp

theorem complex_minor (x : ι → d → E) :
    (Matrix.of fun i j => (rel x i j).det).PosSemidef := by
  classical
  let n := Fintype.card (Equiv.Perm d)
  have hn : 0 < n := Fintype.card_pos
  have v : (0:ℂ) ≤ (n:ℂ)⁻¹ := by
    exact inv_nonneg.mpr (Nat.cast_nonneg n)
  have w : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  convert ((tensor_psd x).conjTranspose_mul_mul_same (antisym (ι := ι) d)).smul v using 1
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, perm_eval]
  exact (inv_mul_cancel_left₀ w (rel x i j).det).symm

end Minors


def up (c : ℕ → ℂ) (i : ℕ) : ℂ := (i+1:ℂ) * c (i+1)

def down (D : ℕ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | i+1 => ((D:ℂ) - i)* c i

def mass (D : ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range (D+1), ‖c i‖^2


def energy (D : ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range (D+1), ‖up c i + down D c i‖^2

def crossTerm (D : ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range (D+1), 2 * (up c i * conj (down D c i)).re


/-- Use the ordinary unnormalized power sums, so p 0 = D. -/
def Newton (D : ℕ) (c p : ℕ → ℂ) : Prop :=
  ∀ i ≤ D, up c i =
    ∑ j ∈ range (i+1), c j * ((-1:ℂ)^(i-j) * p (i-j+1))

def errTerm (c p : ℕ → ℂ) (i j : ℕ) : ℂ :=
  c j * ((-1:ℂ)^(i-j) * (p (i-j+1)-p (i-j-1)))

theorem companion (D : ℕ) (c p : ℕ → ℂ) (h : Newton D c p) (zero : p 0 = D)
    (i : ℕ) (hi : i ≤ D) :
    (∑ j ∈ range i, c j * ((-1:ℂ)^(i-j) * p (i-j-1))) = -down D c i := by
  cases i with
  | zero => simp [down]
  | succ i =>
    rw [sum_range_succ]
    have k : (∑ j ∈ range i, c j * ((-1:ℂ)^(i+1-j) * p (i+1-j-1))) =
        (i:ℂ) * c i := by
      cases i with
      | zero => simp
      | succ l =>
        have w := h l (by omega)
        rw [up] at w
        rw [Nat.cast_succ, w]
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        rw [show l+1+1-j-1 = l-j+1 by omega, show l+1+1-j = l-j+2 by omega,
            pow_add, show (-1:ℂ)^2 = 1 by norm_num, mul_one]
    rw [k, show i+1-i = 1 by omega, show 1-1 = (0:ℕ) by rfl, zero, down]
    ring

theorem recurrence (D : ℕ) (c p : ℕ → ℂ) (h : Newton D c p) (zero : p 0 = D)
    (i : ℕ) (hi : i ≤ D) :
    up c i + down D c i = c i * p 1 + ∑ j ∈ range i, errTerm c p i j := by
  have u := companion D c p h zero i hi
  rw [h i hi, sum_range_succ]
  simp only [errTerm, mul_sub, sum_sub_distrib, u, Nat.sub_self, zero_add,
             pow_zero, one_mul]
  ring


section Determinants
open Polynomial
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem jacobi (B : Matrix d d ℂ[X]) :
    derivative B.det = Matrix.trace (B.adjugate * B.map (derivative (R := ℂ))) := by
  rw [det_apply', map_sum, Matrix.trace]
  simp_rw [derivative_mul, derivative_intCast, zero_mul, zero_add,
           derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  change _ = (B.adjugate *ᵥ (fun i => derivative (B i j))) j
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_erase_mul _ (fun i => B.updateCol j (fun l => derivative (B l j))
    (σ i) i) (mem_univ j), Matrix.updateCol_self]
  congr 2
  refine Finset.prod_congr rfl fun i h => ?_
  simp [(mem_erase.mp h).1]

def pencil (M : Matrix d d ℂ) : Matrix d d ℂ[X] :=
  1 + (X : ℂ[X]) • M.map C

def ec (M : Matrix d d ℂ) (k : ℕ) : ℂ := (pencil M).det.coeff k

def traceFactor (M : Matrix d d ℂ) (q : ℕ) : ℂ[X] :=
  Matrix.trace ((pencil M).adjugate * (M.map C)^q)

theorem derivative_pencil (M : Matrix d d ℂ) :
    derivative (pencil M).det = traceFactor M 1 := by
  rw [jacobi, traceFactor, pow_one]
  have h : (pencil M).map (derivative (R := ℂ)) = M.map C := by
    ext i j
    by_cases p : i = j <;> simp [pencil, p, derivative_mul]
  rw [h]

theorem factor_step (M : Matrix d d ℂ) (q : ℕ) :
    traceFactor M q + X * traceFactor M (q+1) =
      (pencil M).det * C (Matrix.trace (M^q)) := by
  have u : Matrix.trace ((M.map C)^q) = C (Matrix.trace (M^q)) := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
    simp [Matrix.trace]
  have w : (pencil M).adjugate * (M.map C)^q +
      (X:ℂ[X]) • ((pencil M).adjugate * (M.map C)^(q+1)) =
      (pencil M).det • (M.map C)^q := by
    calc
      _ = ((pencil M).adjugate * pencil M) * (M.map C)^q := by
        rw [Matrix.mul_assoc, pow_succ', show pencil M * (M.map C)^q =
             (M.map C)^q + (X:ℂ[X]) • (M.map C * (M.map C)^q) by
               rw [pencil, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]]
        rw [Matrix.mul_add, Matrix.mul_smul]
      _ = _ := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have v := congrArg Matrix.trace w
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, u] at v
  exact v

theorem factor_coeff (M : Matrix d d ℂ) (i q : ℕ) :
    (traceFactor M q).coeff i =
      ∑ j ∈ range (i+1), ec M j * ((-1:ℂ)^(i-j) * Matrix.trace (M^(i-j+q))) := by
  induction i generalizing q with
  | zero =>
    have f := congrArg (fun P : ℂ[X] => P.coeff 0) (factor_step M q)
    simpa [ec] using f
  | succ i ih =>
    have f := congrArg (fun P : ℂ[X] => P.coeff (i+1)) (factor_step M q)
    simp only [coeff_add, coeff_X_mul, coeff_mul_C, ih (q+1)] at f
    rw [sum_range_succ, Nat.sub_self, zero_add, pow_zero, one_mul]
    have e :
        (∑ j ∈ range (i+1), ec M j * ((-1:ℂ)^(i+1-j) * Matrix.trace (M^(i+1-j+q)))) =
        -(∑ j ∈ range (i+1), ec M j * ((-1:ℂ)^(i-j) * Matrix.trace (M^(i-j+(q+1))))) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [show i+1-j = i-j+1 by omega, show i-j+1+q = i-j+(q+1) by omega,
          pow_succ (-1:ℂ)]
      ring
    rw [e]
    unfold ec at *
    rw [add_comm (-_ : ℂ), ← sub_eq_add_neg]
    exact eq_sub_iff_add_eq.mpr f

theorem matrix_newton (M : Matrix d d ℂ) :
    Newton (Fintype.card d) (ec M) (fun i => Matrix.trace (M^i)) := by
  intro i _
  have h := factor_coeff M i 1
  rw [← derivative_pencil, coeff_derivative, mul_comm] at h
  exact h

theorem ec_zero (M : Matrix d d ℂ) : ec M 0 = 1 := by
  rw [ec, pencil, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  simp

theorem ec_last (M : Matrix d d ℂ) :
    ec M (Fintype.card d + 1) = 0 := by
  rw [ec, pencil, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  apply sum_eq_zero
  intro s hs
  have u := (Finset.mem_powersetCard.mp hs).2
  have v := card_le_univ s
  omega

end Determinants


theorem left_total (D : ℕ) (c : ℕ → ℂ) (last : c (D+1) = 0) :
    ∑ i ∈ range (D+1), ‖up c i‖^2 =
      ∑ i ∈ range (D+1), ((i:ℝ)*‖c i‖)^2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i : ℕ => ((i:ℝ)*‖c i‖)^2)]
  have h (i : ℕ) : ‖(i+1:ℂ)‖ = (i+1:ℝ) := by
    simpa using Complex.norm_natCast (i+1)
  simp [up, last, h]

theorem right_total (D : ℕ) (c : ℕ → ℂ) :
    ∑ i ∈ range (D+1), ‖down D c i‖^2 =
      ∑ i ∈ range (D+1), (((D:ℝ)-i)*‖c i‖)^2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i : ℕ => (((D:ℝ)-i)*‖c i‖)^2)]
  simp [down, mul_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_sub]

theorem norm_sq_expand (x y : ℂ) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2 * (x * conj y).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add]

theorem square_split (D : ℕ) (c : ℕ → ℂ) (last : c (D+1) = 0) :
    (D:ℝ)^2/2 * mass D c + crossTerm D c ≤ energy D c := by
  have e : energy D c =
      (∑ i ∈ range (D+1), ‖up c i‖^2) +
      (∑ i ∈ range (D+1), ‖down D c i‖^2) + crossTerm D c := by
    simp only [energy,crossTerm,norm_sq_expand,Finset.sum_add_distrib]
  rw [e, left_total D c last, right_total D c]
  apply add_le_add_left
  rw [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [sq_nonneg (((D:ℝ)-2*i)*‖c i‖)]
theorem second_sign (D : ℕ) (c : ℕ → ℂ) (big : 2 ≤ D)
    (first : c 0 = 1) (last : c (D+1) = 0)
    (h : energy D c ≤ (D:ℝ)^2/4 * mass D c) :
    1 + crossTerm D c ≤ 0 := by
  have m : 1 ≤ mass D c := by
    rw [mass, Finset.sum_range_succ', first]
    have hn : 0 ≤ ∑ i ∈ range D, ‖c (i+1)‖^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    rw [norm_one]
    linarith
  have b : 2 ≤ (D:ℝ) := by exact_mod_cast big
  have g : 1 ≤ (D:ℝ)^2/4 := by nlinarith
  have u := mul_le_mul g m (by norm_num) (by positivity)
  linarith only [square_split D c last,h,u]



theorem mass_floor (D : ℕ) (c : ℕ → ℂ) (i : ℕ) (hi : i ≤ D) :
    ∑ j ∈ range i, ‖c j‖ ^ 2 ≤ mass D c :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega : i ≤ D+1))
    (fun _ _ _ => sq_nonneg _)

theorem err_square (D : ℕ) (c p : ℕ → ℂ)
    (close : ∀ t < D, ‖p (t+2) - p t‖ ≤ 1 / 8)
    (i : ℕ) (hi : i ≤ D) :
    ‖∑ j ∈ range i, errTerm c p i j‖^2 ≤ mass D c * (D/64) := by
  let f (j : ℕ) := (-1:ℂ)^(i-j) * (p (i-j+1)-p (i-j-1))
  have small (j : ℕ) (hj : j ∈ range i) : ‖f j‖^2 ≤ 1/64 := by
    have := mem_range.mp hj
    have a := close (i-j-1) (by omega)
    rw [show i-j-1+2 = i-j+1 by omega] at a
    have b : ‖f j‖ ≤ 1/8 := by simpa [f] using a
    have u := pow_le_pow_left₀ (norm_nonneg _) b 2
    norm_num at u ⊢
    exact u
  have v : (∑ j ∈ range i, ‖f j‖^2) ≤ (D:ℝ)/64 := by
    refine (sum_le_sum small).trans ?_
    have : (i:ℝ) ≤ D := by exact_mod_cast hi
    simp
    linarith
  have z : ‖∑ j ∈ range i, errTerm c p i j‖ ≤ ∑ j ∈ range i, ‖c j‖ * ‖f j‖ := by
    simp only [errTerm, f, ← norm_mul]
    exact norm_sum_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) z 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq (range i) (fun j => ‖c j‖) (fun j => ‖f j‖)).trans ?_
  exact mul_le_mul (mass_floor D c i hi) v (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem from_power_sums (D : ℕ) (c p : ℕ → ℂ) (big : 2 ≤ D)
    (first : c 0 = 1) (last : c (D+1) = 0) (newton : Newton D c p)
    (zero : p 0 = D) (trace : ‖p 1‖ ≤ D/4)
    (close : ∀ t < D, ‖p (t+2) - p t‖ ≤ 1/8) :
    1 + crossTerm D c ≤ 0 := by
  have point (i : ℕ) (hi : i ∈ range (D+1)) :
      ‖up c i + down D c i‖^2 ≤
       (D:ℝ)^2/8 * ‖c i‖^2 + mass D c * (D/32) := by
    have l : i ≤ D := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [recurrence D c p newton zero i l]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    rw [norm_mul]
    have u := pow_le_pow_left₀ (norm_nonneg _) trace 2
    have v := mul_le_mul_of_nonneg_left u (sq_nonneg ‖c i‖)
    linarith only [v,err_square D c p close i l,
      sq_nonneg (‖c i‖ * ‖p 1‖ - ‖∑ j ∈ range i, errTerm c p i j‖)]
  apply second_sign D c big first last
  refine (Finset.sum_le_sum point).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
  have a : (2:ℝ) ≤ D := by exact_mod_cast big
  have b : 0 ≤ mass D c := sum_nonneg (fun _ _ => sq_nonneg _)
  have u := mul_le_mul_of_nonneg_right (show (D:ℝ)+1 ≤ 4*D by linarith)
      (show 0 ≤ (D:ℝ) * mass D c by positivity)
  rw [Nat.cast_succ]
  unfold mass at *
  linarith only [u]

section Scale
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem ec_scale (M : Matrix d d ℂ) (z : ℂ) (k : ℕ) :
    ec (z • M) k = z ^ k * ec M k := by
  simp only [ec,pencil,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    submatrix_smul, Pi.smul_apply, det_smul, Fintype.card_coe, Finset.mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [(mem_powersetCard.mp hs).2]

theorem phase_cancel (z : ℂ) (hz : ‖z‖ = 1) :
    z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]
  norm_num

theorem scale_piece (M : Matrix d d ℂ) (z : ℂ) (hz : ‖z‖ = 1) (i : ℕ) :
    up (ec (z • M)) i * conj (down (Fintype.card d) (ec (z • M)) i) =
      z^2 * (up (ec M) i * conj (down (Fintype.card d) (ec M) i)) := by
  cases i with
  | zero => simp [down]
  | succ n =>
    rw [up, up, down, down, ec_scale, ec_scale]
    have t : z^n * (conj z)^n = 1 := by rw [← mul_pow, phase_cancel z hz,one_pow]
    simp only [map_mul, map_pow, show n+1+1 = n+2 by omega, pow_add z n 2]
    linear_combination
      (z^2*((n+1:ℕ)+1:ℂ)*ec M (n+2)*
        conj ((Fintype.card d:ℂ)-n)*conj (ec M n))*t

end Scale


section Exterior
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {d : Type*} [Fintype d] [DecidableEq d]

def table (v : ι → d → E) (k : ℕ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ec (rel v i j) k

theorem table_psd (v : ι → d → E) (k : ℕ) : (table v k).PosSemidef := by
  let f (s : Finset d) (i : ι) (a : s) := v i a.val
  have u : table v k = ∑ s ∈ (univ : Finset d).powersetCard k,
      Matrix.of fun i j => (rel (f s) i j).det := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [table, Matrix.of_apply, ec, pencil, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    rfl
  rw [u]
  exact Matrix.posSemidef_sum _ fun s _ => complex_minor (f s)

omit [Fintype ι] in
theorem minor_unit (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i))
    (i : ι) : (rel v i i).det = 1 := by
  have h : rel v i i = 1 := by
    apply Matrix.ext
    intro a b
    simp [rel, Matrix.one_apply, orthonormal_iff_ite.mp (on i)]
  rw [h,det_one]

omit [Fintype ι] in
theorem diagonal_bound (G : Matrix ι ι ℂ) (h : G.PosSemidef)
    (u : ∀ i, G i i = 1) (i j : ι) : ‖G i j‖ ≤ 1 := by
  have p := (h.submatrix ![i,j]).det_nonneg
  have w : G j i = conj (G i j) := (h.isHermitian.apply j i).symm
  have q := (Complex.nonneg_iff.mp p).1
  rw [Matrix.det_fin_two] at q
  change 0 ≤ (G i i * G j j - G i j * G j i).re at q
  rw [u, u,w, Complex.mul_conj, Complex.normSq_eq_norm_sq] at q
  rw [one_mul, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at q
  nlinarith [norm_nonneg (G i j)]

theorem minor_bound (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i))
    (i j : ι) : ‖(rel v i j).det‖ ≤ 1 :=
  diagonal_bound _ (complex_minor v) (minor_unit v on) i j

theorem table_bound (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i))
    (k : ℕ) (i j : ι) :
    ‖table v k i j‖ ≤ (2:ℝ)^(Fintype.card d) := by
  simp only [table, Matrix.of_apply, ec, pencil, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  refine (norm_sum_le _ _).trans ?_
  have small (s : Finset d) :
      ‖((rel v i j).submatrix (Subtype.val : s → d) Subtype.val).det‖ ≤ 1 :=
    minor_bound (fun a (b : s) => v a b) (fun a => (on a).comp _ Subtype.val_injective) i j
  refine (sum_le_sum fun s _ => small s).trans ?_
  have h : ((Finset.univ : Finset d).powersetCard k).card ≤ 2 ^ (Fintype.card d) := by
    have q : (Finset.univ : Finset d).powersetCard k ⊆ (univ : Finset d).powerset :=
      fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    simpa using card_le_card q
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h

end Exterior


section Filter
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def upM (c : ℕ → Matrix ι ι ℂ) (i : ℕ) := (i+1:ℝ) • c (i+1)

def downM (D : ℕ) (c : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 0
  | i+1 => ((D:ℝ)-i) • c i

def rawTrace (v : ι → d → E) : Matrix ι ι ℂ :=
  ∑ a : d, Matrix.gram ℂ (fun i => v i a)

omit [Fintype ι] [DecidableEq d] in
theorem raw_apply (v : ι → d → E) (i j : ι) : rawTrace v i j = Matrix.trace (rel v i j) := by
  simp [rawTrace, Matrix.sum_apply, Matrix.trace, rel]

omit [Fintype ι] [DecidableEq d] in
theorem raw_psd (v : ι → d → E) : (rawTrace v).PosSemidef :=
  posSemidef_sum _ fun _ _ => Matrix.posSemidef_gram ℂ _

def filterTerm (D : ℕ) (T : ℂ) (c : ℕ → ℂ) (i : ℕ) : ℝ :=
  2 * ((conj T)^2 * (up c i * conj (down D c i))).re

def filterSum (M : Matrix d d ℂ) : ℝ :=
  ∑ i ∈ range (Fintype.card d + 1), filterTerm (Fintype.card d) M.trace (ec M) i

def excess (v : ι → d → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => filterSum (rel v i j)

def summand (v : ι → d → E) (i : ℕ) : Matrix ι ι ℂ :=
  (((rawTrace v)ᵀ ⊙ (rawTrace v)ᵀ) ⊙ (upM (table v) i ⊙ (downM (Fintype.card d) (table v) i)ᵀ))

theorem summand_psd (v : ι → d → E) (i : ℕ) (hi : i ∈ range (Fintype.card d + 1)) :
    (summand v i).PosSemidef := by
  have h : (upM (table v) i).PosSemidef :=
    (table_psd v _).smul (by positivity : 0 ≤ (i+1:ℝ))
  have p : (downM (Fintype.card d) (table v) i).PosSemidef := by
    cases i with
    | zero => exact PosSemidef.zero
    | succ j =>
      have le : j ≤ Fintype.card d := by have := mem_range.mp hi; omega
      exact (table_psd v _).smul
        (sub_nonneg.mpr (by exact_mod_cast le : (j:ℝ) ≤ Fintype.card d))
  have t := (raw_psd v).transpose
  exact (t.hadamard t).hadamard (h.hadamard p.transpose)

theorem summand_apply (v : ι → d → E) (x y : ι) (i : ℕ) :
    2 * (summand v i x y).re =
      filterTerm (Fintype.card d) (rel v x y).trace (ec (rel v x y)) i := by
  have tr : rawTrace v y x = conj (rawTrace v x y) :=
    ((raw_psd v).isHermitian.apply y x).symm
  have c (j : ℕ) : table v j y x = conj (table v j x y) :=
    ((table_psd v j).isHermitian.apply y x).symm
  cases i with
  | zero => simp [filterTerm,summand,downM,down]
  | succ j =>
    simp only [summand, Matrix.hadamard_apply, transpose_apply, upM, downM, Matrix.smul_apply,
      Complex.real_smul, tr, c, raw_apply, filterTerm, up, down]
    simp only [table, Matrix.of_apply]
    simp [pow_two]

theorem excess_psd (v : ι → d → E) : (excess v).PosSemidef := by
  have h : excess v = ∑ i ∈ range (Fintype.card d+1),
      (2:ℝ) • (Matrix.of fun x y => (summand v i x y).re) := by
    apply Matrix.ext
    intro x y
    simp only [excess, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
               filterSum, summand_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun i hi =>
    (real_psd (summand_psd v i hi)).smul (by norm_num : (0:ℝ) ≤ 2)

end Filter


section Alignment
variable {d : Type*} [Fintype d] [DecidableEq d]

def second (M : Matrix d d ℂ) : Prop :=
    1 ≤ ‖M.trace‖ ∧ ‖M.trace‖ ≤ Fintype.card d / (4:ℝ) ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ conj M.trace = (‖M.trace‖:ℂ)*z ∧
      ∀ t < Fintype.card d,
        ‖Matrix.trace ((z • M)^(t+2)) - Matrix.trace ((z • M)^t)‖ ≤ 1/8

theorem filter_identity (M : Matrix d d ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (ph : conj M.trace = (‖M.trace‖:ℂ)*z) :
    filterSum M = ‖M.trace‖^2 * crossTerm (Fintype.card d) (ec (z • M)) := by
  unfold filterSum crossTerm
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [filterTerm, ph, mul_pow, scale_piece M z hz, mul_assoc, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  ring

theorem second_nonpos (big : 2 ≤ Fintype.card d) (M : Matrix d d ℂ) (h : second M) :
    1 + filterSum M ≤ 0 := by
  obtain ⟨ha,hb,z,hz,ph,h⟩ := h
  have test : 1 + crossTerm (Fintype.card d) (ec (z • M)) ≤ 0 := by
    refine from_power_sums _ _ _ big (ec_zero _) (ec_last _) (matrix_newton _) ?_ ?_ h
    · simp
    · simpa [trace_smul,norm_mul,hz] using hb
  rw [filter_identity M z hz ph]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖M.trace‖) test,
    (show 1 ≤ ‖M.trace‖ ^ 2 by nlinarith)]

theorem scaled_trace (M : Matrix d d ℂ) (z : ℂ) (t : ℕ) :
    Matrix.trace ((z • M)^t) = z^t * (M^t).trace := by
  rw [smul_pow, trace_smul, smul_eq_mul]

theorem choose_phase (T ξ : ℂ) (δ : ℝ) (lo : 1 ≤ ‖T‖)
    (err : ‖T - ξ*conj T‖ ≤ δ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ conj T = (‖T‖:ℂ)*z ∧ ‖z^2*ξ - 1‖ ≤ δ := by
  have ht : 0 < ‖T‖ := by linarith
  have nt : (‖T‖:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let z : ℂ := conj T / (‖T‖:ℂ)
  have hz : ‖z‖ = 1 := by simp [z, ht.ne']
  have ph : conj T = (‖T‖:ℂ)*z := (mul_div_cancel₀ _ nt).symm
  have align : z*T = (‖T‖:ℂ) := by
    dsimp only [z]
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ nt]
  refine ⟨z,hz,ph,?_⟩
  have eq : (‖T‖:ℂ)*(z^2*ξ - 1) = -(z*(T - ξ*conj T)) := by
    rw [ph, mul_sub z, align]
    ring
  have b := congrArg norm eq
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.le, norm_neg,
    norm_mul,hz,one_mul] at b
  exact (le_mul_of_one_le_left (norm_nonneg _) lo).trans (b.le.trans err)

theorem approx_second (M : Matrix d d ℂ) (ξ : ℂ) (δ : ℝ)
    (low : 1 ≤ ‖M.trace‖) (high : ‖M.trace‖ ≤ Fintype.card d / (4:ℝ))
    (small : (1 + Fintype.card d : ℝ)*δ ≤ 1/8)
    (err : ‖M.trace - ξ*conj M.trace‖ ≤ δ)
    (close : ∀ t < Fintype.card d, ‖(M^(t+2)).trace - ξ*(M^t).trace‖ ≤ δ)
    (bounded : ∀ t < Fintype.card d, ‖(M^t).trace‖ ≤ Fintype.card d) :
    second M := by
  obtain ⟨z,hz,ph,good⟩ := choose_phase _ _ _ low err
  refine ⟨low,high,z,hz,ph,?_⟩
  intro t ht
  have eq : Matrix.trace ((z • M)^(t+2)) - Matrix.trace ((z • M)^t) =
      z^(t+2) * ((M^(t+2)).trace - ξ*(M^t).trace) +
      z^t * ((z^2*ξ - 1) * (M^t).trace) := by
    rw [scaled_trace, scaled_trace, pow_add]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, hz, one_pow, one_mul]
  refine le_trans (add_le_add (close t ht)
    (mul_le_mul good (bounded t ht) (norm_nonneg _) ((norm_nonneg _).trans good))) ?_
  linarith

end Alignment


section Upper
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def price (D : ℕ) : ℝ :=
  1 + (D + 1:ℝ) * (2 * ((D:ℝ)^2 * (((D+1:ℝ) * 2^D) * ((D+1:ℝ) * 2^D))))

theorem filter_upper (D : ℕ) (T : ℂ) (c : ℕ → ℂ)
    (t : ‖T‖ ≤ D) (h : ∀ i, ‖c i‖ ≤ 2^D) :
    1 + ∑ i ∈ range (D+1), filterTerm D T c i ≤ price D := by
  let L : ℝ := (D+1:ℝ)*2^D
  have bound (i : ℕ) (hi : i ∈ range (D+1)) :
      filterTerm D T c i ≤ 2 * ((D:ℝ)^2 * (L * L)) := by
    have le : i ≤ D := Nat.le_of_lt_succ (mem_range.mp hi)
    have u : ‖up c i‖ ≤ L := by
      have a : ‖(i:ℂ)+1‖ = (i+1:ℝ) := by simpa using Complex.norm_natCast (i+1)
      rw [up, norm_mul, a]
      exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right le 1) (h _)
        (norm_nonneg _) (by positivity)
    have v : ‖down D c i‖ ≤ L := by
      cases i with
      | zero => simp [down, L]; positivity
      | succ j =>
        have a : (j:ℝ) ≤ D := by exact_mod_cast (by omega : j ≤ D)
        have b : ‖(D:ℂ)-j‖ = (D:ℝ)-j := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast j, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr a)]
        rw [down, norm_mul, b]
        exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) j]) (h _)
          (norm_nonneg _) (by positivity)
    unfold filterTerm
    refine mul_le_mul_of_nonneg_left (le_trans (Complex.re_le_norm _) ?_) (by norm_num)
    rw [norm_mul, norm_pow, RCLike.norm_conj, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) t 2)
      (mul_le_mul u v (norm_nonneg _) (by unfold L; positivity))
      (by positivity) (by positivity)
  unfold price
  apply add_le_add_right
  refine (sum_le_sum bound).trans ?_
  simp [L]

omit [Fintype ι] [DecidableEq d] in
theorem trace_bound (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i)) (i j : ι) :
    ‖(rel v i j).trace‖ ≤ Fintype.card d := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  have b (a : d) (_ : a ∈ (univ : Finset d)) :
      ‖(rel v i j).diag a‖ ≤ 1 := by
    change ‖inner ℂ (v i a) (v j a)‖ ≤ 1
    simpa [(on i).norm_eq_one,(on j).norm_eq_one] using norm_inner_le_norm (𝕜 := ℂ) (v i a) (v j a)
  simpa using (sum_le_sum b)

theorem order_two
    (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i)) (big : 2 ≤ Fintype.card d)
    (G : Matrix ι ι ℝ) (g : G.PosSemidef) (m : ℕ) (ε : ℝ) (ε0 : 0 ≤ ε)
    (diag : ∀ i, |G i i| ≤ 1)
    (pair : ∀ i j, i ≠ j → |G i j| ≤ ε ∨ second (rel v i j)) :
    (∑ i, ∑ j, G i j ^ (2*m)) ≤ (Fintype.card ι : ℝ)*price (Fintype.card d) +
        Fintype.card ι * (Fintype.card ι * (price (Fintype.card d) * ε ^ (2*m))) := by
  refine Signed.moment_mask _ _ (excess_psd v) g _ _ _ (by unfold price; positivity) ε0 ?_ diag ?_
  · intro i j
    exact filter_upper _ _ _ (trace_bound v on i j) (fun k => table_bound v on k i j)
  · intro i j h
    exact (pair i j h).imp_right (second_nonpos big _)

def ratio (v : ι → d → E) (i j : ι) : ℝ := ‖(rel v i j).trace‖/(Fintype.card d:ℝ)

def square (v : ι → d → E) : Matrix ι ι ℝ := Matrix.of fun i j => ratio v i j ^ 2

omit [DecidableEq d] in
theorem square_psd (v : ι → d → E) : (square v).PosSemidef := by
  have p := real_psd ((raw_psd v).hadamard (raw_psd v).transpose)
  have u : square v = ((Fintype.card d:ℝ)^2)⁻¹ •
      (Matrix.of fun i j => (rawTrace v i j * rawTrace v j i).re) := by
    apply Matrix.ext
    intro i j
    have c : rawTrace v j i = conj (rawTrace v i j) :=
      ((raw_psd v).isHermitian.apply j i).symm
    simp only [square, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, c,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [raw_apply, ratio, div_pow, div_eq_mul_inv, mul_comm]
  rw [u]
  exact p.smul (by positivity)

omit [Fintype ι] in
theorem ratio_diag (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i))
    (big : 2 ≤ Fintype.card d) (i : ι) : ratio v i i = 1 := by
  have nz : (Fintype.card d:ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card d ≠ 0)
  simp [ratio,Matrix.trace, rel, orthonormal_iff_ite.mp (on i), nz]

theorem trace_moment
    (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i)) (big : 2 ≤ Fintype.card d)
    (m : ℕ) (ε : ℝ) (ε0 : 0 ≤ ε)
    (pair : ∀ i j, i ≠ j → ratio v i j ≤ ε ∨ second (rel v i j)) :
    (∑ i, ∑ j, ratio v i j ^ (4*m)) ≤ (Fintype.card ι : ℝ)*price (Fintype.card d) +
        Fintype.card ι * (Fintype.card ι * (price (Fintype.card d) * ε ^ (4*m))) := by
  have u := order_two v on big (square v) (square_psd v) m (ε^2) (pow_nonneg ε0 _)
    (fun i => by simp [square, ratio_diag v on big])
    (fun i j h => (pair i j h).imp_left (fun q => by
      rw [square, Matrix.of_apply, abs_of_nonneg (sq_nonneg (ratio v i j))]
      exact pow_le_pow_left₀ (by unfold ratio; positivity) q _))
  simpa only [square, Matrix.of_apply, ← pow_mul, ← Nat.mul_assoc,
    show 2 * 2 = 4 by norm_num] using u

end Upper


section Applications
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem right_unitary_pow (M : Matrix d d ℂ) (u : M*Mᴴ = 1) (n : ℕ) :
    (M^n)*(M^n)ᴴ = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M, u, one_mul, ih]

theorem right_unitary_entry (M : Matrix d d ℂ) (u : M*Mᴴ = 1) (a b : d) :
    ‖M a b‖ ≤ 1 := by
  have h := congrArg (fun X : Matrix d d ℂ => (X a a).re) u
  change ((M*Mᴴ) a a).re = ((1:Matrix d d ℂ) a a).re at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq,
    Complex.one_re] at h
  have k := single_le_sum (f := fun i => ‖M a i‖^2) (fun i _ => sq_nonneg _)
    (mem_univ b)
  exact le_of_sq_le_sq (by simpa using k.trans h.le) (by norm_num)

theorem right_unitary_trace (M : Matrix d d ℂ) (u : M*Mᴴ = 1) :
    ‖M.trace‖ ≤ Fintype.card d := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := (univ : Finset d)) fun i _ => right_unitary_entry M u i i

omit [DecidableEq d] in
theorem trace_product_error (F Q : Matrix d d ℂ) (η : ℝ)
    (e : ∀ i j, ‖F i j‖ ≤ η) (b : ∀ i j, ‖Q i j‖ ≤ 1) :
    ‖Matrix.trace (F*Q)‖ ≤ (Fintype.card d:ℝ)^2 * η := by
  have point (i : d) (_ : i ∈ (univ : Finset d)) :
      ‖(F*Q).diag i‖ ≤ (Fintype.card d:ℝ)*η := by
    rw [diag_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have t (j : d) (_ : j ∈ (univ : Finset d)) : ‖F i j * Q j i‖ ≤ η := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (b _ _)).trans (e _ _)
    simpa using sum_le_sum t
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  simpa [sq, mul_assoc] using sum_le_sum point

theorem scalar_square (M : Matrix d d ℂ) (ξ : ℂ) (η : ℝ)
    (u : M*Mᴴ = 1)
    (low : 1 ≤ ‖M.trace‖) (high : ‖M.trace‖ ≤ Fintype.card d / (4:ℝ))
    (small : (1 + Fintype.card d : ℝ)*((Fintype.card d:ℝ)^2*η) ≤ 1/8)
    (e : ∀ i j, ‖(M^2 - ξ • (1:Matrix d d ℂ)) i j‖ ≤ η) :
    second M := by
  refine approx_second M ξ _ low high small ?_ ?_
    (fun t _ => right_unitary_trace _ (right_unitary_pow M u t))
  · have b (i j : d) : ‖Mᴴ i j‖ ≤ 1 := by
      simpa [Matrix.conjTranspose_apply] using right_unitary_entry M u j i
    have t := trace_product_error _ _ _ e b
    rw [Matrix.sub_mul, pow_two, Matrix.mul_assoc, u, mul_one, Matrix.smul_mul, one_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_conjTranspose] at t
    exact t
  · intro t _
    have b := trace_product_error _ _ _ e (right_unitary_entry _ (right_unitary_pow M u t))
    rw [Matrix.sub_mul, ← pow_add, Nat.add_comm 2, Matrix.smul_mul, one_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at b
    exact b

end Applications


section Consequences
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def returns (M : Matrix d d ℂ) : Prop :=
    M*Mᴴ = 1 ∧ ‖M.trace‖ ≤ Fintype.card d / (4:ℝ) ∧
    ∃ (ξ : ℂ) (η : ℝ), (1 + Fintype.card d : ℝ)*((Fintype.card d:ℝ)^2*η) ≤ 1/8 ∧
      ∀ i j, ‖(M^2 - ξ • (1:Matrix d d ℂ)) i j‖ ≤ η

theorem exact_return (M : Matrix d d ℂ) (ξ : ℂ) (u : M*Mᴴ = 1)
    (high : ‖M.trace‖ ≤ Fintype.card d / (4:ℝ)) (eq : M^2 = ξ • (1:Matrix d d ℂ)) :
    returns M := by
  exact ⟨u,high,ξ,0,by norm_num,fun i j => by simp [eq]⟩

theorem return_moment
    (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i)) (big : 2 ≤ Fintype.card d)
    (m : ℕ) (ε : ℝ) (min : 1 ≤ ε*Fintype.card d)
    (pair : ∀ i j, i ≠ j → ratio v i j ≤ ε ∨ returns (rel v i j)) :
    (∑ i, ∑ j, ratio v i j ^ (4*m)) ≤ (Fintype.card ι : ℝ)*price (Fintype.card d) +
        Fintype.card ι * (Fintype.card ι * (price (Fintype.card d) * ε ^ (4*m))) := by
  have pos : (0:ℝ) < Fintype.card d := by exact_mod_cast (show 0 < Fintype.card d by omega)
  have posε : 0 ≤ ε := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ ε*Fintype.card d) pos
  refine trace_moment v on big m ε posε ?_
  intro i j ne
  rcases le_or_gt (ratio v i j) ε with l | l
  · exact Or.inl l
  obtain ⟨u,h,ξ,η,small,e⟩ := (pair i j ne).resolve_left l.not_ge
  exact Or.inr (scalar_square _ ξ η u (min.trans ((lt_div_iff₀ pos).mp l).le) h small e)

end Consequences

end Growth.PhasePair
end

/- Growth project. Complete homogeneous trace kernels.
   Apache-2.0.

   The symmetric power is represented on multiplicity vectors.
   Each diagonal coefficient on relative frames is a Gram kernel
   obtained by summing over a single fibre of the tensor power.
-/

@[expose] public noncomputable section
namespace Growth.SymmetricTrace
open Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace
set_option maxHeartbeats 650000
variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] {n : ℕ}

def count (x : Fin n → d) (a : d) : ℕ := Fintype.card {i // x i = a}
abbrev Weights (d : Type*) [Fintype d] (n : ℕ) := {p : d → ℕ // ∑ i, p i = n}

def weight (x : Fin n → d) : Weights d n :=
  ⟨count x,by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv x)
    rw [Fintype.card_sigma,Fintype.card_fin] at h
    exact h⟩

omit [Fintype d] in
theorem count_comp (x : Fin n → d) (σ : Equiv.Perm (Fin n)) :
    count (x ∘ σ) = count x := by
  funext a
  apply Fintype.card_congr
  exact ⟨fun i => ⟨σ i,i.2⟩,fun i => ⟨σ.symm i,by simp [i.2]⟩,
    fun i => by ext; simp,fun i => by ext; simp⟩

theorem same {x y : Fin n → d} (h : weight x = weight y) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  let e (i : d) : {a // y a = i} ≃ {a // x a = i} :=
    Fintype.equivOfCardEq (congrFun (congrArg Subtype.val h.symm) i)
  refine ⟨(Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x)),?_⟩
  funext i
  exact (e (y i) ⟨i,rfl⟩).2

theorem onto : Function.Surjective (weight (d := d) (n := n)) := by
  intro p
  let e : Fin n ≃ Σ a, Fin (p.val a) := Fintype.equivOfCardEq
    (by simp [Fintype.card_sigma,p.property])
  refine ⟨fun i => (e i).1,Subtype.ext (funext fun a => ?_)⟩
  let f : Fin (p.val a) → {i // (e i).1 = a} :=
    fun j => ⟨e.symm ⟨a,j⟩,by simp⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      have hi := e.symm.injective (congrArg Subtype.val h :
        e.symm ⟨a,i⟩ = e.symm ⟨a,j⟩)
      simpa using hi
    rintro ⟨i,h⟩
    obtain ⟨j,hj⟩ := e.symm.surjective i
    subst i
    rcases j with ⟨b,j⟩
    simp at h
    subst b
    exact ⟨j,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f bij)).symm.trans (Fintype.card_fin _)

instance finiteWeights : Fintype (Weights d n) := Fintype.ofSurjective _ onto

abbrev Words (p : Weights d n) := {x : Fin n → d // weight x = p}

def spelling (p : Weights d n) : Words p := ⟨_,Classical.choose_spec (onto p)⟩

def coeff (M : Matrix d d ℂ) (x y : Fin n → d) := ∏ i, M (x i) (y i)

def action (n : ℕ) (M : Matrix d d ℂ) : Matrix (Weights d n) (Weights d n) ℂ :=
  Matrix.of fun p q => ∑ y : Words q, coeff M (spelling p).val y.val

theorem row (M : Matrix d d ℂ) {p : Weights d n} (x : Words p) (q : Weights d n) :
    action n M p q = ∑ y : Words q, coeff M x.val y.val := by
  obtain ⟨σ,hσ⟩ := same ((spelling p).property.trans x.property.symm)
  let e : Words q ≃ Words q := {
    toFun := fun y => ⟨y.val ∘ σ, (Subtype.ext (count_comp y.val σ)).trans y.property⟩
    invFun := fun y => ⟨y.val ∘ σ.symm, (Subtype.ext (count_comp y.val σ.symm)).trans y.property⟩
    left_inv := by intro y; ext; simp
    right_inv := by intro y; ext; simp }
  refine Fintype.sum_equiv e _ _ fun y => ?_
  change (∏ i, M ((spelling p).val i) (y.val i)) = ∏ i, M (x.val i) (y.val (σ i))
  rw [← hσ]
  exact (Equiv.prod_comp σ (fun i => M ((spelling p).val i) (y.val i))).symm

theorem product (n : ℕ) (M N : Matrix d d ℂ) :
    action n (M*N) = action n M * action n N := by
  ext p q
  rw [Matrix.mul_apply]
  let x := (spelling p).val
  change (∑ y : Words q, ∏ i, (M*N) (x i) (y.val i)) = _
  simp only [Matrix.mul_apply,Fintype.prod_sum]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_fiberwise weight]
  refine sum_congr rfl fun w _ => ?_
  change _ = (∑ z : Words w, coeff M x z.val) * action n N w q
  rw [Finset.sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [row N z,Finset.mul_sum]
  exact sum_congr rfl fun y _ => Finset.prod_mul_distrib

def complete (n : ℕ) (M : Matrix d d ℂ) := (action n M).trace

theorem cyclic (n : ℕ) (M N : Matrix d d ℂ) :
    complete n (M*N) = complete n (N*M) := by
  unfold complete
  rw [product,product,Matrix.trace_mul_comm]

theorem diagonal_formula (n : ℕ) (f : d → ℂ) :
    complete n (diagonal f) = ∑ p : Weights d n, ∏ a, f a ^ p.val a := by
  unfold complete Matrix.trace
  refine sum_congr rfl fun p _ => ?_
  change action n (diagonal f) p p = _
  let x := (spelling p).val
  rw [row _ (spelling p),Finset.sum_eq_single (spelling p)]
  · change (∏ i, diagonal f (x i) (x i)) = _
    simp only [diagonal_apply_eq]
    rw [← Fintype.prod_fiberwise x (fun i => f (x i))]
    refine prod_congr rfl fun a _ => ?_
    have eq : Fintype.card {i // x i = a} = p.val a :=
      congrFun (congrArg Subtype.val (spelling p).property) a
    simpa [eq] using (show (∏ i : {j // x j = a}, f (x i.val)) = ∏ _i : {j // x j = a}, f a by
      apply prod_congr rfl
      intro i _
      rw [i.property])
  · intro y _ ne
    have q : ∃ i, x i ≠ y.val i := by
      by_contra! h
      exact ne (Subtype.ext (funext fun i => (h i).symm))
    obtain ⟨i,h⟩ := q
    exact Finset.prod_eq_zero (mem_univ i) (diagonal_apply_ne f h)
  simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def tensor (p : Weights d n) (v : ι → d → E) : Matrix (ι × Words p) (ι × Words p) ℂ :=
  Matrix.of fun x y => coeff (PhasePair.rel v x.1 y.1) x.2.val y.2.val

omit [Fintype ι] in
theorem tensor_psd (p : Weights d n) (v : ι → d → E) : (tensor p v).PosSemidef :=
  PhasePair.prod_psd univ
    (fun a => Matrix.gram ℂ (fun z : ι × Words p => v z.1 (z.2.val a)))
    (fun _ => Matrix.posSemidef_gram ℂ _)

def block [DecidableEq ι] (p : Weights d n) : Matrix (ι × Words p) ι ℂ :=
  Matrix.of fun x i => if x.1 = i then 1 else 0

theorem compressed [DecidableEq ι] (p : Weights d n) (v : ι → d → E) (i j : ι) :
    ((block (ι := ι) p)ᴴ*tensor p v*block (ι := ι) p) i j =
      (Fintype.card (Words p):ℂ) * action n (PhasePair.rel v i j) p p := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    block,Matrix.of_apply,apply_ite star,star_one,star_zero,ite_mul,one_mul,zero_mul,
    mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single i]
  case h₁ => simp
  case h₀ => intro b _ h; simp [h]
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine sum_congr rfl fun x _ => ?_
  rw [ite_eq_left rfl,Finset.sum_eq_single j]
  case h₁ => simp
  case h₀ => intro b _ h; simp [h]
  simp only [ite_true,tensor,Matrix.of_apply]
  have u (x : Words p) :
      ∑ y : Words p, coeff (PhasePair.rel v i j) x.val y.val =
        action n (PhasePair.rel v i j) p p := (row _ x _).symm
  exact u x

theorem diagonal_psd (p : Weights d n) (v : ι → d → E) :
    (Matrix.of fun i j => action n (PhasePair.rel v i j) p p).PosSemidef := by
  classical
  let m := Fintype.card (Words p)
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨spelling p⟩
  have pos : (0:ℂ) ≤ (m:ℂ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  have ne : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  convert ((tensor_psd p v).conjTranspose_mul_mul_same (block (ι := ι) p)).smul pos using 1
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,compressed]
  exact (inv_mul_cancel_left₀ ne _).symm

theorem positive (n : ℕ) (v : ι → d → E) :
    (Matrix.of fun i j => complete n (PhasePair.rel v i j)).PosSemidef := by
  have u : (Matrix.of fun i j => complete n (PhasePair.rel v i j)) =
      ∑ p : Weights d n, Matrix.of fun i j => action n (PhasePair.rel v i j) p p := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [u]
  exact Matrix.posSemidef_sum _ fun p _ => diagonal_psd p v

omit [DecidableEq d] in
theorem weights_le (p : Weights d n) (i : d) : p.val i ≤ n :=
  (single_le_sum (f := p.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq p.property

theorem budget (d : Type*) [Fintype d] [DecidableEq d] (n : ℕ) :
    Fintype.card (Weights d n) ≤ (n+1)^Fintype.card d := by
  let f (p : Weights d n) (i : d) : Fin (n+1) := ⟨p.val i,Nat.lt_succ_of_le (weights_le p i)⟩
  have h : Function.Injective f := fun _ _ e =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ h

theorem unit_diagonal (p : Weights d n) : action n (1 : Matrix d d ℂ) p p = 1 := by
  rw [row _ (spelling p),Finset.sum_eq_single (spelling p)]
  · simp [coeff]
  · intro y _ ne
    have q : ∃ i, (spelling p).val i ≠ y.val i := by
      by_contra! h
      exact ne (Subtype.ext (funext fun i => (h i).symm))
    obtain ⟨i,h⟩ := q
    exact Finset.prod_eq_zero (mem_univ i) (Matrix.one_apply_ne h)
  simp

theorem bound (n : ℕ) (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i)) (i j : ι) :
    ‖complete n (PhasePair.rel v i j)‖ ≤ ((n:ℝ)+1)^Fintype.card d := by
  have h (p : Weights d n) (a : ι) : action n (PhasePair.rel v a a) p p = 1 := by
    have u : PhasePair.rel v a a = 1 := by
      apply Matrix.ext
      intro b c
      simp [PhasePair.rel,Matrix.one_apply,orthonormal_iff_ite.mp (on a)]
    rw [u]
    exact unit_diagonal p
  have le (p : Weights d n) : ‖action n (PhasePair.rel v i j) p p‖ ≤ 1 :=
    PhasePair.diagonal_bound _ (diagonal_psd p v) (h p) i j
  unfold complete Matrix.trace
  refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => le p).trans ?_)
  simp only [sum_const,nsmul_eq_mul,mul_one,Finset.card_univ]
  exact_mod_cast budget d n

theorem spectral (n : ℕ) (A B : Matrix d d ℂ) (f : d → ℂ) (h : B*A = 1) :
    complete n (A*diagonal f*B) = ∑ p : Weights d n, ∏ a, f a ^ p.val a := by
  rw [cyclic,← Matrix.mul_assoc,h,one_mul,diagonal_formula]

end Growth.SymmetricTrace
end

/- Growth project. Finite approximations to a reciprocal determinant.
   Apache-2.0.

   Sum complete homogeneous polynomials up to a total degree cutoff.
   A comparison with a box sum suffices for the truncation estimate.
-/

@[expose] public noncomputable section
namespace Growth.PoleExpansion
open Matrix Finset SymmetricTrace
open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace
set_option maxHeartbeats 800000
variable {d : Type*} [Fintype d] [DecidableEq d] {L n : ℕ}

abbrev Box (d : Type*) (L : ℕ) := d → Fin (L+1)
def degree (p : Box d L) := ∑ i, (p i).val
def term (u : d → ℂ) (p : Box d L) := ∏ i, u i ^ (p i).val

def boxEquiv (h : n ≤ L) : Weights d n ≃ {p : Box d L // degree p = n} where
  toFun p := ⟨fun i => ⟨p.val i,Nat.lt_succ_of_le ((weights_le p i).trans h)⟩,p.property⟩
  invFun p := ⟨fun i => (p.val i).val,p.property⟩
  left_inv _p := rfl
  right_inv _p := rfl

def part (M : Matrix d d ℂ) (L : ℕ) (t : ℂ) :=
  ∑ n ∈ range (L+1), complete n M * t^n

theorem level (h : n ≤ L) (A B : Matrix d d ℂ) (f : d → ℂ) (eq : B*A = 1) (t : ℂ) :
    complete n (A*diagonal f*B)*t^n =
      ∑ p : {p : Box d L // degree p = n}, term (fun i => f i*t) p.val := by
  rw [spectral _ _ _ _ eq,sum_mul]
  refine Fintype.sum_equiv (boxEquiv h) _ _ fun p => ?_
  change (∏ a, f a ^ p.val a) * t^n = ∏ a, (f a*t)^p.val a
  simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,p.property]


def slab (d : Type*) [Fintype d] [DecidableEq d] (L : ℕ) :=
  (univ : Finset (Box d L)).filter fun p => degree p ≤ L

theorem truncated (L : ℕ) (A B : Matrix d d ℂ) (f : d → ℂ) (eq : B*A = 1) (t : ℂ) :
    part (A*diagonal f*B) L t =
      ∑ p ∈ slab d L, term (fun i => f i*t) p := by
  unfold part
  have g : ∀ p ∈ slab d L, degree p ∈ range (L+1) :=
    fun p a => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp a).2)
  rw [← Finset.sum_fiberwise_of_maps_to g]
  refine sum_congr rfl fun r hr => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [level h A B f eq t]
  symm
  apply Finset.sum_subtype
  intro p
  simp only [slab,mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp fun e => e.le.trans h

theorem full (u : d → ℂ) (L : ℕ) :
    (∑ p : Box d L, term u p)*(∏ i, (1-u i)) = ∏ i, (1-u i^(L+1)) := by
  have h : (∑ p : Box d L, term u p) = ∏ i, ∑ j : Fin (L+1), u i ^ j.val :=
    (Fintype.prod_sum (fun i (j : Fin (L+1)) => u i ^ j.val)).symm
  rw [h,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => u i ^ j),geom_sum_mul_neg]

theorem tail {r : ℝ} (hr : 0 ≤ r) (r1 : r ≤ 1) (u : d → ℂ) (h : ∀ i, ‖u i‖ ≤ r) (L : ℕ) :
    ‖(∑ p : Box d L, term u p) - ∑ p ∈ slab d L, term u p‖ ≤
      ((L:ℝ)+1)^Fintype.card d * r^(L+1) := by
  rw [← Finset.sum_sdiff_eq_sub (Finset.subset_univ (slab d L))]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => r^(L+1)) ?_).trans ?_)
  · intro p hp
    have z : L+1 ≤ degree p := by
      have a := (mem_sdiff.mp hp).2
      simpa [slab,Nat.succ_le_iff] using a
    unfold term
    rw [norm_prod]
    simp only [norm_pow]
    refine (Finset.prod_le_prod₀ (g := fun i => r^(p i).val) (fun _ _ => by positivity) (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i) _)).trans ?_
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one hr r1 z
  · rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have t : (univ \ slab d L).card ≤ (L+1)^Fintype.card d := by
      simpa [Box,Fintype.card_fun] using card_le_univ (univ \ slab d L)
    exact_mod_cast t


omit [Fintype d] [DecidableEq d] in
theorem near {R : ℝ} (R0 : 0 ≤ R) (R1 : R ≤ 1) (f : d → ℂ)
    (h : ∀ i, ‖f i‖ ≤ R) (s : Finset d) :
    ‖(∏ i ∈ s, (1-f i)) - 1‖ ≤ 3^s.card * R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R0
  | @insert x s hx ih =>
    rw [prod_insert hx,card_insert_of_notMem hx,pow_succ]
    let a := (∏ i ∈ s, (1-f i)) - 1
    have g : ‖1-f x‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [h x])
    have e : (1-f x)*(∏ i ∈ s, (1-f i))-1 = (1-f x)*a-f x := by unfold a; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have ge := mul_le_mul g ih (norm_nonneg a) (by norm_num : (0:ℝ) ≤ 2)
    have v : 1 ≤ (3:ℝ)^s.card := one_le_pow₀ (by norm_num)
    unfold a at *
    nlinarith [h x]

theorem approximation {r : ℝ} (hr : 0 ≤ r) (r1 : r ≤ 1)
    (A B : Matrix d d ℂ) (eq : B*A = 1) (f : d → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ ≤ r) (L : ℕ) :
    ‖part (A*diagonal f*B) L t * (∏ i, (1-f i*t)) - 1‖ ≤
      (3^Fintype.card d+((L:ℝ)+1)^Fintype.card d*2^Fintype.card d)*r^(L+1) := by
  let u := fun i => f i*t
  have h (i) : ‖u i‖ ≤ r := by
    unfold u
    rw [norm_mul]
    exact (mul_le_mul (hf i) ht (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let g := ∏ i, (1-u i)
  have g2 : ‖g‖ ≤ 2^Fintype.card d := by
    unfold g
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => 2) (fun _ _ => norm_nonneg _) ?_).trans (by simp)
    intro i _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [h i]
  let a := ∑ p : Box d L, term u p
  let b := ∑ p ∈ slab d L, term u p
  have full_err : ‖a*g-1‖ ≤ 3^Fintype.card d*r^(L+1) := by
    unfold a g
    rw [full]
    have v i : ‖u i^(L+1)‖ ≤ r^(L+1) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i) _
    simpa using near (by positivity : 0 ≤ r^(L+1)) (pow_le_one₀ hr r1)
      (fun i => u i^(L+1)) v univ
  rw [truncated L A B f eq]
  change ‖b*g-1‖ ≤ _
  rw [show b*g-1 = (a*g-1) - (a-b)*g by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have e := mul_le_mul (tail hr r1 u h L) g2 (norm_nonneg _) (by positivity)
  change ‖a-b‖ * ‖g‖ ≤ _ at e
  linarith only [e,full_err]

open Polynomial
open PhasePair (pencil ec)

theorem complete_zero (M : Matrix d d ℂ) : complete 0 M = 1 := by
  have t : action 0 M = action 0 (1 : Matrix d d ℂ) := by
    ext i j
    simp [action,coeff]
  let p : Weights d 0 := ⟨fun _ => 0,by simp⟩
  have allx (q : Weights d 0) : q = p := by
    apply Subtype.ext
    funext a
    exact Nat.eq_zero_of_le_zero (weights_le q a)
  rw [complete,t,Matrix.trace,sum_eq_single p]
  · exact unit_diagonal p
  · exact fun q _ ne => (ne (allx q)).elim
  simp

theorem exterior (M : Matrix d d ℂ) (t : ℂ) :
    (∑ k ∈ range (Fintype.card d+1), ec M k*t^k) = (1+t • M).det := by
  have low : (pencil M).det.natDegree ≤ Fintype.card d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N h
    rw [pencil,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      Finset.powersetCard_eq_empty.mpr (by simpa using h : (univ : Finset d).card < N),
      sum_empty]
  unfold ec
  rw [← eval_eq_sum_range' (Nat.lt_succ_of_le low)]
  change (evalRingHom t) (pencil M).det = _
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases e : i = j <;> simp [pencil,e] <;> exact mul_comm _ _

theorem determinant (A B : Matrix d d ℂ) (f : d → ℂ) (eq : B*A = 1) (t : ℂ) :
    (∑ k ∈ range (Fintype.card d+1), ec (A*diagonal f*B) k*t^k) =
      ∏ i, (1+f i*t) := by
  rw [exterior,← Matrix.smul_mul,det_one_add_mul_comm,← Matrix.mul_smul,← Matrix.mul_assoc,
    eq,one_mul,← Matrix.diagonal_smul,← Matrix.diagonal_one,Matrix.diagonal_add,det_diagonal]
  refine prod_congr rfl fun i _ => ?_
  exact congrArg (1+·) (mul_comm t (f i))

end Growth.PoleExpansion
end

/- Growth project. Reflection about the direction of a nearest pole.
   Apache-2.0.

   A point away from every reference direction has another two
   test points giving a quantitative product comparison. This is
   used to suppress reciprocal determinant mass away from the poles.
-/

@[expose] public noncomputable section
namespace Growth.Reflection
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 610000
variable {d : Type*} [Fintype d] [DecidableEq d] {x y w z : ℂ} {s : ℕ} {b δ T : ℝ}

theorem unit (hx : ‖x‖ = 1) : x * conj x = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hx]
  norm_num

theorem exact (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) :
    (1-x*w)*(1-x*conj w) = -x*((‖1-x‖^2:ℝ)-(‖1-w‖^2:ℝ)) := by
  have e (u : ℂ) : ((‖1-u‖^2:ℝ):ℂ) = (1-u)*(1-conj u) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sub,map_one]
  rw [e,e]
  linear_combination (x-1) * unit hx + (x^2-x) * unit hw

theorem norm_diff (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (le : ‖1-w‖ ≤ ‖1-x‖) :
    ‖1-x*w‖ * ‖1-x*conj w‖ = ‖1-x‖^2-‖1-w‖^2 := by
  rw [← norm_mul,exact hx hw,norm_mul,norm_neg,hx,one_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
      (pow_le_pow_left₀ (norm_nonneg _) le 2))]


theorem near (h : ‖x-y‖ ≤ b) (hw : ‖w‖ = 1) :
    ‖1-y*w‖ ≤ ‖1-x*w‖ + b := by
  rw [show 1-y*w = (1-x*w)+(x-y)*w by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,hw,mul_one]
  exact add_le_add_right h _

theorem cost (hx : ‖x‖ = 1) (h : ‖x-y‖ ≤ b) (hw : ‖w‖ = 1) (le : ‖1-w‖ ≤ ‖1-x‖)
    (hb : b ≤ 1) :
    ‖1-y*w‖ * ‖1-y*conj w‖ ≤ ‖1-y‖^2-‖1-w‖^2 + 10*b := by
  have hn := (norm_nonneg _).trans h
  have hw' : ‖conj w‖ = 1 := by simpa using hw
  have lm (a : ℂ) (ha : ‖a‖ = 1) : ‖1-x*a‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_mul,norm_one,hx,ha]; norm_num)
  have h0 : ‖1-x‖ ≤ ‖1-y‖ + b := by
    have l := near (x := y) (y := x) (b := b) (by rwa [norm_sub_rev]) (norm_one (α := ℂ))
    simpa using l
  have g : ‖1-x‖ ≤ 2 := by simpa using lm 1 norm_one
  have t : ‖1-x‖^2 ≤ ‖1-y‖^2 + 4*b := by
    nlinarith [(show 0 ≤ (‖1-x‖ - ‖1-y‖)^2 from sq_nonneg _),
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h0) (norm_nonneg (1-x))]
  have l := mul_le_mul (near h hw) (near h hw') (norm_nonneg _) (by positivity)
  nlinarith [norm_diff hx hw le,mul_le_mul_of_nonneg_right (lm w hw) hn,
    mul_le_mul_of_nonneg_right (lm (conj w) hw') hn]

theorem charge (h : ‖x-y‖ ≤ b) (sep : δ ≤ ‖1-x‖) (s : 2*b ≤ δ)
    (pay : 40*b ≤ T*δ^2) (t : 0 ≤ T) :
    10*b ≤ T*‖1-y‖^2 := by
  have hn := (norm_nonneg _).trans h
  have e := near (x := y) (y := x) (b := b) (by rwa [norm_sub_rev]) (norm_one (α := ℂ))
  rw [mul_one,mul_one] at e
  have z : δ^2 ≤ 4*‖1-y‖^2 := by nlinarith [norm_nonneg (1-y)]
  linarith [mul_le_mul_of_nonneg_left z t]

theorem small_power {t : ℝ} (ht : 0 ≤ t) (h : (s:ℝ)*t ≤ 1/2) :
    (1+t)^s ≤ 2 := by
  have e (i : ℕ) (hi : (i:ℝ)*t ≤ 1/2) : (1+t)^i ≤ 1+2*i*t := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast at *
      rw [pow_succ]
      have w : (i:ℝ)*t ≤ 1/2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right (ih w) (by linarith : 0 ≤ 1+t),
        mul_le_mul_of_nonneg_right w ht]
  linarith [e s h]

theorem grouped (i : d) (a c : d → ℝ) (t : 0 ≤ T)
    (pop : (Fintype.card d:ℝ)*T ≤ 1/2) (ha : ∀ j, 0 ≤ a j) (hc : ∀ j, 0 ≤ c j)
    (low : a i ≤ T * c i) (high : ∀ j, a j ≤ (1+T)*c j) :
    (∏ j, a j) ≤ 2*T * ∏ j, c j := by
  let S := univ.erase i
  have cost : (S.card:ℝ)*T ≤ 1/2 := by
    have h : S.card ≤ Fintype.card d := card_le_univ _
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) t).trans pop
  have v : (∏ j ∈ S, a j) ≤ 2 * ∏ j ∈ S, c j := by
    refine (prod_le_prod₀ (fun j _ => ha j) (fun j _ => high j)).trans ?_
    rw [prod_mul_distrib,prod_const]
    exact mul_le_mul_of_nonneg_right (small_power t cost) (prod_nonneg fun j _ => hc j)
  rw [← mul_prod_erase univ a (mem_univ i),← mul_prod_erase univ c (mem_univ i)]
  exact (mul_le_mul low v (prod_nonneg fun j _ => ha j) (mul_nonneg t (hc _))).trans_eq
    (by unfold S; ring)

def amplitude (u : d → ℂ) (z : ℂ) := ∏ i, ‖1-u i*z‖

omit [DecidableEq d] in
theorem amplitude_nonneg (u : d → ℂ) (z : ℂ) : 0 ≤ amplitude u z :=
  prod_nonneg fun _ _ => norm_nonneg _

theorem reflect [Nonempty d] (f u : d → ℂ) (hf : ∀ i, ‖f i‖ = 1) (h : ∀ i, ‖f i-u i‖ ≤ b)
    (hb : b ≤ 1) (hz : ‖z‖ = 1) (sep : ∀ i, δ ≤ ‖1-f i*z‖) (s : 2*b ≤ δ)
    (pay : 40*b ≤ T*δ^2) (t : 0 ≤ T) (pop : (Fintype.card d:ℝ)*T ≤ 1/2) :
    ∃ w : ℂ, ‖w‖ = 1 ∧
      amplitude u (z*w) * amplitude u (z*conj w) ≤ 2*T*(amplitude u z)^2 := by
  obtain ⟨i,-,hi⟩ := exists_min_image univ (fun j => ‖1-f j*z‖) univ_nonempty
  let w := f i*z
  have hn j : ‖f j*z‖ = 1 := by rw [norm_mul,hf,hz,one_mul]
  have hh j : ‖f j*z-u j*z‖ ≤ b := by rw [← sub_mul,norm_mul,hz,mul_one]; exact h j
  have H j := cost (hn j) (hh j) (hn i) (hi j (mem_univ j)) hb
  have pay' j := charge (hh j) (sep j) s pay t
  refine ⟨w,hn i,?_⟩
  unfold amplitude
  rw [← prod_mul_distrib,← Finset.prod_pow]
  simp only [← mul_assoc]
  refine grouped i _ _ t pop (fun _ => by positivity) (fun _ => sq_nonneg _) ?_ ?_
  · have j : ‖1-u i*z*conj w‖ ≤ b := by
      have h' := near (hh i) (w := conj w) (by simp [w,hf,hz])
      rw [show f i*z*conj w = 1 from unit (hn i),sub_self,norm_zero,zero_add] at h'
      exact h'
    have r : ‖1-u i*z*w‖ ≤ 3 := by
      have h' := near (hh i) (w := w) (hn i)
      have l := norm_sub_le (1:ℂ) (f i*z*w)
      rw [norm_one,norm_mul,hn] at l
      linarith only [h',l,hb]
    have m := mul_le_mul r j (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    linarith only [pay' i,m, (norm_nonneg _).trans j]
  intro j
  unfold w
  linarith only [H j,pay' j,sq_nonneg ‖1-f i*z‖]

theorem comparison {a c e p r l : ℝ} (t : 0 ≤ T) (ha : 0 ≤ a) (he : 0 ≤ e)
    (pr : 0 ≤ p) (r0 : 0 ≤ r) (l0 : 0 ≤ l)
    (cost : a*c ≤ 2*T*e^2) (one : 1/2 ≤ a*p) (two : 1/2 ≤ c*r) (small : e*l ≤ 2) :
    l^2 ≤ 32*T*p*r := by
  have h : 1/2*(1/2) ≤ a*c*(p*r) :=
    (mul_le_mul one two (by norm_num) (mul_nonneg ha pr)).trans_eq (by ring)
  have k := h.trans (mul_le_mul_of_nonneg_right cost (mul_nonneg pr r0))
  have u := mul_le_mul_of_nonneg_right k (sq_nonneg l)
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg he l0) small 2)
    (mul_nonneg t (mul_nonneg pr r0))
  linarith only [u,v]

omit [DecidableEq d] in
theorem peak {u : d → ℂ} {p : ℂ} (h : ‖p*(∏ i, (1-u i*z)) - 1‖ ≤ 1/2) :
    1/2 ≤ amplitude u z*‖p‖ ∧ amplitude u z*‖p‖ ≤ 2 := by
  let a := p*(∏ i, (1-u i*z))
  have v := norm_sub_norm_le a (1:ℂ)
  have w := norm_sub_norm_le (1:ℂ) a
  rw [norm_sub_rev] at w
  have e : ‖a‖ = amplitude u z * ‖p‖ := by unfold a amplitude; rw [norm_mul,norm_prod,mul_comm]

  change ‖a-1‖ ≤ 1/2 at h
  rw [norm_one,e] at v w
  constructor <;> linarith

theorem away [Nonempty d] (f u : d → ℂ) (H : ℂ → ℂ) (hf : ∀ i, ‖f i‖ = 1) (h : ∀ i, ‖f i-u i‖ ≤ b)
    (hb : b ≤ 1) (hz : ‖z‖ = 1) (sep : ∀ i, δ ≤ ‖1-f i*z‖) (s : 2*b ≤ δ)
    (pay : 40*b ≤ T*δ^2) (t : 0 ≤ T) (pop : (Fintype.card d:ℝ)*T ≤ 1/2)
    (approx : ∀ a : ℂ, ‖a‖ = 1 → ‖H a * (∏ i, (1-u i*a)) - 1‖ ≤ 1/2)
    {M : ℝ} (high : ∀ a : ℂ, ‖a‖ = 1 → ‖H a‖^4 ≤ M) :
    ‖H z‖^4 ≤ (32*T)^2*M := by
  obtain ⟨w,hw,k⟩ := reflect f u hf h hb hz sep s pay t pop
  have hw1 : ‖z*w‖ = 1 := by rw [norm_mul,hz,hw,one_mul]
  have hw2 : ‖z*conj w‖ = 1 := by simp [hz,hw]
  have y := comparison t (amplitude_nonneg _ _) (amplitude_nonneg _ _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) k
    (peak (approx _ hw1)).1 (peak (approx _ hw2)).1 (peak (approx _ hz)).2
  have up := pow_le_pow_left₀ (sq_nonneg _) y 2
  have z1 := high _ hw1
  have z2 := high _ hw2
  have l : ‖H (z*w)‖^2 * ‖H (z*conj w)‖^2 ≤ M := by
    nlinarith [sq_nonneg (‖H (z*w)‖^2-‖H (z*conj w)‖^2)]
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  refine up.trans ?_
  rw [mul_pow,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left l (sq_nonneg _)

def wave (c : ℕ → ℂ) (s : ℕ) (z : ℂ) := ∑ i ∈ range (s+1), c i * z^i

theorem change_power (a : ℝ) (ha : 1 ≤ a) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) (i : ℕ) :
    ‖x^i-y^i‖ ≤ i * ‖x-y‖ * a^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : ‖x^i‖ ≤ a^i := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx _
    rw [pow_succ x,pow_succ y,show x^i*x-y^i*y = x^i*(x-y)+(x^i-y^i)*y by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,pow_succ,Nat.cast_succ]
    have v := mul_le_mul_of_nonneg_right (h.trans (le_mul_of_one_le_right
      (pow_nonneg (le_trans zero_le_one ha) _) ha)) (norm_nonneg (x-y))
    have u := mul_le_mul ih hy (norm_nonneg _) (by have := ha.trans' zero_le_one; positivity)
    linarith only [v,u]

theorem change_wave (c : ℕ → ℂ) {C : ℝ} (h : ∀ i ≤ s, ‖c i‖ ≤ C)
    (a : ℝ) (ha : 1 ≤ a) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
    ‖wave c s x-wave c s y‖ ≤ ((s:ℝ)+1)^2*C*‖x-y‖*a^s := by
  have C0 := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  have a0 := le_trans zero_le_one ha
  unfold wave
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => C*(((s:ℝ)+1)*‖x-y‖*a^s)) ?_).trans ?_
  · intro i hi
    have is := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [← mul_sub,norm_mul]
    apply mul_le_mul (h i is) _ (norm_nonneg _) C0
    refine (change_power a ha hx hy i).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (pow_le_pow_right₀ ha is) (by positivity) (by positivity)
    exact (by exact_mod_cast is : (i:ℝ) ≤ s).trans (by linarith)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

theorem inside (c : ℕ → ℂ) {C : ℝ} (h : ∀ i ≤ s, ‖c i‖ ≤ C)
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (root : wave c s w = 0) (close : ‖w-conj x‖ ≤ δ)
    (ne : ‖1-x*z‖ ≤ δ) (budget : (s:ℝ)*δ ≤ 1/2) :
    ‖wave c s z‖ ≤ 4*((s:ℝ)+1)^2*C*δ := by
  have C0 := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  have d := (norm_nonneg _).trans ne
  have hw : ‖w‖ ≤ 1+δ := by
    have g := norm_sub_norm_le w (conj x)
    rw [Complex.norm_conj,hx] at g
    linarith
  have k : ‖conj x-z‖ ≤ δ := by
    rw [← one_mul ‖_‖,← hx,← norm_mul,mul_sub,unit hx]
    exact ne
  have l : ‖w-z‖ ≤ 2*δ := by
    rw [show w-z = (w-conj x)+(conj x-z) by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have e := change_wave c h (1+δ) (by linarith) (hz.le.trans (by linarith)) hw
  rw [root,sub_zero,norm_sub_rev] at e
  refine e.trans ?_
  have a := small_power d budget
  have b := mul_le_mul l a (pow_nonneg (by linarith) s) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg (sq_nonneg ((s:ℝ)+1)) C0)]

end Growth.Reflection
end

/- Growth project. Subtracting the diagonal from the energy of a product.
   Apache-2.0.

   Each off-diagonal match of frequencies contributes a positive
   semidefinite kernel. A finite grid of roots of unity computes
   each energy exactly. The two lists need no common period.
-/

@[expose] public noncomputable section
namespace Growth.CircleEnergy
open Finset Matrix
open scoped ComplexConjugate ComplexOrder
set_option maxHeartbeats 800000
variable {d e ι : Type*} [Fintype d] [Fintype e] [Fintype ι]
variable {N r s : ℕ} {ζ : ℂ}

def eval (a : d → ℕ) (c : d → ℂ) (z : ℂ) := ∑ i, c i*z^(a i)

def mass (a : d → ℕ) (c : d → ℂ) : ℝ :=
  ∑ i, ∑ j, if a i = a j then (c i*conj (c j)).re else 0

def orth (x y : ℂ) (a b : ℕ) : ℝ := if a = b then (x*conj y).re else 0

theorem geo (h : IsPrimitiveRoot ζ N) (hr : r < N) (hs : s < N) :
    (∑ k ∈ range N, (ζ^r*conj (ζ^s))^k) = if r = s then (N:ℂ) else 0 := by
  have hz := h.norm'_eq_one (by omega)
  have e := Reflection.unit (show ‖ζ^s‖ = 1 by rw [norm_pow,hz,one_pow])
  split
  · subst r; rw [e]; simp
  next ne =>
    have w : ζ^r*conj (ζ^s) ≠ 1 := by
      intro u
      apply ne (h.pow_inj hr hs _)
      rw [← mul_one (ζ^r),← e, mul_left_comm, u, mul_one]
    apply (mul_eq_zero.mp (show (∑ k ∈ range N, (ζ^r*conj (ζ^s))^k) *
        (ζ^r*conj (ζ^s)-1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr w)
    rw [geom_sum_mul,mul_pow,← map_pow,← pow_mul,← pow_mul,mul_comm r N,
      mul_comm s N,pow_mul,pow_mul,h.pow_eq_one,one_pow,one_pow,map_one,one_mul,sub_self]

theorem orthogonal (h : IsPrimitiveRoot ζ N) (hr : r < N) (hs : s < N) (x y z : ℂ)
    (hz : ‖z‖ = 1) :
    (∑ k ∈ range N, ((x*(z*ζ^k)^r)*conj (y*(z*ζ^k)^s)).re) =
       N*(if r = s then (x*conj y).re else 0) := by
  rw [← Complex.re_sum]
  have e (k : ℕ) : (x*(z*ζ^k)^r)*conj (y*(z*ζ^k)^s) =
      (x*conj y*(z^r*conj (z^s)))*(ζ^r*conj (ζ^s))^k := by
    rw [mul_pow,mul_pow,mul_pow,← pow_mul ζ k,← pow_mul ζ k,mul_comm k r,mul_comm k s,
      pow_mul,pow_mul]
    simp only [map_mul,map_pow]
    ring
  simp only [e,← Finset.mul_sum,geo h hr hs]
  split
  next eq =>
    subst r
    rw [Reflection.unit (show ‖z^s‖ = 1 by rw [norm_pow,hz,one_pow])]
    simp [mul_comm]
  simp

theorem average (h : IsPrimitiveRoot ζ N) (a : d → ℕ) (c : d → ℂ)
    (small : ∀ i, a i < N) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ k ∈ range N, ‖eval a c (z*ζ^k)‖^2) = N*mass a c := by
  unfold eval mass
  have ex (f : d → ℂ) : ‖∑ i, f i‖^2 = ∑ i, ∑ j, (f i * conj (f j)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
    exact sum_comm
  simp only [ex]
  rw [sum_comm]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => orthogonal h (small i) (small j) (c i) (c j) z hz

theorem high (a : d → ℕ) (c : d → ℂ) (n : 0 < N) (small : ∀ i, a i < N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖eval a c z‖^2 ≤ N*mass a c := by
  rw [← average (Complex.isPrimitiveRoot_exp N n.ne') a c small hz]
  simpa using single_le_sum
    (f := fun k => ‖eval a c (z*(Complex.exp (2 * ↑Real.pi * Complex.I / (N:ℂ)))^k)‖^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr n)

def both (a : d → ℕ) (b : e → ℕ) (i : d × e) := a i.1 + b i.2
def times (c : d → ℂ) (f : e → ℂ) (i : d × e) := c i.1 * f i.2

theorem together (a : d → ℕ) (c : d → ℂ) (b : e → ℕ) (f : e → ℂ) (z : ℂ) :
    eval (both a b) (times c f) z = eval a c z * eval b f z := by
  unfold eval
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum,both,times,pow_add]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem frobenius (a : d → ℕ) (c : d → ℂ) (inj : Function.Injective a) :
    mass a c = ∑ i, ‖c i‖^2 := by
  classical
  unfold mass
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [ite_eq_left rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  · exact fun j _ ne => ite_eq_right (fun e => ne (inj e.symm))
  simp

theorem constant (a : d → ℕ) (c : d → ℂ) (i : d) (one : c i = 1)
    (only : ∀ j, a i = a j → i = j) :
    1 ≤ mass a c := by
  classical
  let q := fun x => a x
  let S := univ.image q
  have eq : mass a c = ∑ n ∈ S, ‖∑ x with a x = n, c x‖^2 := by
    have g : ∀ x ∈ univ, a x ∈ S := fun x _ => mem_image_of_mem q (mem_univ x)
    unfold mass
    rw [← Finset.sum_fiberwise_of_maps_to g]
    refine sum_congr rfl fun n _ => ?_
    rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,
      map_sum,sum_mul,Complex.re_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_sum,Complex.re_sum,Finset.sum_filter]
    simp only [(mem_filter.mp hj).2,eq_comm]
  have h : (∑ x with a x = a i, c x) = 1 := by
    rw [sum_eq_single i]
    · exact one
    · exact fun j hj ne => (ne (only j (mem_filter.mp hj).2.symm).symm).elim
    simp
  rw [eq]
  simpa [h] using single_le_sum
    (f := fun n => ‖∑ x with a x = n, c x‖^2)
    (fun _ _ => sq_nonneg _) (show a i ∈ S from mem_image_of_mem q (mem_univ i))

variable [DecidableEq d]

def extra (a : d → ℕ) (c : d → ℂ) (b : e → ℕ) (f : e → ℂ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, if a i + b j = a k + b l ∧ i ≠ k then
    (c i*f j*conj (c k*f l)).re else 0

theorem splitting (a : d → ℕ) (c : d → ℂ) (b : e → ℕ) (f : e → ℂ)
    (inj : Function.Injective a) :
    mass (both a b) (times c f) = mass a c*mass b f+extra a c b f := by
  classical
  rw [frobenius a c inj]
  unfold mass extra
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [Fintype.sum_prod_type,both,times,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Fintype.sum_ite_eq i (fun _ => ∑ l, ‖c i‖ ^ 2 *
    if b j = b l then (f j*conj (f l)).re else 0)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : i = k
  · subst k
    simp only [add_right_inj,ne_eq,not_true_eq_false,and_false,ite_false,sum_const_zero,add_zero]
    refine sum_congr rfl fun l _ => ?_
    split
    · rw [map_mul,show c i*f j*(conj (c i)*conj (f l)) = c i*conj (c i)*(f j*conj (f l)) by ring,
        Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    simp
  simp [h]

omit [Fintype ι] in
theorem conjugate {M : Matrix ι ι ℂ} (h : M.PosSemidef) :
    (Matrix.of fun i j => conj (M i j)).PosSemidef := by
  convert h.conjTranspose.transpose using 1
  rfl

theorem positive (a : d → ℕ) (c : d → Matrix ι ι ℂ)
    (b : e → ℕ) (f : e → Matrix ι ι ℂ)
    (hc : ∀ i, (c i).PosSemidef) (hf : ∀ i, (f i).PosSemidef) :
    (Matrix.of fun x y => extra a (fun i => c i x y) b (fun j => f j x y)).PosSemidef := by
  classical
  let g (i : d) (j : e) (k : d) (l : e) : Matrix ι ι ℝ :=
    Matrix.of fun x y => (c i x y * f j x y * conj (c k x y * f l x y)).re
  have v : (Matrix.of fun x y => extra a (fun i => c i x y) b (fun j => f j x y)) =
      ∑ i, ∑ j, ∑ k, ∑ l, if a i + b j = a k + b l ∧ i ≠ k then g i j k l else 0 := by
    ext x y
    simp only [Matrix.of_apply,extra,Matrix.sum_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    split <;> rfl
  rw [v]
  refine Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun j _ =>
    Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_sum _ fun l _ => ?_
  split
  · exact PhasePair.real_psd (((hc i).hadamard (hf j)).hadamard
      (conjugate ((hc k).hadamard (hf l))))
  exact PosSemidef.zero


theorem sign (a : d → ℕ) (c : d → ℂ) (b : e → ℕ) (f : e → ℂ) (inj : Function.Injective a)
    (n : 0 < N) (sm : ∀ i j, a i+b j < N)
    (sa : ∀ i, a i < N) (sb : ∀ i, b i < N)
    (ma : 1 ≤ mass a c) (mb : 1 ≤ mass b f)
    (test : ∀ z : ℂ, ‖z‖ = 1 →
      ‖eval a c z‖^2 ≤ mass a c/4 ∨ ‖eval b f z‖^2 ≤ mass b f/4) :
    1 + 2*extra a c b f ≤ 0 := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / (N:ℂ))
  have root : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N n.ne'
  have h (k : ℕ) :
      4 * ‖eval (both a b) (times c f) (1*ζ^k)‖^2 ≤
        mass a c * ‖eval b f (1*ζ^k)‖^2 + mass b f * ‖eval a c (1*ζ^k)‖^2 := by
    have w : ‖1*ζ^k‖ = 1 := by rw [one_mul,norm_pow,root.norm'_eq_one n.ne',one_pow]
    rw [together,norm_mul,mul_pow]
    rcases test _ w with l | l
    · have e := mul_le_mul_of_nonneg_right l (sq_nonneg ‖eval b f (1*ζ^k)‖)
      linarith [mul_nonneg (show 0 ≤ mass b f by linarith) (sq_nonneg ‖eval a c (1*ζ^k)‖)]
    have e := mul_le_mul_of_nonneg_right l (sq_nonneg ‖eval a c (1*ζ^k)‖)
    linarith [mul_nonneg (show 0 ≤ mass a c by linarith) (sq_nonneg ‖eval b f (1*ζ^k)‖)]
  have z := Finset.sum_le_sum (s := range N) (fun k _ => h k)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    average root (both a b) (times c f) (fun p => sm p.1 p.2) norm_one,
    average root _ _ sb norm_one,average root _ _ sa norm_one,splitting _ _ _ _ inj] at z
  have w : (0:ℝ) < N := by exact_mod_cast n
  have l : mass a c * mass b f + 2*extra a c b f ≤ 0 := by
    apply le_of_mul_le_mul_left _ w
    linarith only [z]
  linarith only [l,one_le_mul_of_one_le_of_one_le ma mb]

theorem price (a : d → ℕ) (c : d → ℂ) (b : e → ℕ) (f : e → ℂ)
    {C F : ℝ} (u : ∀ i, ‖c i‖ ≤ C) (v : ∀ j, ‖f j‖ ≤ F) :
    extra a c b f ≤ ((Fintype.card d:ℝ)*Fintype.card e*(C*F))^2 := by
  unfold extra
  have l (i : d) (j : e) : ‖c i*f j‖ ≤ C*F := by
    rw [norm_mul]
    exact mul_le_mul (u i) (v j) (norm_nonneg _) ((norm_nonneg _).trans (u i))
  have hi (i : d) (j : e) (k : d) (m : e) :
      (if a i+b j = a k+b m ∧ i ≠ k then (c i*f j*conj (c k*f m)).re else 0) ≤ (C*F)^2 := by
    split
    · refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,Complex.norm_conj,pow_two]
      exact mul_le_mul (l i j) (l k m) (norm_nonneg _) ((norm_nonneg _).trans (l i j))
    exact sq_nonneg _
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => sum_le_sum
    (fun k _ => sum_le_sum (fun m _ => hi i j k m))))).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Growth.CircleEnergy
end

/- Growth project. One positive definite comparison for antipodal spectra.
   Apache-2.0.

   The eigenvalues need only be close to a set stable under negation.
   The sign test does not depend on the order or on which roots are
   paired. Multiplicities of opposite roots may differ.
-/

@[expose] public noncomputable section
namespace Growth.Antipode
open Finset Matrix CircleEnergy SymmetricTrace
open PhasePair (rel table ec)
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix
set_option maxHeartbeats 900000

structure Plan (D L : ℕ) (ρ b δ T : ℝ) : Prop where
  r0 : 0 ≤ ρ
  r1 : ρ ≤ 1
  b1 : b ≤ 1
  sep : 2*b ≤ δ
  pay : 40*b ≤ T*δ^2
  safe : 0 ≤ T
  count : D*T ≤ 1/2
  roots : D*δ ≤ 1/2
  thin : 4*((D:ℝ)+1)^2*δ ≤ 1/2
  reflect : (32*T)^2*(D+2*(L:ℝ)+1) ≤ 1/4
  approx : (3^D+((L:ℝ)+1)^D*2^D)*ρ^(L+1) ≤ 1/2

variable {ι d E : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D L : ℕ} {ρ b δ T : ℝ}

abbrev Index (L : ℕ) := Fin (L+1)
abbrev Label (L : ℕ) := Index L × Index L

def idn {L : ℕ} (j : Index L) := j.val
def total {L : ℕ} : Label L → ℕ := both idn idn
def e (M : Matrix d d ℂ) (j : Index (Fintype.card d)) := ec M j.val
def h (M : Matrix d d ℂ) (ρ : ℝ) (j : Index L) := complete j.val M * (ρ:ℂ)^j.val
def H (M : Matrix d d ℂ) (L : ℕ) (ρ : ℝ) (j : Label L) := times (h M ρ) (h M ρ) j

def score (L : ℕ) (ρ : ℝ) (M : Matrix d d ℂ) :=
  extra idn (e M) total (H M L ρ)

def support (b δ ρ : ℝ) (M : Matrix d d ℂ) : Prop :=
  ∃ (A B : Matrix d d ℂ) (f u : d → ℂ),
    B*A = 1 ∧ M = A*diagonal u*B ∧ (∀ i, ‖u i‖ ≤ 1) ∧
    (∀ i, ‖f i‖ = 1) ∧ (∀ i, ‖f i-u i*(ρ:ℂ)‖ ≤ b) ∧
    ∀ i, ∃ j, ∃ w : ℂ, 1+u j*w = 0 ∧ ‖w-conj (f i)‖ ≤ δ

theorem exterior_wave (M : Matrix d d ℂ) (z : ℂ) :
    CircleEnergy.eval idn (e M) z = Reflection.wave (ec M) (Fintype.card d) z :=
  Fin.sum_univ_eq_sum_range (fun j => ec M j*z^j) _

theorem wave (M : Matrix d d ℂ) (ρ : ℝ) (L : ℕ) (z : ℂ) :
    CircleEnergy.eval total (H M L ρ) z = (PoleExpansion.part M L ((ρ:ℂ)*z))^2 := by
  rw [total,show H M L ρ = times (h M ρ (L := L)) (h M ρ (L := L)) by rfl,together,← sq]
  congr 1
  unfold CircleEnergy.eval PoleExpansion.part
  rw [← Fin.sum_univ_eq_sum_range (fun n => complete n M*((ρ:ℂ)*z)^n)]
  exact sum_congr rfl fun i _ => by simp [h,idn,mul_pow,mul_assoc]

theorem nonzeroE (M : Matrix d d ℂ) : 1 ≤ mass idn (e M) :=
  constant idn (e M) ⟨0,Nat.zero_lt_succ _⟩ (PhasePair.ec_zero M) (fun _ eq => Fin.ext eq)

theorem nonzeroH (M : Matrix d d ℂ) : 1 ≤ mass total (H M L ρ) := by
  let i : Index L := ⟨0, Nat.zero_lt_succ _⟩
  refine constant total (H M L ρ) (i,i) ?_ ?_
  · simp [H,times,h,i,PoleExpansion.complete_zero]
  rintro ⟨x,y⟩ he
  change 0+0 = x.val+y.val at he
  exact Prod.ext (Fin.ext (by change 0 = x.val; omega)) (Fin.ext (by change 0 = y.val; omega))

theorem side (M : Matrix d d ℂ) (i : ℕ) (hi : i ≤ Fintype.card d) :
    ‖ec M i‖ ≤ Real.sqrt (mass idn (e M)) := by
  have h : ‖ec M i‖^2 ≤ mass idn (e M) := by
    rw [frobenius idn _ (fun _ _ e => Fin.ext e)]
    exact single_le_sum (f := fun j => ‖e M j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ (⟨i,Nat.lt_succ_of_le hi⟩ : Index (Fintype.card d)))
  exact Real.le_sqrt_of_sq_le h

theorem short (A B : Matrix d d ℂ) (u : d → ℂ) (eq : B*A = 1)
    {x z w : ℂ} (j : d) (p : Plan (Fintype.card d) L ρ b δ T) (hx : ‖x‖ = 1)
    (hz : ‖z‖ = 1) (root : 1+u j*w = 0) (cl : ‖w-conj x‖ ≤ δ)
    (hit : ‖1-x*z‖ ≤ δ) :
    ‖CircleEnergy.eval idn (e (A*diagonal u*B)) z‖^2 ≤ mass idn (e (A*diagonal u*B))/4 := by
  let M := A*diagonal u*B
  have r : Reflection.wave (ec M) (Fintype.card d) w = 0 := by
    unfold Reflection.wave M
    rw [PoleExpansion.determinant A B u eq w]
    exact prod_eq_zero (mem_univ j) root
  have l := Reflection.inside _ (side M) hx hz r cl hit p.roots
  have h : ‖Reflection.wave (ec M) (Fintype.card d) z‖ ≤ Real.sqrt (mass idn (e M))/2 := by
    refine l.trans ?_
    linarith only [mul_le_mul_of_nonneg_right p.thin (Real.sqrt_nonneg (mass idn (e M)))]
  rw [exterior_wave]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [div_pow,Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 1).trans (nonzeroE M))]
  norm_num [M]

theorem horizon (j : Label L) : total j < D+2*L+1 := by
  have h := j.1.isLt
  have g := j.2.isLt
  unfold total both idn
  omega

theorem far [Nonempty d] (A B : Matrix d d ℂ) (f u : d → ℂ) (eq : B*A = 1)
    (hf : ∀ i, ‖f i‖ = 1) (hu : ∀ i, ‖u i‖ ≤ 1)
    (cl : ∀ i, ‖f i-u i*(ρ:ℂ)‖ ≤ b)
    {z : ℂ} (p : Plan (Fintype.card d) L ρ b δ T) (hz : ‖z‖ = 1)
    (miss : ∀ i, δ ≤ ‖1-f i*z‖) :
    ‖CircleEnergy.eval total (H (A*diagonal u*B) L ρ) z‖^2 ≤ mass total (H (A*diagonal u*B) L ρ)/4 := by
  let M := A*diagonal u*B
  let F := fun t => PoleExpansion.part M L ((ρ:ℂ)*t)
  let n := Fintype.card d+2*L+1
  let q := mass total (H M L ρ)
  have approx (a : ℂ) (ha : ‖a‖ = 1) :
      ‖F a*(∏ i, (1-u i*(ρ:ℂ)*a))-1‖ ≤ 1/2 := by
    have l : ‖(ρ:ℂ)*a‖ ≤ ρ := by simp [ha,abs_of_nonneg p.r0]
    simp only [mul_assoc]
    exact (PoleExpansion.approximation p.r0 p.r1 A B eq u hu l L).trans p.approx
  have hi (a : ℂ) (ha : ‖a‖ = 1) : ‖F a‖^4 ≤ n*q := by
    have h := high total (H M L ρ) (by unfold n; omega : 0 < n) horizon ha
    rw [wave,norm_pow,← pow_mul,show 2*2=4 by decide] at h
    exact h
  have v := Reflection.away f (fun i => u i*(ρ:ℂ)) F hf cl p.b1 hz miss p.sep
    p.pay p.safe p.count approx hi
  rw [wave,norm_pow,← pow_mul,show 2*2=4 by decide]
  refine v.trans ?_
  have a : (32*T)^2*(n:ℝ) ≤ 1/4 := by exact_mod_cast p.reflect
  have pos : 0 ≤ q := zero_le_one.trans (nonzeroH M)
  change _ ≤ q/4
  linarith only [mul_le_mul_of_nonneg_right a pos]

theorem sign [Nonempty d] (M : Matrix d d ℂ)
    (p : Plan (Fintype.card d) L ρ b δ T) (spec : support b δ ρ M) :
    1 + 2*score L ρ M ≤ 0 := by
  obtain ⟨A,B,f,u,eq,rfl,hu,hf,cl,near⟩ := spec
  let n := Fintype.card d+2*L+1
  apply CircleEnergy.sign idn _ total _ (fun _ _ h => Fin.ext h) (by unfold n; omega : 0 < n)
    _ _ horizon (nonzeroE _) (nonzeroH _)
  · intro z hz
    by_cases v : ∀ i, δ ≤ ‖1-f i*z‖
    · exact Or.inr (far A B f u eq hf hu cl p hz v)
    push Not at v
    obtain ⟨i,hi⟩ := v
    obtain ⟨j,w,r,s⟩ := near i
    exact Or.inl (short A B u eq j p (hf i) hz r s hi.le)
  · intro i j
    have a := i.isLt
    have b' := j.1.isLt
    have c := j.2.isLt
    unfold n idn total both idn
    omega
  intro i
  have v := i.isLt
  unfold n idn
  omega

theorem positive (v : ι → d → E) (r : 0 ≤ ρ) (L : ℕ) :
    (Matrix.of fun i j => 2*score L ρ (rel v i j)).PosSemidef := by
  let x (k : Index (Fintype.card d)) := table v k.val
  let y (k : Index L) : Matrix ι ι ℂ := Matrix.of fun i j => h (rel v i j) ρ k
  let z (k : Label L) := y k.1 ⊙ y k.2
  have yp (k : Index L) : (y k).PosSemidef := by
    convert (SymmetricTrace.positive k.val v).smul
      (pow_nonneg (show (0:ℂ) ≤ ρ by exact_mod_cast r) k.val) using 1
    ext i j
    simp only [y,h,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]
  have a := CircleEnergy.positive idn x total z (fun k => PhasePair.table_psd _ _)
    (fun k => (yp _).hadamard (yp _))
  convert a.smul (by norm_num : (0:ℝ) ≤ 2) using 1
  apply Matrix.ext
  intro i j
  rfl

def fee (D L : ℕ) : ℝ :=
  1+2*(((D:ℝ)+1)*((L:ℝ)+1)^2*(2^D*((L:ℝ)+1)^(2*D)))^2

theorem bound (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i))
    (r : 0 ≤ ρ) (r1 : ρ ≤ 1) (L : ℕ) (i j : ι) :
    1+2*score L ρ (rel v i j) ≤ fee (Fintype.card d) L := by
  let D := Fintype.card d
  have u (s : Index D) : ‖e (rel v i j) s‖ ≤ (2:ℝ)^D :=
    PhasePair.table_bound v on s.val i j
  have a (s : Index L) : ‖h (rel v i j) ρ s‖ ≤ ((L:ℝ)+1)^D := by
    unfold h
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r r1)).trans ?_
    refine (SymmetricTrace.bound s.val v on i j).trans ?_
    have le := Nat.le_of_lt_succ s.isLt
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.add_le_add_right le 1
  have w (s : Label L) : ‖H (rel v i j) L ρ s‖ ≤ ((L:ℝ)+1)^(2*D) := by
    unfold H times
    rw [norm_mul,mul_comm 2 D,pow_mul,pow_two]
    exact mul_le_mul (a _) (a _) (norm_nonneg _) (by positivity)
  have q := CircleEnergy.price idn _ total _ u w
  simp only [Label,Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
    Nat.cast_pow,← pow_two] at q
  exact add_le_add_right (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2)) _

theorem antipodal (M : Matrix d d ℂ) (r1 : ρ ≤ 1)
    (cl : 1-ρ ≤ b) (d0 : 0 ≤ δ)
    (A B : Matrix d d ℂ) (eq : B*A = 1) (u : d → ℂ) (mat : M = A*diagonal u*B)
    (hu : ∀ i, ‖u i‖ = 1) (neg : ∀ i, ∃ j, u j = -u i) :
    support b δ ρ M := by
  refine ⟨A,B,u,u,eq,mat,fun i => (hu i).le,hu,?_,?_⟩
  · intro i
    rw [← mul_one (u i),mul_assoc,one_mul,← mul_sub,norm_mul,hu,one_mul,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr r1)]
    exact cl
  intro i
  obtain ⟨j,hj⟩ := neg i
  refine ⟨j,conj (u i),?_,by simpa using d0⟩
  rw [hj,neg_mul,Reflection.unit (hu i),add_neg_cancel]

theorem rounding (p : Plan (Fintype.card d) L ρ b δ T)
    (M A B : Matrix d d ℂ) (f u : d → ℂ)
    (eq : B*A = 1) (mat : M = A*diagonal u*B)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hf : ∀ i, ‖f i‖ = 1)
    (neg : ∀ i, ∃ j, f j = -f i)
    {ε : ℝ} (low : ε ≤ 1/2) (pr : ε+(1-ρ) ≤ b)
    (cl : ∀ i, ‖f i-u i‖ ≤ ε) : support b δ ρ M := by
  refine ⟨A,B,f,u,eq,mat,hu,hf,?_,?_⟩
  · intro i
    rw [show f i-u i*(ρ:ℂ)= (f i-u i) + u i*((1:ℂ)-ρ) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (cl i) ?_).trans pr)
    rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.r1)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr p.r1) (hu i)
  intro i
  obtain ⟨j,hj⟩ := neg i
  have lj : 1/2 ≤ ‖u j‖ := by linarith only [low,hf j,norm_sub_norm_le (f j) (u j),cl j]
  have ne : u j ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨j,-(u j)⁻¹,by rw [mul_neg,mul_inv_cancel₀ ne,add_neg_cancel],?_⟩
  have h : ‖u j‖ * ‖-(u j)⁻¹-conj (f i)‖ ≤ ε := by
    rw [← norm_mul,mul_sub,mul_neg,mul_inv_cancel₀ ne,
      show -(1:ℂ) = f j*conj (f i) by rw [hj,neg_mul,Reflection.unit (hf i)],
      ← sub_mul,norm_mul,Complex.norm_conj,hf,mul_one]
    exact cl j
  linarith only [mul_le_mul_of_nonneg_right lj (norm_nonneg (-(u j)⁻¹-conj (f i))),h,p.sep,p.r1,pr]

end Growth.Antipode
end

/- Growth project. December 2026. Apache-2.0.
   Comparing the two masses while retaining the diagonal summands. -/

@[expose] public noncomputable section
namespace Growth.MassComparison
open Finset Matrix CircleEnergy Antipode
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix
set_option maxHeartbeats 750000

variable {ι d f : Type*} [Fintype ι] [Fintype d] [Fintype f] {N : ℕ}

theorem nonneg (a : d → ℕ) (c : d → ℂ)
    (n : 0 < N) (sa : ∀ i, a i < N) : 0 ≤ mass a c := by
  have q := high a c n sa (z := 1) norm_one
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans q) (by positivity)

theorem mass_positive (a : d → ℕ) (c : d → Matrix ι ι ℂ)
    (hc : ∀ i, (c i).PosSemidef) :
    (Matrix.of fun x y => mass a (fun i => c i x y)).PosSemidef := by
  let g (i k : d) : Matrix ι ι ℝ :=
    Matrix.of fun x y => (c i x y * conj (c k x y)).re
  have v : (Matrix.of fun x y => mass a (fun i => c i x y)) =
      ∑ i, ∑ k, if a i = a k then g i k else 0 := by
    ext x y
    simp only [Matrix.of_apply,mass,Matrix.sum_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    split <;> rfl
  rw [v]
  refine Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun k _ => ?_
  split
  · exact PhasePair.real_psd ((hc i).hadamard (conjugate (hc k)))
  exact PosSemidef.zero

theorem height (a : d → ℕ) (c : d → ℂ) {C : ℝ} (u : ∀ i, ‖c i‖ ≤ C) :
    mass a c ≤ ((Fintype.card d:ℝ)*C)^2 := by
  have h (i j : d) : (if a i = a j then (c i * conj (c j)).re else 0) ≤ C^2 := by
    split
    · refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,Complex.norm_conj,pow_two]
      exact mul_le_mul (u i) (u j) (norm_nonneg _) ((norm_nonneg _).trans (u i))
    exact sq_nonneg _
  unfold mass
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem small_mass (a : d → ℕ) (c : d → ℂ) (b : f → ℕ) (v : f → ℂ)
    (n : 0 < N) (sm : ∀ i j, a i+b j < N)
    (sa : ∀ i, a i < N) (sb : ∀ i, b i < N)
    (ma : 0 ≤ mass a c) (mb : 0 ≤ mass b v)
    (R : ℝ) (test : ∀ z : ℂ, ‖z‖ = 1 →
      4*R*‖eval a c z‖^2 ≤ mass a c ∨ 4*R*‖eval b v z‖^2 ≤ mass b v) :
    2*R*mass (both a b) (times c v) ≤ mass a c*mass b v := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / (N:ℂ))
  have root : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N n.ne'
  have h (k : ℕ) :
      4*R * ‖eval (both a b) (times c v) (1*ζ^k)‖^2 ≤
        mass a c * ‖eval b v (1*ζ^k)‖^2 + mass b v * ‖eval a c (1*ζ^k)‖^2 := by
    have w : ‖1*ζ^k‖ = 1 := by rw [one_mul,norm_pow,root.norm'_eq_one n.ne',one_pow]
    rw [together,norm_mul,mul_pow]
    rcases test _ w with l | l
    · rw [← mul_assoc]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right l (sq_nonneg _))
        (mul_nonneg mb (sq_nonneg _))
    rw [mul_comm (‖eval a c (1*ζ^k)‖^2), ← mul_assoc]
    exact le_add_of_nonneg_of_le (mul_nonneg ma (sq_nonneg _))
      (mul_le_mul_of_nonneg_right l (sq_nonneg _))
  have z := Finset.sum_le_sum (s := range N) (fun k _ => h k)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    average root (both a b) (times c v) (fun p => sm p.1 p.2) norm_one,
    average root _ _ sb norm_one,average root _ _ sa norm_one] at z
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast n)
  linarith only [z]


theorem ceiling (a : d → ℕ) (c : d → ℂ) (b : f → ℕ) (v : f → ℂ)
    (n : 0 < N) (sm : ∀ i j, a i+b j < N)
    {D : ℕ} (s : 0 < D) (sa : ∀ i, a i < D) (sb : ∀ i, b i < N) :
    mass (both a b) (times c v) ≤ D*(mass a c*mass b v) := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / (N:ℂ))
  have root : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N n.ne'
  have h (k : ℕ) :
      ‖eval (both a b) (times c v) (1*ζ^k)‖^2 ≤
        (D*mass a c)*‖eval b v (1*ζ^k)‖^2 := by
    have w : ‖1*ζ^k‖ = 1 := by rw [one_mul,norm_pow,root.norm'_eq_one n.ne',one_pow]
    rw [together,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (high a c s sa w) (sq_nonneg _)
  have z := Finset.sum_le_sum (s := range N) (fun k _ => h k)
  rw [← mul_sum, average root (both a b) (times c v) (fun p => sm p.1 p.2) norm_one,
    average root _ _ sb norm_one] at z
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast n)
  linarith only [z]


open PhasePair (rel table ec)
variable [DecidableEq d]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : ℕ} {ρ : ℝ}
def joined (L : ℕ) (ρ : ℝ) (M : Matrix d d ℂ) :=
  mass (both idn total) (times (e M) (H M L ρ))

def separate (L : ℕ) (ρ : ℝ) (M : Matrix d d ℂ) :=
  mass idn (e M)*mass total (H M L ρ)

theorem base (M : Matrix d d ℂ) : 1 ≤ separate L ρ M :=
  one_le_mul_of_one_le_of_one_le (nonzeroE M) (nonzeroH M)

omit [DecidableEq d] in
theorem grid (x : Index (Fintype.card d)) (y : Label L) :
    idn x + total y < Fintype.card d + 2*L + 1 := by
  have a := x.isLt
  have b := y.1.isLt
  have c := y.2.isLt
  unfold idn total both idn
  omega

theorem both_sides (M : Matrix d d ℂ) :
    0 ≤ joined L ρ M ∧
    joined L ρ M ≤ (Fintype.card d+1:ℝ)*separate L ρ M := by
  let N := Fintype.card d + 2*L + 1
  have n : 0 < N := Nat.succ_pos _
  refine ⟨nonneg _ _ n (fun p => grid p.1 p.2),?_⟩
  simpa only [Nat.cast_succ,joined,separate] using ceiling idn (e M) total (H M L ρ)
    n grid (Nat.succ_pos (Fintype.card d)) (fun i => i.isLt) horizon

theorem difference (M : Matrix d d ℂ) :
    joined L ρ M = separate L ρ M + score L ρ M :=
  splitting idn _ total _ (fun _ _ h => Fin.ext h)

theorem comparison (v : ι → d → E) (r : 0 ≤ ρ) (L : ℕ) :
    (Matrix.of fun i j => separate L ρ (rel v i j)).PosSemidef ∧
    (Matrix.of fun i j => joined L ρ (rel v i j) - separate L ρ (rel v i j)).PosSemidef := by
  let x (k : Index (Fintype.card d)) := table v k.val
  let y (k : Index L) : Matrix ι ι ℂ := Matrix.of fun i j => h (rel v i j) ρ k
  let z (k : Label L) := y k.1 ⊙ y k.2
  have yp (k : Index L) : (y k).PosSemidef := by
    convert (SymmetricTrace.positive k.val v).smul
      (pow_nonneg (show (0:ℂ) ≤ ρ by exact_mod_cast r) k.val) using 1
    ext i j
    simp only [y,h,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]
  have pr := mass_positive idn x (fun k => PhasePair.table_psd _ _)
  have ps := mass_positive total z (fun k => (yp k.1).hadamard (yp k.2))
  refine ⟨pr.hadamard ps,?_⟩
  simp only [difference, add_sub_cancel_left]
  exact CircleEnergy.positive idn x total z (fun k => PhasePair.table_psd _ _)
    (fun k => (yp _).hadamard (yp _))

theorem total_bound (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i))
    (r : 0 ≤ ρ) (r1 : ρ ≤ 1) (L : ℕ) (i j : ι) :
    joined L ρ (rel v i j) ≤ fee (Fintype.card d) L := by
  let D := Fintype.card d
  have u (s : Index D) : ‖e (rel v i j) s‖ ≤ (2:ℝ)^D :=
    PhasePair.table_bound v on s.val i j
  have a (s : Index L) : ‖h (rel v i j) ρ s‖ ≤ ((L:ℝ)+1)^D := by
    unfold h
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r r1)).trans ?_
    refine (SymmetricTrace.bound s.val v on i j).trans ?_
    have le := Nat.le_of_lt_succ s.isLt
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.add_le_add_right le 1
  have w (s : Label L) : ‖H (rel v i j) L ρ s‖ ≤ ((L:ℝ)+1)^(2*D) := by
    unfold H times
    rw [norm_mul,mul_comm 2 D,pow_mul,pow_two]
    exact mul_le_mul (a _) (a _) (norm_nonneg _) (by positivity)
  have h := height (both idn total) (times (e (rel v i j)) (H (rel v i j) L ρ))
    (C := 2^D*((L:ℝ)+1)^(2*D))
    (fun k => by
      rw [times,norm_mul]
      exact mul_le_mul (u _) (w _) (norm_nonneg _) (by positivity))
  simp only [Label,Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul] at h
  apply h.trans
  simp only [D,fee]
  linarith only [sq_nonneg (((Fintype.card d:ℝ)+1)*((L:ℝ)+1)^2*
    (2^(Fintype.card d)*((L:ℝ)+1)^(2*Fintype.card d)))]

end Growth.MassComparison
end

/- Growth project. A signed kernel at all small orders.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ResidueKernel
open Finset Matrix CircleEnergy
open PhasePair (rel)
open Antipode (Index h)
open PoleExpansion (part)
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix
set_option maxHeartbeats 850000
variable {ι d E l : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [Fintype l]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L q J : ℕ} {ρ : ℝ}

def residue (q : ℕ) (j : Index L) := j.val % q

def bucket (q L : ℕ) (ρ : ℝ) (M : Matrix d d ℂ) :=
  mass (residue (L := L) q) (h M ρ)

def kernel (J L : ℕ) (ρ : ℝ) (M : Matrix d d ℂ) : ℝ :=
  ∑ i ∈ range J, (bucket 1 L ρ M - bucket (i+1) L ρ M)

def price (J L d : ℕ) : ℝ := 1 + J * (((L:ℝ)+1) * ((L:ℝ)+1)^d)^2

theorem gap_psd (a : l → ℕ) (c : l → Matrix ι ι ℂ)
    (hc : ∀ i, (c i).PosSemidef) :
    (Matrix.of fun x y => mass (fun _ => 0) (fun i => c i x y)
      - mass a (fun i => c i x y)).PosSemidef := by
  let g (i k : l) : Matrix ι ι ℝ :=
    Matrix.of fun x y => (c i x y * conj (c k x y)).re
  have v : (Matrix.of fun x y => mass (fun _ => 0) (fun i => c i x y)
      - mass a (fun i => c i x y)) =
      ∑ i, ∑ k, if a i = a k then 0 else g i k := by
    ext x y
    simp only [Matrix.of_apply,mass,Matrix.sum_apply,ite_true]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases e : a i = a k <;> simp [e,g]
  rw [v]
  refine Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun k _ => ?_
  split
  · exact PosSemidef.zero
  exact PhasePair.real_psd ((hc i).hadamard (CircleEnergy.conjugate (hc k)))

theorem bucket_psd (v : ι → d → E) (r : 0 ≤ ρ) (L q : ℕ) :
    (Matrix.of fun x y => bucket 1 L ρ (rel v x y) - bucket q L ρ (rel v x y)).PosSemidef := by
  let y (k : Index L) := Matrix.of fun i j => h (rel v i j) ρ k
  have yp (k : Index L) : (y k).PosSemidef := by
    convert (SymmetricTrace.positive k.val v).smul
      (pow_nonneg (show (0:ℂ) ≤ ρ by exact_mod_cast r) k.val) using 1
    ext i j
    simp only [y,h,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]
  have e : residue (L := L) 1 = fun _ => 0 := by funext x; exact Nat.mod_one _
  unfold bucket
  rw [e]
  exact gap_psd _ _ yp

theorem positive (v : ι → d → E) (r : 0 ≤ ρ) (J L : ℕ) :
    (Matrix.of fun x y => kernel J L ρ (rel v x y)).PosSemidef := by
  have e : (Matrix.of fun x y => kernel J L ρ (rel v x y)) =
      ∑ i ∈ range J, Matrix.of fun x y =>
        bucket 1 L ρ (rel v x y) - bucket (i+1) L ρ (rel v x y) := by
    ext x y
    simp only [Matrix.of_apply,Matrix.sum_apply,kernel]
  rw [e]
  exact Matrix.posSemidef_sum _ fun i _ => bucket_psd v r L (i+1)
end Growth.ResidueKernel
end
@[expose] public noncomputable section
namespace Growth.ResidueKernel
open Finset Matrix CircleEnergy
open PhasePair (rel)
open Antipode (Index h)
open PoleExpansion (part)
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix
set_option maxHeartbeats 850000
variable {ι d E l : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [Fintype l]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L q J : ℕ} {ρ : ℝ}

theorem at_phase (M : Matrix d d ℂ) (L : ℕ) (ρ : ℝ)
    (z : ℂ) (p : z^q = 1) :
    CircleEnergy.eval (residue (L := L) q) (h M ρ) z =
      part M L ((ρ:ℂ)*z) := by
  unfold CircleEnergy.eval part
  rw [← Fin.sum_univ_eq_sum_range (fun n => SymmetricTrace.complete n M*((ρ:ℂ)*z)^n)]
  exact sum_congr rfl fun i _ => by
    rw [residue,← pow_eq_pow_mod i.val p]
    simp only [h,mul_pow,mul_assoc]

theorem at_one (M : Matrix d d ℂ) (L : ℕ) (ρ : ℝ) :
    bucket 1 L ρ M = ‖part M L (ρ:ℂ)‖^2 := by
  have s := CircleEnergy.average (Complex.isPrimitiveRoot_exp 1 (by decide))
    (residue (L := L) 1) (h M ρ) (fun i => Nat.mod_lt _ (by decide))
    (z := 1) norm_one
  rw [sum_range_one,pow_zero,one_mul,
      at_phase M L ρ 1 (by simp),mul_one,Nat.cast_one,one_mul] at s
  exact s.symm

theorem at_root (M : Matrix d d ℂ) (L : ℕ) (ρ : ℝ)
    (hq : 0 < q) (z : ℂ) (p : z^q = 1) (hz : ‖z‖ = 1) :
    ‖part M L ((ρ:ℂ)*z)‖^2 ≤ (q:ℝ)*bucket q L ρ M := by
  rw [← at_phase M L ρ z p]
  exact CircleEnergy.high _ _ hq (fun i => Nat.mod_lt _ hq) hz

theorem nonneg (M : Matrix d d ℂ) (L : ℕ) (ρ : ℝ)
    (hq : 0 < q) : 0 ≤ bucket q L ρ M :=
  MassComparison.nonneg _ _ hq (fun _ => Nat.mod_lt _ hq)

theorem omit_one (M : Matrix d d ℂ) (L J : ℕ) (ρ : ℝ) (hq : 0 < q) (hJ : q ≤ J) :
    kernel J L ρ M ≤ J * ‖part M L (ρ:ℂ)‖^2 - bucket q L ρ M := by
  rw [kernel,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,at_one]
  refine sub_le_sub_left ?_ _
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  exact single_le_sum (f := fun i => bucket (i+1) L ρ M)
    (fun i _ => nonneg M L ρ (Nat.succ_pos i)) (mem_range.mpr hJ)

theorem rejects (M : Matrix d d ℂ) (L J : ℕ) (ρ : ℝ) (hq : 0 < q) (hJ : q ≤ J)
    (z : ℂ) (p : z^q = 1) (hz : ‖z‖ = 1)
    (test : q * (1 + J * ‖part M L (ρ:ℂ)‖^2) ≤ ‖part M L ((ρ:ℂ)*z)‖^2) :
    1 + kernel J L ρ M ≤ 0 := by
  have w := le_of_mul_le_mul_left (test.trans (at_root M L ρ hq z p hz))
    (show 0 < (q:ℝ) by exact_mod_cast hq)
  linarith only [w,omit_one M L J ρ hq hJ]
end Growth.ResidueKernel
end
@[expose] public noncomputable section
namespace Growth.ResidueKernel
open Finset Matrix CircleEnergy
open PhasePair (rel)
open Antipode (Index h)
open PoleExpansion (part)
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix
set_option maxHeartbeats 850000
variable {ι d E l : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [Fintype l]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L q J : ℕ} {ρ : ℝ}

theorem cap (v : ι → d → E) (on : ∀ i, Orthonormal ℂ (v i))
    (r : 0 ≤ ρ) (r1 : ρ ≤ 1) (L J : ℕ) (i j : ι) :
    1 + kernel J L ρ (rel v i j) ≤ price J L (Fintype.card d) := by
  let D := Fintype.card d
  have a (s : Index L) : ‖h (rel v i j) ρ s‖ ≤ ((L:ℝ)+1)^D := by
    unfold h
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r r1)).trans ?_
    refine (SymmetricTrace.bound s.val v on i j).trans ?_
    have le := Nat.le_of_lt_succ s.isLt
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.add_le_add_right le 1
  have b := MassComparison.height (residue (L := L) 1)
    (h (rel v i j) ρ) a
  simp only [Index,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at b
  have c (k : ℕ) : bucket 1 L ρ (rel v i j) - bucket (k+1) L ρ (rel v i j)
      ≤ (((L:ℝ)+1)*((L:ℝ)+1)^D)^2 :=
    (sub_le_self _ (nonneg _ _ _ (Nat.succ_pos k))).trans b
  have e := sum_le_sum (s := range J) (fun k _ => c k)
  rw [sum_const,card_range,nsmul_eq_mul] at e
  exact add_le_add le_rfl e
end Growth.ResidueKernel
end
@[expose] public noncomputable section
namespace Growth.PhaseCounts
open Finset Matrix
open scoped ComplexConjugate ComplexOrder BigOperators
set_option maxHeartbeats 650000
variable {d : Type*} [Fintype d] {q J : ℕ} {δ : ℝ} {x ζ : ℂ}

def test (q : ℕ) (x : ℂ) : ℂ := ∑ i ∈ range q, x^i

theorem all_phases (z : IsPrimitiveRoot ζ q) (hq : 0 < q) (x : ℂ) :
    ∑ k ∈ range q, test q (x*ζ^k) = q := by
  unfold test
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr hq)]
  · simp
  intro i hi ne
  have zero := CircleEnergy.geo z (mem_range.mp hi) hq
  simp only [pow_zero,map_one,mul_one,ne,ite_false] at zero
  simp only [mul_pow, ← mul_sum]
  have flip (k : ℕ) : (ζ^k)^i = (ζ^i)^k := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  simp only [flip,zero,mul_zero]

theorem find_phase (z : IsPrimitiveRoot ζ q) (hq : 0 < q) (x : ℂ) :
    ∃ k ∈ range q, 1 ≤ ‖test q (x*ζ^k)‖ := by
  by_contra! h
  have neg := sum_lt_sum_of_nonempty
    (show (range q).Nonempty from ⟨0,mem_range.mpr hq⟩) h
  have t := lt_of_le_of_lt (norm_sum_le (range q) (fun k => test q (x*ζ^k))) neg
  rw [all_phases z hq x,sum_const,card_range,nsmul_eq_mul,mul_one] at t
  simp at t

theorem locate (z : IsPrimitiveRoot ζ q) (hq : 0 < q)
    (near : ‖1-x^q‖ ≤ δ) :
    ∃ k ∈ range q, ‖1 - x*ζ^k‖ ≤ δ := by
  obtain ⟨k,mem,hi⟩ := find_phase z hq x
  refine ⟨k,mem,?_⟩
  calc
    _ ≤ ‖test q (x*ζ^k)‖ * ‖1 - x*ζ^k‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hi
    _ = ‖1-x^q‖ := by
      rw [← norm_mul,test,geom_sum_mul_neg,mul_pow,← pow_mul,
        Nat.mul_comm k q,pow_mul,z.pow_eq_one,one_pow,mul_one]
    _ ≤ _ := near

theorem frequency (f : d → ℕ) (hq : 0 < q) (hf : ∀ i, f i ∈ range q) :
    ∃ k ∈ range q, Fintype.card d ≤ q * (univ.filter fun i => f i = k).card := by
  by_contra! h
  have a := sum_lt_sum_of_nonempty
    (show (range q).Nonempty from ⟨0,mem_range.mpr hq⟩) h
  rw [← mul_sum,sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun i _ => hf i),
    card_univ,sum_const,card_range,smul_eq_mul] at a
  exact (lt_irrefl _ a)

theorem many (f : d → ℂ) (hq : 0 < q) (near : ∀ i, ‖1-(f i)^q‖ ≤ δ) :
    ∃ z : ℂ, z^q = 1 ∧ ‖z‖ = 1 ∧
      ∃ s : Finset d, Fintype.card d ≤ q*s.card ∧ ∀ i ∈ s, ‖1-f i*z‖ ≤ δ := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / (q:ℂ))
  have p : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  choose k hk ky using fun i => locate p hq (near i)
  obtain ⟨n,_,size⟩ := frequency k hq hk
  refine ⟨ζ^n,?_,?_,_,size,?_⟩
  · rw [← pow_mul,Nat.mul_comm,pow_mul,p.pow_eq_one,one_pow]
  · rw [norm_pow,p.norm'_eq_one hq.ne',one_pow]
  · intro i hi
    rw [← (mem_filter.mp hi).2]
    exact ky i
end Growth.PhaseCounts
end
@[expose] public noncomputable section
namespace Growth.PhaseCounts
open Finset Matrix
open scoped ComplexConjugate ComplexOrder BigOperators
set_option maxHeartbeats 650000
variable {d : Type*} [Fintype d] {q J : ℕ} {δ : ℝ} {x ζ : ℂ}

def close (q : ℕ) (f : d → ℂ) :=
  univ.filter fun i => 8*(q:ℝ)*‖1-f i‖ ≤ 1

theorem near_one (x : ℂ) (hx : ‖x‖ = 1)
    (hc : 8*(q:ℝ)*‖1-x‖ ≤ 1) :
    7*(q:ℝ) ≤ 8*(test q x).re := by
  have a (i : ℕ) (hi : i ∈ range q) :
      ‖(1:ℂ)^i-x^i‖ ≤ (1:ℝ)/8 := by
    have t := Reflection.change_power 1 le_rfl
      (x := (1:ℂ)) (y := x) (by simp) hx.le i
    simp only [one_pow,mul_one] at t ⊢
    have b : (i:ℝ) ≤ (q:ℝ) := by exact_mod_cast (mem_range.mp hi).le
    exact t.trans (by linarith only [hc,mul_le_mul_of_nonneg_right b (norm_nonneg (1-x))])
  have b := sum_le_sum a
  have v := (norm_sum_le (range q) (fun i => (1:ℂ)^i-x^i)).trans b
  rw [sum_sub_distrib] at v
  have u := (Complex.re_le_norm _).trans v
  simp only [Complex.sub_re,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,
    Complex.natCast_re] at u
  unfold test
  linarith only [u]

theorem far_one (x : ℂ) (near : ‖1-x^q‖ ≤ δ)
    (small : 64*(q:ℝ)*δ ≤ 1) (hc : 1 < 8*(q:ℝ)*‖1-x‖) :
    -1 ≤ 8*(test q x).re := by
  have b : ‖test q x‖ * ‖1-x‖ ≤ δ := by
    rw [← norm_mul,test,geom_sum_mul_neg]; exact near
  have v : 8*‖test q x‖ ≤ 1 := by
    have e := mul_le_mul_of_nonneg_left b (show 0 ≤ 64*(q:ℝ) by positivity)
    have u := mul_le_mul_of_nonneg_left hc.le (norm_nonneg (test q x))
    linarith only [small,e,u]
  have s := Complex.re_le_norm (-test q x)
  rw [Complex.neg_re,norm_neg] at s
  linarith only [v,s]

theorem few (f : d → ℂ) (unit : ∀ i, ‖f i‖ = 1)
    (near : ∀ i, ‖1-(f i)^q‖ ≤ δ) (small : 64*(q:ℝ)*δ ≤ 1)
    (low : 2 * (∑ i, (test q (f i)).re) ≤ (Fintype.card d:ℝ)) :
    4 * q * (close q f).card ≤ 3 * Fintype.card d := by
  have a (i : d) (_ : i ∈ (@univ d _)) :
      (if 8*(q:ℝ)*‖1-f i‖ ≤ 1 then 7*(q:ℝ) else 0)
        ≤ 8*(test q (f i)).re+1 := by
    split
    · rename_i hc
      linarith [near_one (f i) (unit i) hc]
    · rename_i hc
      linarith [far_one (f i) (near i) small (lt_of_not_ge hc)]
  have b := sum_le_sum a
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul,mul_one] at b
  have u : 4 * (q:ℝ) * ((close q f).card:ℝ) ≤ 3 * (Fintype.card d:ℝ) := by
    unfold close
    linarith only [low,b,Nat.cast_nonneg (α := ℝ) (Fintype.card d)]
  exact_mod_cast u
end Growth.PhaseCounts
end
@[expose] public noncomputable section
namespace Growth.PoleSize
open Finset Matrix Reflection PhaseCounts
open PoleExpansion (part approximation)
open scoped ComplexConjugate ComplexOrder BigOperators
set_option maxHeartbeats 800000
variable {d : Type*} [Fintype d] {q J L D m n : ℕ}
  {δ ρ a b : ℝ} {x y z : ℂ}

def shifted (f : d → ℂ) (ρ : ℝ) (i : d) := f i * (ρ:ℂ)

theorem perturb (hx : ‖x‖ = 1) (r : ρ ≤ 1) :
    ‖x-x*(ρ:ℂ)‖ = 1-ρ := by
  rw [show x-x*(ρ:ℂ) = x*(1-(ρ:ℂ)) by ring,
    norm_mul,hx,one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1-ρ)]

theorem aligned (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (r : ρ ≤ 1)
    (e : ‖1-x*z‖ ≤ 1-ρ) : ‖1 - x*(ρ:ℂ)*z‖ ≤ 2*(1-ρ) := by
  have u := Reflection.near (perturb hx r).le hz
  linarith only [u,e]

theorem inside (hx : ‖x‖ = 1) (r : 0 ≤ ρ) :
    1-ρ ≤ ‖1-x*(ρ:ℂ)‖ := by
  have g := norm_sub_norm_le (1:ℂ) (x*(ρ:ℂ))
  rwa [norm_one,norm_mul,hx,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg r] at g

theorem outside (hx : ‖x‖ = 1) (r : ρ ≤ 1)
    (small : 64*(q:ℝ)*(1-ρ) ≤ 1) (out : 1 < 8*(q:ℝ)*‖1-x‖) :
    1 ≤ 16*(q:ℝ)*‖1-x*(ρ:ℂ)‖ := by
  have e : ‖1-x‖ ≤ ‖1-x*(ρ:ℂ)‖ + (1-ρ) := by
    have w := Reflection.near (x := x*(ρ:ℂ)) (y := x)
      (b := 1-ρ) (by rw [norm_sub_rev,perturb hx r]) (norm_one (α := ℂ))
    simpa only [mul_one] using w
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ (q:ℝ) by positivity),small,out]

theorem cluster (f : d → ℂ) (unit : ∀ i, ‖f i‖ = 1)
    (hz : ‖z‖ = 1) (r : 0 ≤ ρ) (r1 : ρ ≤ 1)
    (s : Finset d) (hit : ∀ i ∈ s, ‖1-f i*z‖ ≤ 1-ρ) :
    amplitude (shifted f ρ) z ≤ 2^Fintype.card d * (1-ρ)^s.card := by
  classical
  have e (i : d) (_ : i ∈ (@univ d _)) :
      ‖1-shifted f ρ i*z‖ ≤ 2 * if i ∈ s then 1-ρ else 1 := by
    by_cases a : i ∈ s
    · simp only [a,ite_true]; exact aligned (unit i) hz r1 (hit i a)
    simp only [a,ite_false]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_mul,shifted,norm_mul,hz,unit i,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg r]
    linarith
  have b := prod_le_prod₀ (fun _ _ => norm_nonneg _) e
  rw [prod_mul_distrib,prod_const,card_univ,← prod_filter,prod_const] at b
  simpa [amplitude] using b
end Growth.PoleSize
end
@[expose] public noncomputable section
namespace Growth.PoleSize
open Finset Matrix Reflection PhaseCounts
open PoleExpansion (part approximation)
open scoped ComplexConjugate ComplexOrder BigOperators
set_option maxHeartbeats 800000
variable {d : Type*} [Fintype d] {q J L D m n : ℕ}
  {δ ρ a b : ℝ} {x y z : ℂ}

theorem at_zero (f : d → ℂ) (unit : ∀ i, ‖f i‖ = 1)
    (hq : 0 < q) (r : 0 ≤ ρ) (r1 : ρ ≤ 1)
    (small : 64*(q:ℝ)*(1-ρ) ≤ 1) :
    (1-ρ) ^ (PhaseCounts.close q f).card ≤
      (16*(q:ℝ))^Fintype.card d * amplitude (shifted f ρ) 1 := by
  have qp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have e (i : d) (_ : i ∈ (@univ d _)) :
      (if 8*(q:ℝ)*‖1-f i‖ ≤ 1 then 1-ρ else 1)
        ≤ 16*(q:ℝ)*‖1-shifted f ρ i*1‖ := by
    rw [mul_one,shifted]
    split
    · exact (inside (unit i) r).trans (le_mul_of_one_le_left
        (norm_nonneg _) (by linarith))
    · rename_i hc
      exact outside (unit i) r1 small (lt_of_not_ge hc)
  have a := prod_le_prod₀ (fun _ _ => by split <;> linarith) e
  rw [← prod_filter,prod_const,prod_mul_distrib,prod_const,card_univ] at a
  exact a

def Control (D L : ℕ) (ρ : ℝ) : Prop :=
    0 ≤ ρ ∧ ρ < 1 ∧ (3^D+((L:ℝ)+1)^D*2^D)*ρ^(L+1) ≤ 1/2

variable [DecidableEq d]

theorem peaks (f : d → ℂ) (unit : ∀ i, ‖f i‖ = 1)
    (A B : Matrix d d ℂ) (eq : B*A = 1)
    (p : Control (Fintype.card d) L ρ) (hz : ‖z‖ = 1) :
    1/2 ≤ amplitude (shifted f ρ) z * ‖part (A*diagonal f*B) L ((ρ:ℂ)*z)‖ ∧
    amplitude (shifted f ρ) z * ‖part (A*diagonal f*B) L ((ρ:ℂ)*z)‖ ≤ 2 := by
  have r := p.1
  have e : ‖(ρ:ℂ)*z‖ ≤ ρ := by
    rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r]
  have a := (approximation r p.2.1.le A B eq f (fun i => (unit i).le) e L).trans p.2.2
  apply Reflection.peak
  simpa only [shifted,mul_assoc] using a

theorem high (f : d → ℂ) (unit : ∀ i, ‖f i‖ = 1)
    (A B : Matrix d d ℂ) (eq : B*A = 1)
    (p : Control (Fintype.card d) L ρ) (hz : ‖z‖ = 1)
    (s : Finset d) (hit : ∀ i ∈ s, ‖1-f i*z‖ ≤ 1-ρ) :
    1/2 ≤ (2^Fintype.card d * (1-ρ)^s.card) * ‖part (A*diagonal f*B) L ((ρ:ℂ)*z)‖ :=
  (peaks f unit A B eq p hz).1.trans (mul_le_mul_of_nonneg_right
    (cluster f unit hz p.1 p.2.1.le s hit) (norm_nonneg _))

theorem low (f : d → ℂ) (unit : ∀ i, ‖f i‖ = 1)
    (A B : Matrix d d ℂ) (eq : B*A = 1)
    (p : Control (Fintype.card d) L ρ) (hq : 0 < q)
    (small : 64*(q:ℝ)*(1-ρ) ≤ 1) :
    (1-ρ)^(PhaseCounts.close q f).card * ‖part (A*diagonal f*B) L (ρ:ℂ)‖
      ≤ (16*(q:ℝ))^Fintype.card d * 2 := by
  have a := (peaks f unit A B eq p (norm_one (α := ℂ))).2
  rw [mul_one] at a
  refine (mul_le_mul_of_nonneg_right
    (at_zero f unit hq p.1 p.2.1.le small) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left a (by positivity)
end Growth.PoleSize
end
@[expose] public noncomputable section
namespace Growth.ReturnSign
open Finset Matrix PoleSize
open PoleExpansion (part)
open scoped ComplexConjugate ComplexOrder BigOperators
set_option maxHeartbeats 850000
variable {d : Type*} [Fintype d] {q J L D m n : ℕ}
  {δ ρ a b : ℝ} {z : ℂ}

theorem difference (h : 0 < q) (lo : 4*q*n ≤ 3*D) (hi : D ≤ q*m) (jq : q ≤ J) :
    n ≤ m ∧ 4*D ≤ 16*J*(m-n) := by
  have e : n ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ h
    rw [mul_comm] at hi
    nlinarith only [lo,hi,Nat.zero_le D]
  have u : D ≤ 4*q*(m-n) := by
    rw [Nat.mul_sub_left_distrib]
    apply Nat.le_sub_of_add_le
    nlinarith only [lo,hi]
  exact ⟨e,by nlinarith only [u,Nat.mul_le_mul_right (m-n) jq]⟩

theorem powers (hq : 0 < q) (jq : q ≤ J) (lo : 4*q*n ≤ 3*D) (hi : D ≤ q*m)
    (dp : 0 < δ) (safe : δ*(8*(J:ℝ))^(16*J) ≤ 1) :
    δ^m * (8*(J:ℝ))^(4*D) ≤ δ^n := by
  have j : (1:ℝ) ≤ J := by exact_mod_cast hq.trans_le jq
  obtain ⟨a,c⟩ := difference hq lo hi jq
  have v := pow_le_pow_right₀ (show (1:ℝ) ≤ 8*J by linarith) c
  refine (mul_le_mul_of_nonneg_left v (pow_nonneg dp.le m)).trans ?_
  rw [pow_mul, show δ^m = δ^n * δ^(m-n) by rw [← pow_add,Nat.add_sub_of_le a]]
  rw [mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) safe)

theorem margin (hq : 0 < q) (jq : q ≤ J) (hD : 0 < D) :
    (8*(J:ℝ))*(32*q)^D ≤ (8*(J:ℝ))^(4*D) := by
  have j : (1:ℝ) ≤ J := by exact_mod_cast hq.trans_le jq
  have qj : (q:ℝ) ≤ J := by exact_mod_cast jq
  have one : (1:ℝ) ≤ 8*J := by linarith
  have e : (32:ℝ)*q ≤ (8*(J:ℝ))^3 := by
    have t : (32:ℝ)*q ≤ (8*(J:ℝ))^2 := by nlinarith
    exact t.trans (pow_le_pow_right₀ one (by decide))
  have w : (8*(J:ℝ))*(32*q) ≤ (8*(J:ℝ))^4 := by
    rw [show 4 = 1+3 by rfl,pow_add,pow_one]
    exact mul_le_mul_of_nonneg_left e (by positivity)
  have s : 8*(J:ℝ) ≤ (8*(J:ℝ))^D := by
    simpa only [pow_one] using pow_le_pow_right₀ one (show 1 ≤ D from hD)
  rw [pow_mul]
  refine le_trans (mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ (32*(q:ℝ))^D)) ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) w _
end Growth.ReturnSign
end
@[expose] public noncomputable section
namespace Growth.ReturnSign
open Finset Matrix PoleSize
open PoleExpansion (part)
open scoped ComplexConjugate ComplexOrder BigOperators
set_option maxHeartbeats 850000
variable {d : Type*} [Fintype d] {q J L D m n : ℕ}
  {δ ρ a b : ℝ} {z : ℂ}

theorem ratio (hq : 0 < q) (jq : q ≤ J) (hD : 0 < D)
    (lo : 4*q*n ≤ 3*D) (hi : D ≤ q*m)
    (dp : 0 < δ) (du : δ ≤ 1) (safe : δ*(8*(J:ℝ))^(16*J) ≤ 1)
    (a1 : δ^n*a ≤ (16*(q:ℝ))^D*2) (b1 : 1/2 ≤ (2^D*δ^m)*b) :
    2*(J:ℝ)*max 1 a ≤ b := by
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have j : (1:ℝ) ≤ J := by exact_mod_cast hq.trans_le jq
  have x : δ^n * max 1 a ≤ (16*(q:ℝ))^D*2 := by
    rcases le_total 1 a with u|u
    · rwa [max_eq_right u]
    rw [max_eq_left u,mul_one]
    have z := one_le_pow₀ (by linarith : (1:ℝ) ≤ 16*q) (n := D)
    linarith [pow_le_one₀ dp.le du (n := n)]
  have ym := margin hq jq hD
  have pm := powers hq jq lo hi dp safe
  have s : 0 < (8*(J:ℝ))^(4*D) := by positivity
  have mx : 0 ≤ max 1 a := le_trans zero_le_one (le_max_left _ _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^D*δ^m)
  refine le_trans ?_ b1
  apply le_of_mul_le_mul_right _ s
  calc
    _ = 2^D*(2*(J:ℝ))*((δ^m * (8*(J:ℝ))^(4*D)) * max 1 a) := by ring
    _ ≤ 2^D*(2*(J:ℝ))*((16*(q:ℝ))^D*2) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right pm mx).trans x) (by positivity)
    _ = (1/2)*((8*(J:ℝ))*(32*(q:ℝ))^D) := by
      rw [show (32*(q:ℝ)) = 2*(16*(q:ℝ)) by ring,mul_pow (2:ℝ) (16*(q:ℝ))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ym (by norm_num)

theorem square (hq : 0 < q) (jq : q ≤ J) (ha : 0 ≤ a)
    (le : 2*(J:ℝ)*max 1 a ≤ b) :
    (q:ℝ)*(1+J*a^2) ≤ b^2 := by
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have qj : (q:ℝ) ≤ J := by exact_mod_cast jq
  have jt : (1:ℝ) ≤ J := q1.trans qj
  let c := max 1 a
  have v : 1 ≤ c := le_max_left _ _
  have v0 : 0 ≤ c := (zero_le_one : (0:ℝ) ≤ 1).trans v
  have w : 1 ≤ (J:ℝ)*c^2 := one_le_mul_of_one_le_of_one_le jt (one_le_pow₀ v)
  have x := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (le_max_right 1 a) 2)
      (show 0 ≤ (J:ℝ) by positivity)
  change (J:ℝ) * a^2 ≤ (J:ℝ) * c^2 at x
  refine le_trans ?_ (pow_le_pow_left₀
    (show 0 ≤ 2*(J:ℝ)*c from mul_nonneg (by positivity) v0) le 2)
  calc
    _ ≤ (J:ℝ)*(1+J*a^2) := mul_le_mul_of_nonneg_right qj (by positivity)
    _ ≤ (J:ℝ)*(4*J*c^2) := mul_le_mul_of_nonneg_left (by linarith only [x,w]) (by positivity)
    _ = _ := by ring
end Growth.ReturnSign
end
@[expose] public noncomputable section
namespace Growth.ReturnSign
open Finset Matrix PoleSize
open PoleExpansion (part)
open scoped ComplexConjugate ComplexOrder BigOperators
set_option maxHeartbeats 850000
variable {d : Type*} [Fintype d] {q J L D m n : ℕ}
  {δ ρ a b : ℝ} {z : ℂ}

structure Ready (J L d : ℕ) (ρ : ℝ) : Prop where
  approx : Control d L ρ
  small : 64*(J:ℝ)*(1-ρ) ≤ 1
  margin : (1-ρ)*(8*(J:ℝ))^(16*J) ≤ 1

variable [DecidableEq d] [Nonempty d]

theorem reject (plan : Ready J L (Fintype.card d) ρ)
    (f : d → ℂ) (unit : ∀ i, ‖f i‖ = 1)
    (A B : Matrix d d ℂ) (eq : B*A = 1)
    (hq : 0 < q) (jq : q ≤ J) (near : ∀ i, ‖1-(f i)^q‖ ≤ 1-ρ)
    (low : 2 * (∑ i, (PhaseCounts.test q (f i)).re) ≤ (Fintype.card d:ℝ)) :
    1 + ResidueKernel.kernel J L ρ (A*diagonal f*B) ≤ 0 := by
  have p := plan.approx
  have qp : (q:ℝ) ≤ J := by exact_mod_cast jq
  have e : 0 < 1-ρ := sub_pos.mpr p.2.1
  have small : 64*(q:ℝ)*(1-ρ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left qp (by norm_num))
      e.le).trans plan.small
  have a := PhaseCounts.few f unit near small low
  obtain ⟨z,root,hz,s,card,hit⟩ := PhaseCounts.many f hq near
  have g := PoleSize.high f unit A B eq p hz s hit
  have y := PoleSize.low f unit A B eq p hq small
  have test := ratio hq jq Fintype.card_pos a card e (sub_le_self 1 p.1) plan.margin y g
  exact ResidueKernel.rejects _ L J ρ hq jq z root hz
    (square hq jq (norm_nonneg _) test)

def time (q : ℕ) (M : Matrix d d ℂ) : ℝ :=
  ∑ k ∈ range q, ((M^k).trace).re

omit [Nonempty d] in
theorem time_eq (q : ℕ) (f : d → ℂ) (A B : Matrix d d ℂ) (eq : B*A = 1) :
    time q (A*diagonal f*B) = ∑ i, (PhaseCounts.test q (f i)).re := by
  have tr (k : ℕ) : ((A*diagonal f*B)^k).trace = ∑ i, (f i)^k := by
    rw [Matrix.trace_mul_pow_comm,← Matrix.mul_assoc,eq,one_mul,diagonal_pow,Matrix.trace_diagonal]
    simp only [Pi.pow_apply]
  unfold time PhaseCounts.test
  simp only [tr,Complex.re_sum]
  rw [sum_comm]

theorem detects (plan : Ready J L (Fintype.card d) ρ)
    (f : d → ℂ) (unit : ∀ i, ‖f i‖ = 1)
    (A B : Matrix d d ℂ) (eq : B*A = 1)
    (hq : 0 < q) (jq : q ≤ J) (near : ∀ i, ‖1-(f i)^q‖ ≤ 1-ρ)
    (pass : 0 < 1 + ResidueKernel.kernel J L ρ (A*diagonal f*B)) :
    (Fintype.card d:ℝ) ≤ 2 * time q (A*diagonal f*B) := by
  rw [time_eq _ f A B eq]
  exact le_of_not_ge fun h => pass.not_ge (reject plan f unit A B eq hq jq near h)
end Growth.ReturnSign
end
