/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetShiftDegree

/-! Inversion modulo terms above the requested total degree. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def inverseSum (J : ℕ) (Z : Poly) := ∑ j ∈ range (J+1), (1-Z)^j

def invCost (J : ℕ) : ℝ := (↑J+1)*(1+Real.exp 1*2*Real.exp 1)^J

theorem invCost_pos (J : ℕ) : 0 < invCost J := by unfold invCost; positivity

variable {Z : MvPolynomial σ ℂ} {J : ℕ}

theorem Vanish.power (h : Vanish 1 Z) (n : ℕ) : Vanish n (Z^n) := by
  induction n with
  | zero => exact order_zero _
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem inverse_cut (h : constantCoeff Z = 1) (J : ℕ) (Y : Poly) :
    cut J (Z*(inverseSum J Z * Y)) = cut J Y := by
  have v : Vanish 1 (1-Z) := zero_const (by rw [map_sub,map_one,h,sub_self])
  have e : Z*inverseSum J Z = 1-(1-Z)^(J+1) := by
    rw [mul_comm,inverseSum]
    simpa only [sub_sub_cancel] using geom_sum_mul_neg (1-Z) (J+1)
  rw [← mul_assoc,e,sub_mul,one_mul, map_sub,cut_vanish ((v.power (J+1)).right Y),sub_zero]

theorem inverse_mass (h : mass Z ≤ Real.exp 1 * 2 * Real.exp 1) (J : ℕ) :
    mass (inverseSum J Z) ≤ invCost J := by
  have a : mass (1-Z) ≤ 1+Real.exp 1*2*Real.exp 1 :=
    (mass_sub _ _).trans (by rw [mass_one]; exact add_le_add_right h _)
  apply (mass_sum _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (J+1), (1+Real.exp 1*2*Real.exp 1)^J := by
      apply sum_le_sum
      intro j hj
      exact (mass_pow _ _).trans ((pow_le_pow_left₀ (mass_nonneg _) a _).trans
        (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (by positivity))
          (Nat.le_of_lt_succ (mem_range.mp hj))))
    _ = invCost J := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,invCost]

def recover (J : ℕ) (Z : Poly) : Block σ J →ₗ[ℂ] Poly :=
  (cut J).comp ((LinearMap.mulLeft ℂ (inverseSum J Z)).comp (restrictTotalDegree σ ℂ J).subtype)

theorem recover_eq (Z : Poly) (q : Block σ J) :
    recover J Z q = cut J (inverseSum J Z * q.val) := rfl

theorem recover_degree (Z : Poly) (q : Block σ J) : (recover J Z q).totalDegree ≤ J :=
  keep_degree J _

theorem recover_mass (h : mass Z ≤ Real.exp 1 * 2 * Real.exp 1) (q : Block σ J) :
    mass (recover J Z q) ≤ invCost J * mass q.val :=
  (keep_mass _ _).trans ((mass_mul _ _).trans (mul_le_mul_of_nonneg_right
    (inverse_mass h J) (mass_nonneg _)))

theorem recover_ok (h : constantCoeff Z = 1) (q : Block σ J) :
    cut J (Z * recover J Z q) = q.val := by
  rw [recover_eq,multiply_cut,inverse_cut h,cut_fix (degree q)]

end Growth.ScalarGrid.TaylorJet

end

/-! Back substitution into the inverse Taylor polynomial, uniformly on the torus. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def liftCost (J : ℕ) (t : ℝ) : ℝ := invCost J * (4/t)^J

theorem liftCost_pos (J : ℕ) {t : ℝ} (p : 0 < t) : 0 < liftCost J t :=
  mul_pos (invCost_pos J) (by positivity)

def liftJet (J : ℕ) (w : σ → ℂ) (t : ℝ) (R : Poly) : Block σ J →ₗ[ℂ] Poly :=
  (substLin (translate w t)).comp (recover J (zoom w t R))

variable {J : ℕ} {w z : σ → ℂ} {t : ℝ} {R : MvPolynomial σ ℂ}

theorem lift_eq (w : σ → ℂ) (t : ℝ) (R : Poly) (q : Block σ J) :
    liftJet J w t R q = back w t (recover J (zoom w t R) q) := rfl

theorem lift_degree (w : σ → ℂ) (t : ℝ) (R : Poly) (q : Block σ J) :
    (liftJet J w t R q).totalDegree ≤ J :=
  (back_degree w t _).trans (recover_degree _ _)

theorem lift_center (p : 0 < t) (h : eval w R = 1) (q : Block σ J) :
    jet J w t (R * liftJet J w t R q) = q := by
  apply Subtype.ext
  rw [jet_val,map_mul,lift_eq,back_inverse p]
  exact recover_ok (by rw [constant_zoom,h]) q

theorem lift_aux (u : ∀ i, ‖w i‖ = 1) (p : 0 < t) (a : t ≤ 1)
    (h : mass (zoom w t R) ≤ Real.exp 1 * 2 * Real.exp 1) (q : Block σ J) :
    mass (liftJet J w t R q) * 2^J ≤ liftCost J t * mass q.val := by
  rw [lift_eq]
  apply (mul_le_mul_of_nonneg_right (back_mass u p a (recover_degree _ _))
    (by positivity : (0:ℝ) ≤ 2^J)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (recover_mass h q)
    (by positivity)) (by positivity)).trans
  rw [mul_assoc _ ((2/t)^J),← mul_pow,show 2/t * 2 = 4/t by ring,liftCost]
  exact le_of_eq (mul_right_comm _ _ _)

theorem lift_mass (u : ∀ i, ‖w i‖ = 1) (p : 0 < t) (a : t ≤ 1)
    (h : mass (zoom w t R) ≤ Real.exp 1 * 2 * Real.exp 1) (q : Block σ J) :
    mass (liftJet J w t R q) ≤ liftCost J t * mass q.val :=
  (le_mul_of_one_le_right (mass_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
    (lift_aux u p a h q)

theorem lift_zoom (u : ∀ i, ‖w i‖ = 1) (p : 0 < t) (a : t ≤ 1)
    (h : mass (zoom w t R) ≤ Real.exp 1 * 2 * Real.exp 1)
    (q : Block σ J) (uz : ∀ i, ‖z i‖ = 1) :
    mass (zoom z t (liftJet J w t R q)) ≤ liftCost J t * mass q.val := by
  apply (zoom_bound p.le uz _).trans
  apply le_trans _ (lift_aux u p a h q)
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) (show 1+t ≤ 2 by linarith) _).trans
    (pow_le_pow_right₀ (by norm_num) (lift_degree _ _ _ q))

end Growth.ScalarGrid.TaylorJet

end

/-! A polynomial realizing a jet at one point with a bound on the sum of all its other jets. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def column (J : ℕ) (w : σ → ℂ) (t : ℝ) (P R : Poly) : Block σ J →ₗ[ℂ] Poly :=
  (LinearMap.mulLeft ℂ P).comp (liftJet J w t R)

variable {w z : σ → ℂ} {t : ℝ} {P R : MvPolynomial σ ℂ} {J : ℕ}

theorem column_eq (w : σ → ℂ) (t : ℝ) (P R : Poly) (q : Block σ J) :
    column J w t P R q = P * liftJet J w t R q := rfl

theorem column_degree (w : σ → ℂ) (t : ℝ) (P R : Poly) (q : Block σ J) :
    (column J w t P R q).totalDegree ≤ P.totalDegree + J :=
  (totalDegree_mul _ _).trans (Nat.add_le_add_left (lift_degree w t R q) P.totalDegree)

theorem column_center (p : 0 < t) (h : eval w R = 1) (e : P-R ∈ (atPoint w)^(J+1))
    (q : Block σ J) : jet J w t (column J w t P R q) = q := by
  rw [column_eq,ideal_mul_jet e]
  exact lift_center p h q

theorem column_mass (u : ∀ i, ‖w i‖ = 1) (p : 0 < t) (a : t ≤ 1)
    (h : mass (zoom w t R) ≤ Real.exp 1 * 2 * Real.exp 1) (P : Poly) (q : Block σ J) :
    mass (column J w t P R q) ≤ mass P * liftCost J t * mass q.val := by
  rw [column_eq,mul_assoc]
  exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_left (lift_mass u p a h q) (mass_nonneg _))

theorem column_at (u : ∀ i, ‖w i‖ = 1) (p : 0 < t) (a : t ≤ 1)
    (h : mass (zoom w t R) ≤ Real.exp 1 * 2 * Real.exp 1) (q : Block σ J) (uz : ∀ i, ‖z i‖ = 1)
    {V : Poly} (v : P-V ∈ (atPoint z)^(J+1)) :
    mass (jet J z t (column J w t P R q)).val ≤
      mass (zoom z t V) * (liftCost J t * mass q.val) := by
  rw [column_eq,ideal_mul_jet v]
  apply (jet_mass _ _ _ _).trans
  rw [map_mul]
  exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_left (lift_zoom u p a h q uz) (mass_nonneg _))

theorem column_other (u : ∀ i, ‖w i‖ = 1) (p : 0 < t) (a : t ≤ 1)
    (h : mass (zoom w t R) ≤ Real.exp 1 * 2 * Real.exp 1) (q : Block σ J)
    {α : Type} {F : Finset α} {y : α → σ → ℂ} {V : (σ → ℂ) → Poly}
    (uy : ∀ j ∈ F, ∀ i, ‖y j i‖ = 1) (v : ∀ z : σ → ℂ, P-V z ∈ (atPoint z)^(J+1))
    {E : ℝ} (b : ∑ j ∈ F, mass (zoom (y j) t (V (y j))) ≤ E) :
    ∑ j ∈ F, mass (jet J (y j) t (column J w t P R q)).val ≤
      E * liftCost J t * mass q.val := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right b
    (mul_nonneg (liftCost_pos J p).le (mass_nonneg _)))
  rw [sum_mul]
  exact sum_le_sum fun j hj => column_at u p a h q (uy j hj) (v _)

end Growth.ScalarGrid.TaylorJet

end

/-! Inverting a finite jet operator by an elementary mass inequality. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {α : Type} [Fintype α] {J : ℕ}

def size (q : α → Block σ J) : ℝ := ∑ i, mass (q i).val

theorem size_nonneg (q : α → Block σ J) : 0 ≤ size q := sum_nonneg fun _ _ => mass_nonneg _

theorem size_zero : size (0 : α → Block σ J) = 0 := by simp [size,mass_zero]

theorem size_faithful {q : α → Block σ J} (h : size q ≤ 0) : q = 0 := by
  funext i
  apply Subtype.ext
  change (q i).val = 0
  apply mass_eq_zero
  exact le_antisymm ((single_le_sum (f := fun j => mass (q j).val)
    (fun _ _ => mass_nonneg _) (mem_univ i)).trans h) (mass_nonneg _)

theorem size_triangle (q y : α → Block σ J) : size q ≤ size y + size (y-q) := by
  unfold size
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply,Submodule.coe_sub]
  simpa only [sub_sub_cancel] using mass_sub (y i).val ((y i).val-(q i).val)

variable {T : (α → Block σ J) →ₗ[ℂ] (α → Block σ J)}

theorem size_lower (small : ∀ q, size (T q - q) ≤ (1/2) * size q) (q : α → Block σ J) :
    size q ≤ 2 * size (T q) := by
  linarith only [small q,size_triangle q (T q)]

theorem solve [Fintype σ] (small : ∀ q, size (T q - q) ≤ (1/2) * size q) (y : α → Block σ J) :
    ∃ q, T q = y ∧ size q ≤ 2 * size y := by
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro q h
    apply size_faithful
    simpa only [h,size_zero,mul_zero] using size_lower small q
  obtain ⟨q,h⟩ := LinearMap.surjective_of_injective inj y
  exact ⟨q,h,h ▸ size_lower small q⟩

end Growth.ScalarGrid.TaylorJet

end

/-! Assembling polynomial columns and interchanging the off-diagonal sums. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {α : Type} [Fintype α] {J : ℕ}

def assemble (H : α → Block σ J →ₗ[ℂ] Poly) : (α → Block σ J) →ₗ[ℂ] Poly :=
  ∑ i, (H i).comp (LinearMap.proj (φ := fun _ : α => Block σ J) i)

def action (w : α → σ → ℂ) (t : ℝ) (H : α → Block σ J →ₗ[ℂ] Poly) :
    (α → Block σ J) →ₗ[ℂ] (α → Block σ J) :=
  LinearMap.pi fun i => (jet J (w i) t).comp (assemble H)

variable (w : α → σ → ℂ) (t : ℝ) (H : α → Block σ J →ₗ[ℂ] (MvPolynomial σ ℂ))

theorem assemble_eq (q : α → Block σ J) : assemble H q = ∑ i, H i (q i) := by
  rw [assemble,LinearMap.sum_apply]
  rfl

theorem action_eq (q : α → Block σ J) (i : α) :
    action w t H q i = jet J (w i) t (assemble H q) := rfl

theorem assemble_mass {M : ℝ} (m : ∀ i q, mass (H i q) ≤ M * mass q.val) (q : α → Block σ J) :
    mass (assemble H q) ≤ M * size q := by
  rw [assemble_eq,size,mul_sum]
  exact (mass_sum _ _).trans (sum_le_sum fun i _ => m i _)

theorem assemble_degree {D : ℝ} (p : 0 ≤ D) (d : ∀ i q, ((H i q).totalDegree:ℝ) ≤ D) (q : α → Block σ J) :
    ((assemble H q).totalDegree:ℝ) ≤ D := by
  rw [assemble_eq,← Nat.le_floor_iff p]
  exact degree_sum fun i _ => (Nat.le_floor_iff p).mpr (d i _)

variable [DecidableEq α]

theorem swap_erase (f : α → α → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, f i j = ∑ j, ∑ i ∈ univ.erase j, f i j := by
  conv_lhs => simp only [← filter_ne',sum_filter]
  conv_rhs => simp only [← filter_ne,sum_filter]
  exact sum_comm

theorem remove_center (center : ∀ i q, jet J (w i) t (H i q) = q)
    (q : α → Block σ J) (i : α) :
    (action w t H q - q) i = ∑ j ∈ univ.erase i, jet J (w i) t (H j (q j)) := by
  rw [Pi.sub_apply,action_eq,assemble_eq,map_sum,sum_erase_eq_sub (mem_univ i),center]

theorem small_action (center : ∀ i q, jet J (w i) t (H i q) = q)
    (off : ∀ j q, ∑ i ∈ univ.erase j, mass (jet J (w i) t (H j q)).val ≤ (1/2)*mass q.val)
    (q : α → Block σ J) : size (action w t H q - q) ≤ (1/2) * size q := by
  let f (i j : α) := mass (jet J (w i) t (H j (q j))).val
  apply le_trans (b := ∑ i, ∑ j ∈ univ.erase i, f i j)
  · apply sum_le_sum
    intro i _
    rw [remove_center w t H center, Submodule.coe_sum]
    exact mass_sum _ _
  · rw [swap_erase,size,mul_sum]
    exact sum_le_sum fun j _ => off j _

end Growth.ScalarGrid.TaylorJet

end
