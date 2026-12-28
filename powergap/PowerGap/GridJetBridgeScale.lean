/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetBridgeMap

/-! Coefficient norms under substitution, with an explicit dependence on total degree. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Bump
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {L t : ℝ} {τ : Type} {v : σ → MvPolynomial τ ℂ} {z : σ → ℂ}

theorem product_bound (h : ∀ i, mass (v i) ≤ L) (d : σ →₀ ℕ) :
    mass (d.prod fun i n => v i ^ n) ≤ L^(d.sum fun _ n => n) := by
  change mass (∏ i ∈ d.support, v i ^ d i) ≤ L ^ ∑ i ∈ d.support, d i
  apply (mass_prod _ _).trans
  rw [← prod_pow_eq_pow_sum]
  refine compare_prod (fun _ _ => mass_nonneg _) (fun i _ => ?_)
  exact (mass_pow _ _).trans (pow_le_pow_left₀ (mass_nonneg _) (h i) _)

theorem eval_mass (lo : 1 ≤ L) (h : ∀ i, mass (v i) ≤ L) (P : Poly) :
    mass (eval₂Hom C v P) ≤ mass P * L^P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  conv_rhs => rw [mass,sum_mul]
  apply (mass_sum _ _).trans
  apply sum_le_sum
  intro d hd
  rw [eval₂Hom_monomial]
  apply (mass_mul _ _).trans
  rw [mass_C]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (product_bound h d).trans (pow_le_pow_right₀ lo (le_totalDegree hd))

theorem zoom_bound (tp : 0 ≤ t) (u : ∀ i, ‖z i‖ = 1) (P : Poly) :
    mass (zoom z t P) ≤ mass P * (1+t)^P.totalDegree := by
  apply eval_mass (by linarith : 1 ≤ 1+t)
  intro i
  apply (mass_add _ _).trans
  rw [mass_C,u]
  apply add_le_add le_rfl
  apply (mass_mul _ _).trans
  rw [mass_C,mass_X,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg tp,mul_one]

theorem zoom_exp (tp : 0 ≤ t) (u : ∀ i, ‖z i‖ = 1) (P : Poly) :
    mass (zoom z t P) ≤ mass P * Real.exp (P.totalDegree * t) := by
  apply (zoom_bound tp u P).trans
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  rw [Real.exp_nat_mul,add_comm]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

theorem zoom_unit (tp : 0 ≤ t) (u : ∀ i, ‖z i‖ = 1) (P : Poly)
    (small : (P.totalDegree:ℝ) * t ≤ 1) :
    mass (zoom z t P) ≤ mass P * Real.exp 1 :=
  (zoom_exp tp u P).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr small) (mass_nonneg _))

end Growth.ScalarGrid.Bump

end

/-! Exact separation radius and decay exponent for the common-divisor grid. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Bump
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap)

def width (A L : ℕ) : ℝ := 1 / (16*((A:ℝ)*L)^2)

def rate (k A : ℕ) : ℝ := k / (8*(A:ℝ))

variable {A L : ℕ} {S : Finset σ} {w z : σ → ℂ}

theorem width_pos (ap : 0 < A) (lp : 0 < L) : 0 < width A L := by
  unfold width
  positivity

theorem width_small (ap : 0 < A) (lp : 0 < L) : width A L ≤ 1 := by
  have a : (1:ℝ) ≤ A := by exact_mod_cast ap
  have l : (1:ℝ) ≤ L := by exact_mod_cast lp
  have m := one_le_pow₀ (one_le_mul_of_one_le_of_one_le a l) (n := 2)
  unfold width
  apply div_le_self (by norm_num) (by linarith)

theorem decay_identity (k : ℕ) (ap : 0 < A) (lp : 0 < L) :
    ((↑(k*L):ℝ)*Real.sqrt (width A L)/2) = rate k A := by
  have w : Real.sqrt (width A L) = 1/(4*(A:ℝ)*L) := by
    have s : width A L = (1/(4*(A:ℝ)*L))^2 := by
      unfold width
      field_simp
      ring
    rw [s,Real.sqrt_sq (by positivity)]
  rw [w,Nat.cast_mul,rate]
  field_simp
  ring

theorem side (ap : 0 < A) (lp : 0 < L) (s : 0 < S.card)
    (h : (S.card:ℝ) ≤ 4*((A:ℝ)*L)^2*gap w z S) : width A L ≤ distance w z S := by
  rw [width,distance,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem cap_bound (m : σ → σ) (hw : Paired m w S) (hz : Paired m z S)
    (s : 0 < S.card) (ap : 0 < A) (lp : 0 < L)
    (h : (S.card:ℝ) ≤ 4*((A:ℝ)*L)^2*gap w z S) {t : ℝ}
    (tp : 0 ≤ t) (small : (↑(S.card*L):ℝ)^2*t ≤ 1) :
    mass (zoom z t (cap m w S (S.card*L) (width A L))) ≤
    4 * Real.exp (-(rate S.card A)) := by
  have x := cap_far hw hz s (width_pos ap lp).le (width_small ap lp) tp small (side ap lp s h)
  rwa [decay_identity _ ap lp] at x

end Growth.ScalarGrid.Bump

end

/-! The close-point filter is congruent to a polynomial of coefficient norm one at the centre. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Bump
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (Controlled mismatch gap divisors)
variable {r L A J : ℕ} {w z : σ → ℂ} {S : Finset σ} {ε : ℝ}

structure Core (r L A J : ℕ) (w : σ → ℂ) (S : Finset σ) (P R : Poly) : Prop where
  value : eval w P = 1
  mass_le : mass P ≤ allowanceMass S.card J
  deg : (P.totalDegree:ℝ) ≤ totalPrice r L A J
  same : P - R ∈ (atPoint w)^(J+1)
  cheap : mass R ≤ 1
  degree : (R.totalDegree:ℝ) ≤ totalPrice r L A J
  one : eval w R = 1

theorem make_core {R : Poly} (h : Global r L A J w S R) (rp : 0 < r)
    (u : ∀ i, ‖w i‖ = 1) :
    Core r L A J w S (R*onGrid r L A J w S) R := by
  have nz : ∀ i ∈ S, w i ≠ 0 := fun i _ => norm_ne_zero_iff.mp (by rw [u]; norm_num)
  refine ⟨?_,?_,?_,?_,h.wt,?_,h.val⟩
  · rw [map_mul,h.val,center_value _ _ _ _ nz,one_mul]
  · apply (mass_mul _ _).trans
    rw [h.exact_mass u,one_mul]
    exact onGrid_mass _ _ _ _ fun i _ => u i
  · have d := totalDegree_mul R (onGrid r L A J w S)
    have de : ((R * onGrid r L A J w S).totalDegree:ℝ) ≤ R.totalDegree +
        ((onGrid r L A J w S).totalDegree:ℝ) := by exact_mod_cast d
    apply de.trans
    apply add_le_add h.deg
    exact_mod_cast onGrid_degree rp L A J w S
  · have j := (atPoint w ^ (J+1)).mul_mem_left R (onGrid_center r L A J nz)
    rwa [mul_sub,mul_one] at j
  · exact h.deg.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

variable [Fintype σ]

theorem core_exists (cw : Controlled r w ε) (rl : r ≤ L) (ap : 0 < A)
    (room : 8*((Fintype.card σ:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ))
    (budget : S.card ≤ A^2*J) :
    ∃ P R : Poly, Core r L A J w S P R ∧
      ∀ s : ℕ, s ≤ L → ∀ z : σ → ℂ, Controlled s z ε → 0 < (mismatch w z S).card →
        4*((A:ℝ)*L)^2*gap w z S < S.card → P ∈ (atPoint z)^(J+1) := by
  obtain ⟨R,h⟩ := global_exists cw.pos rl ap J w S
  exact ⟨_,R,make_core h cw.pos cw.unit,fun s sl z cz dif n =>
    h.close cw cz rl sl ap room budget dif n⟩

end Growth.ScalarGrid.Bump

end

/-! Uniform estimates on the polynomial before the grid summation step. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Bump
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap mismatch Controlled)
variable {r L A J : ℕ} {w z : σ → ℂ} {S : Finset σ} {m : σ → σ}
    {P R : MvPolynomial σ ℂ} {t : ℝ}

def CostRange (r L A J k : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ (↑(k*L):ℝ)^2*t ≤ 1 ∧ totalPrice r L A J * t ≤ 1

def cutoff (m : σ → σ) (w : σ → ℂ) (S : Finset σ) (A L : ℕ) :=
  cap m w S (S.card*L) (width A L)

def damped (k J A : ℕ) : ℝ :=
  (allowanceMass k J * Real.exp 1) * (4*Real.exp (-(rate k A)))

theorem Core.left (h : Core r L A J w S P R) (hw : Paired m w S) (s : 0 < S.card)
    (u : ∀ i, ‖w i‖ = 1) (lp : 0 < L) (ap : 0 < A) (good : CostRange r L A J S.card t) :
    mass (zoom w t (R*cutoff m w S A L)) ≤ Real.exp 1 * 2 := by
  rw [map_mul]
  have a := zoom_unit good.1 u R
    ((mul_le_mul_of_nonneg_right h.degree good.1).trans good.2.2)
  have b := cap_center hw s (width_pos ap lp).le good.1 good.2.1
  have e := a.trans (mul_le_of_le_one_left (Real.exp_pos _).le h.cheap)
  exact (mass_mul _ _).trans (mul_le_mul e b (mass_nonneg _) (Real.exp_pos _).le)

theorem Core.right (h : Core r L A J w S P R) (hw : Paired m w S) (s : 0 < S.card)
    (hz : Paired m z S) (u : ∀ i, ‖z i‖ = 1) (lp : 0 < L) (ap : 0 < A)
    (far : (S.card:ℝ) ≤ 4*((A:ℝ)*L)^2 * gap w z S) (good : CostRange r L A J S.card t) :
    mass (zoom z t (P*cutoff m w S A L)) ≤ damped S.card J A := by
  rw [map_mul]
  have a := zoom_unit good.1 u P
    ((mul_le_mul_of_nonneg_right h.deg good.1).trans good.2.2)
  have b := cap_bound m hw hz s ap lp far good.1 good.2.1
  have e := a.trans (mul_le_mul_of_nonneg_right h.mass_le (Real.exp_pos _).le)
  exact (mass_mul _ _).trans (mul_le_mul e b (mass_nonneg _) ((mass_nonneg _).trans e))

theorem Core.product_degree (h : Core r L A J w S P R) (m : σ → σ) :
    ((P*cutoff m w S A L).totalDegree:ℝ) ≤ totalPrice r L A J + ↑(S.card*L) := by
  have b := (totalDegree_mul P (cutoff m w S A L)).trans
    (Nat.add_le_add_left (cap_degree m w S (S.card*L) (width A L)) P.totalDegree)
  have c : ((P*cutoff m w S A L).totalDegree:ℝ) ≤
      (P.totalDegree:ℝ)+ ↑(S.card*L) := by exact_mod_cast b
  exact c.trans (add_le_add_left h.deg _)

theorem Core.product_mass (h : Core r L A J w S P R) (hw : Paired m w S) (s : 0 < S.card)
    (lp : 0 < L) (ap : 0 < A) :
    mass (P*cutoff m w S A L) ≤ allowanceMass S.card J * 7^(S.card*L) := by
  have a := cap_mass hw s (width_pos ap lp).le (width_small ap lp) (S.card*L)
  exact (mass_mul _ _).trans (mul_le_mul h.mass_le a (mass_nonneg _)
    ((mass_nonneg _).trans h.mass_le))

end Growth.ScalarGrid.Bump

end

/-! A simultaneous finite estimate before summing over the possible competing grids. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Bump
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap mismatch Controlled)

def weightAt (r L A J k : ℕ) : ℝ :=
  (1+(↑(k*L):ℝ)^2+totalPrice r L A J)⁻¹

variable {r L A J : ℕ} {w z : σ → ℂ} {S : Finset σ} {m : σ → σ} {ε : ℝ}

theorem price_positive (r L J : ℕ) (ap : 0 < A) : 0 ≤ totalPrice r L A J := by
  have h := price_nonneg L A J ap
  unfold totalPrice
  positivity

theorem weights (r L J k : ℕ) (ap : 0 < A) :
    0 < weightAt r L A J k ∧ CostRange r L A J k (weightAt r L A J k) := by
  have h := price_positive r L J ap
  have pos : 0 < 1+(↑(k*L):ℝ)^2+totalPrice r L A J := by positivity
  unfold weightAt CostRange
  refine ⟨by positivity, by positivity, ?_, ?_⟩ <;> rw [← div_eq_mul_inv,div_le_iff₀ pos,one_mul]
  · linarith
  · linarith only [sq_nonneg (↑(k*L):ℝ)]

variable [Fintype σ]

theorem pointwise (cw : Controlled r w ε) (hw : Paired m w S)
    (rl : r ≤ L) (ap : 0 < A) (k : 0 < S.card)
    (room : 8*((Fintype.card σ:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ))
    (budget : S.card ≤ A^2*J) :
    ∃ P R : Poly, eval w P = 1 ∧ eval w R = 1 ∧
      P-R ∈ (atPoint w)^(J+1) ∧
      (P.totalDegree:ℝ) ≤ totalPrice r L A J + ↑(S.card*L) ∧
      mass P ≤ allowanceMass S.card J * 7^(S.card*L) ∧
      (∀ t, CostRange r L A J S.card t → mass (zoom w t R) ≤ Real.exp 1 * 2) ∧
      ∀ s : ℕ, s ≤ L → ∀ z : σ → ℂ, Controlled s z ε → Paired m z S →
        0 < (mismatch w z S).card → P ∈ (atPoint z)^(J+1) ∨
        ∀ t, CostRange r L A J S.card t → mass (zoom z t P) ≤ damped S.card J A := by
  obtain ⟨P,R,h,cancel⟩ := core_exists cw rl ap room budget
  let V := cutoff m w S A L
  have lp := cw.pos.trans_le rl
  have val : eval w V = 1 := cap_one hw (width_pos ap lp).le _
  refine ⟨P*V,R*V,?_,?_,?_,h.product_degree m,h.product_mass hw k lp ap,
    fun _ t => h.left hw k cw.unit lp ap t,?_⟩
  · rw [map_mul,h.value,val,one_mul]
  · rw [map_mul,h.one,val,one_mul]
  · rw [← sub_mul]
    exact Ideal.mul_mem_right _ _ h.same
  · intro s sl z cz hz dif
    rcases lt_or_ge (4*((A:ℝ)*L)^2*gap w z S) (S.card:ℝ) with near|far
    · exact Or.inl (Ideal.mul_mem_right _ _ (cancel s sl z cz dif near))
    · exact Or.inr (fun _ good => h.right hw k hz cz.unit lp ap far good)

end Growth.ScalarGrid.Bump

end
