/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverInput

/-! The individual coordinate polynomials with dyadic orders. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.TaylorJet (constant_zoom)
variable {k L r : ℕ} {t a : ℝ} {w x : Fin k → ℂ}

def wave (w : Fin k → ℂ) (L r : ℕ) (i : Fin k) : MvPolynomial (Pair k) ℂ :=
  smooth (orderAt r) (signal w L i)

theorem wave_one (u : ∀ i, ‖w i‖ = 1) (lp : 0 < L) (r : ℕ) (i : Fin k) :
    eval (twin w) (wave w L r i) = 1 := by
  rw [wave,map_smooth,signal_one u lp,smooth_one]

theorem depth_cost (r : ℕ) : depth r ≤ 2070*2^r := by
  have p : 0 < 2^r := by positivity
  unfold depth orderAt
  omega

theorem wave_degree (w : Fin k → ℂ) (L r : ℕ) (i : Fin k) :
    (wave w L r i).totalDegree ≤ (2070*(32*L))*2^r := by
  apply (smooth_degree _ _).trans
  apply (Nat.mul_le_mul (depth_cost r) (signal_degree w L i)).trans
  exact le_of_eq (by ring)

theorem wave_mass (u : ∀ i, ‖w i‖ = 1) (lp : 0 < L) (r : ℕ) (i : Fin k) :
    mass (wave w L r i) ≤ ((3:ℝ)^2070)^(2^r) := by
  rw [← pow_mul]
  exact (smooth_mass _ (signal_mass lp u _) _).trans (pow_le_pow_right₀ (by norm_num) (depth_cost _))

theorem wave_source (u : ∀ i, ‖w i‖ = 1) (v : ∀ i, ‖x i‖ = 1)
    (lp : 0 < L) (p : 0 ≤ t) (i : Fin k) :
    Source (zoom (twin x) t (signal w L i)) (valueAt L (w i) (x i)) (spread L t) := by
  refine ⟨sq_nonneg _,value_le lp (u i) (v i),?_,?_⟩
  · rw [constant_zoom,signal_value u v]
  · rw [← signal_value u v,← change_apply]
    exact (vary (twin_unit v) p (signal_degree w L i)).trans
      (mul_le_of_le_one_left (spread_nonneg L p) (signal_mass lp u _))

theorem smooth_cost (r : ℕ) (h : 0 ≤ a) (g : a ≤ 1) :
    |smooth (orderAt r) a - limit a| ≤ a * (eps r/4) := by
  have e : 64*2^r*10 ≤ orderAt r := by unfold orderAt; omega
  apply (step_error h g e).trans
  apply mul_le_mul_of_nonneg_left _ h
  have p : 0 < (↑(64*2^r:ℕ):ℝ) := by positivity
  apply (pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le p (le_add_of_nonneg_right zero_le_one)) 10).trans
  rw [one_div,inv_pow,eps,div_eq_mul_inv,← mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have l : 2^(40+10*r)*4 ≤ (64*2^r:ℕ)^10 := by
    rw [show 4=2^2 by decide,show 64=2^6 by decide,← pow_add,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast l

end Growth.ScalarGrid.Multiscale

end

/-! Summable errors in the one-coordinate polynomial approximation. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Row (roots root modulus root_sum num_roots)
variable {k L R r s : ℕ} {w x : Fin k → ℂ} {a z : ℂ} {t : ℝ}

def miss (L r : ℕ) (t : ℝ) (a z : ℂ) := drift L r t + valueAt L a z * (eps r/4)

theorem eps_nonneg (r : ℕ) : 0 ≤ eps r := by unfold eps;positivity

theorem miss_nonneg (L r : ℕ) (p : 0 ≤ t) (a z : ℂ) : 0 ≤ miss L r t a z :=
  add_nonneg (drift_nonneg _ _ p) (mul_nonneg (sq_nonneg _) (div_nonneg (eps_nonneg _) (by norm_num)))

theorem error_point (u : ∀ i, ‖w i‖ = 1) (v : ∀ i, ‖x i‖ = 1)
    (lp : 0 < L) (p : 0 ≤ t) (r : ℕ) (i : Fin k) :
    mass (zoom (twin x) t (wave w L r i) - C ((limit (valueAt L (w i) (x i))):ℂ)) ≤
      miss L r t (w i) (x i) := by
  let y := valueAt L (w i) (x i)
  let f := ((smooth (orderAt r) y:ℝ):ℂ)
  rw [wave,map_smooth]
  rw [← sub_add_sub_cancel _ (C f) (C ((limit (valueAt L (w i) (x i))):ℂ))]
  apply (mass_add _ _).trans
  apply add_le_add ((wave_source u v lp p i).smoothed _)
  rw [← map_sub,mass_C]
  unfold f
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact smooth_cost _ (sq_nonneg _) (value_le lp (u i) (v i))

theorem error_sum (sp : 0 < s) (sl : s ≤ L) (u : ‖a‖ = 1)
    (e : Time R L t) (hr : r ≤ R) :
    ∑ z : roots s, miss L r t a z.val ≤ eps r := by
  unfold miss
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul]
  have h := (mul_le_mul_of_nonneg_right
    (show (Fintype.card (roots s):ℝ) ≤ L by exact_mod_cast (num_roots s).trans sl)
    (drift_nonneg L r e.1)).trans (e.drift_le (sp.trans_le sl) hr)
  have b := mul_le_mul_of_nonneg_right (value_sum sp sl u)
    (div_nonneg (eps_nonneg r) (by norm_num : (0:ℝ) ≤ 4))
  linarith only [h,b]

theorem limit_sum (sp : 0 < s) (sl : s ≤ L) (u : ‖a‖ = 1) :
    ∑ z : roots s, limit (valueAt L a z.val) ≤ 1 := by
  have b := root_sum (a := a) sp sl zero_le_one (le_refl (0:ℝ))
    (fun z => limit (valueAt L a z.val))
    (fun z => limit_one (sq_nonneg _) (value_le (sp.trans_le sl) u (modulus sp z)))
    (fun z h => (limit_far _ (value_far (sp.trans_le sl) u (modulus sp z) h)).le)
  simpa only [mul_zero,add_zero] using b

end Growth.ScalarGrid.Multiscale

end

/-! All one-coordinate inputs to the truncated expansion on each grid. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Row (roots modulus)

variable {k L R r s : ℕ} {w x : Fin k → ℂ} {t : ℝ}

def gridPoint (k s : ℕ) (x : Fin k → roots s) := twin (fun i => (x i).val)

theorem wave_point (u : ∀ i, ‖w i‖ = 1) (v : ∀ i, ‖x i‖ = 1)
    (lp : 0 < L) (p : 0 ≤ t) (r : ℕ) (i : Fin k) :
    mass (zoom (twin x) t (wave w L r i)) ≤
      limit (valueAt L (w i) (x i)) + miss L r t (w i) (x i) := by
  let Q : MvPolynomial (Pair k) ℂ := C ((limit (valueAt L (w i) (x i))):ℂ)
  have e : mass Q = limit (valueAt L (w i) (x i)) := by
    unfold Q
    rw [mass_C]
    exact Complex.norm_of_nonneg (limit_nonneg (sq_nonneg _))
  have b := mass_add (zoom (twin x) t (wave w L r i) - Q) Q
  rw [sub_add_cancel,e,add_comm] at b
  exact b.trans (add_le_add_right (error_point u v lp p r i) _)

theorem diff_point (u : ∀ i, ‖w i‖ = 1) (v : ∀ i, ‖x i‖ = 1)
    (lp : 0 < L) (p : 0 ≤ t) (r : ℕ) (i : Fin k) :
    mass (zoom (twin x) t (wave w L (r+1) i - wave w L r i)) ≤
      miss L (r+1) t (w i) (x i) + miss L r t (w i) (x i) := by
  rw [map_sub,← sub_sub_sub_cancel_right _ _ (C ((limit (valueAt L (w i) (x i))):ℂ))]
  exact (mass_sub _ _).trans (add_le_add (error_point u v lp p _ i) (error_point u v lp p _ i))

theorem grid_input (u : ∀ i, ‖w i‖ = 1) (sp : 0 < s) (sl : s ≤ L)
    (h : Time R L t) : Input (gridPoint k s) t (wave w L) R eps := by
  constructor
  · intro r hr
    refine ⟨fun i x => limit (valueAt L (w i) x.val) + miss L r t (w i) x.val,
      fun _ _ => add_nonneg (limit_nonneg (sq_nonneg _)) (miss_nonneg L r h.1 _ _),?_,?_⟩
    · intro i _
      unfold count
      rw [sum_add_distrib]
      exact add_le_add (limit_sum sp sl (u i)) (error_sum sp sl (u i) h hr)
    · intro i _ x
      exact wave_point (x := fun j => (x j).val) u (fun j => modulus sp (x j))
        (sp.trans_le sl) h.1 r i
  · intro r hr
    refine ⟨fun i x => miss L (r+1) t (w i) x.val + miss L r t (w i) x.val,
      fun _ _ => add_nonneg (miss_nonneg L _ h.1 _ _) (miss_nonneg L _ h.1 _ _),?_,?_⟩
    · intro i _
      unfold count
      rw [sum_add_distrib,two_mul]
      exact add_le_add ((error_sum sp sl (u i) h hr).trans (eps_rev (Nat.le_succ r)))
        (error_sum sp sl (u i) h hr.le)
    · intro i _ x
      exact diff_point (x := fun j => (x j).val) u (fun j => modulus sp (x j))
        (sp.trans_le sl) h.1 r i

end Growth.ScalarGrid.Multiscale

end

/-! A degree-linear polynomial with summable scaled norms on every grid. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
variable {k L : ℕ} {w : Fin k → ℂ}

def degreePrice (k L : ℕ) := (2070*(32*L))*(2*k)
def gridMass (k : ℕ) := (4*(3:ℝ)^2070)^(2*k) * 2^k

theorem linear_mesh (u : ∀ i, ‖w i‖ = 1) (kp : 4 ≤ k) (lp : 0 < L) :
    ∃ M : MvPolynomial (Pair k) ℂ,
      eval (twin w) M = 1 ∧ M.totalDegree ≤ degreePrice k L ∧ mass M ≤ gridMass k ∧
      ∀ (s : ℕ), 0 < s → s ≤ L → ∀ (t : ℝ), Time (rounds k) L t →
        ∑ x, mass (zoom (gridPoint k s x) t M) ≤ 2 := by
  obtain ⟨a,b⟩ := rounds_fit kp
  have e : Limits (Fintype.card (Fin k)) (rounds k) (quota k) eps := by
    rw [Fintype.card_fin]
    exact level_limits a b
  have z : quota k 0 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin,quota_zero]
  have m := polynomial (F := wave w L) e z (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))
    (fun r _ i => wave_mass u lp r i) (fun r _ i => wave_one u lp r i)
    (fun r _ i => wave_degree w L r i)
  simp only [Fintype.card_fin] at m
  exact ⟨_,m.1,m.2.1,m.2.2.1,fun s sp sl t h =>
    m.2.2.2 _ (gridPoint k s) t (grid_input u sp sl h)⟩

end Growth.ScalarGrid.Multiscale

end

/-! Restrict the linear mesh to arbitrary distinct samples with assigned orders. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin retained retained_card)

variable {k s L : ℕ} {t : ℝ} {M : MvPolynomial (Pair k) ℂ}
    {α : Type} {x : α → Fin k → ℂ} {F : Finset α} {r : α → ℕ}

def Uniform (L : ℕ) (t : ℝ) (M : MvPolynomial (Pair k) ℂ) : Prop :=
  ∀ s : ℕ, 0 < s → s ≤ L → ∑ a, mass (zoom (gridPoint k s a) t M) ≤ 2

theorem Uniform.grid (b : Uniform L t M) (sp : 0 < s) (sl : s ≤ L)
    (h : Function.Injective x) (pow : ∀ a ∈ F, ∀ i, x a i ^ s = 1) :
    ∑ a ∈ F, mass (zoom (twin (x a)) t M) ≤ 2 := by
  classical
  let e (a : F) (i : Fin k) : Row.roots s :=
    ⟨x a.val i,(Polynomial.mem_nthRootsFinset sp _).mpr (pow _ a.property i)⟩
  have inj : Function.Injective e := by
    intro a d eq
    exact Subtype.ext (h (funext fun i => congrArg Subtype.val (congrFun eq i)))
  rw [← sum_attach,attach_eq_univ]
  apply le_trans _ (b s sp sl)
  refine sum_le_sum_of_injOn e inj.injOn (subset_univ _) ?_ (fun _ _ _ => mass_nonneg _)
  intro a _
  have same : gridPoint k s (e a) = twin (x a.val) := rfl
  rw [same]

theorem Uniform.center (b : Uniform L t M) (sp : 0 < s) (sl : s ≤ L)
    {w : Fin k → ℂ} (pow : ∀ i, w i ^ s = 1) :
    mass (zoom (twin w) t M) ≤ Real.exp 1 := by
  let a : Fin k → Row.roots s :=
    fun i => ⟨w i,(Polynomial.mem_nthRootsFinset sp _).mpr (pow i)⟩
  have p : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have same : gridPoint k s a = twin w := rfl
  rw [← same]
  apply le_trans _ ((b s sp sl).trans p)
  exact single_le_sum (f := fun y => mass (zoom (gridPoint k s y) t M))
    (fun _ _ => mass_nonneg _) (mem_univ a)

theorem Uniform.all (b : Uniform L t M) (h : Function.Injective x)
    (rp : ∀ a, 0 < r a) (rl : ∀ a, r a ≤ L) (pow : ∀ a i, x a i ^ r a = 1) :
    ∑ a ∈ F, mass (zoom (twin (x a)) t M) ≤ L*Real.exp 2 := by
  let S := (range (L+1)).erase 0
  have count : S.card = L := by
    rw [show S = (range (L+1)).erase 0 from rfl,
      card_erase_of_mem (mem_range.mpr (Nat.succ_pos L)),card_range]
    omega
  have o : ∀ a ∈ F, r a ∈ S := fun a _ => mem_erase.mpr
    ⟨(rp a).ne',mem_range.mpr (Nat.lt_succ_of_le (rl a))⟩
  rw [← sum_fiberwise_of_maps_to o]
  refine (sum_le_sum (g := fun _ => (2:ℝ)) ?_).trans ?_
  · intro s hs
    obtain ⟨nz,lt⟩ := mem_erase.mp hs
    apply b.grid (Nat.pos_of_ne_zero nz) (Nat.lt_succ_iff.mp (mem_range.mp lt)) h
    intro a ha i
    rw [← (mem_filter.mp ha).2]
    exact pow a i
  · rw [sum_const,count,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 2])
      (Nat.cast_nonneg _)

end Growth.ScalarGrid.Multiscale

end
