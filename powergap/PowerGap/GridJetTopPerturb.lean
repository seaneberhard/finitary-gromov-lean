/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverExact

/-! From ideal powers to explicit bounds at nearby points in the paired variables. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Perturb
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Multiscale

open Growth.ScalarGrid.TaylorJet (wt Vanish ideal_vanish)
variable {n : ℕ} {p : ℝ} {z w : σ → ℂ} {P : MvPolynomial σ ℂ}

theorem value_vanish (v : Vanish n P) (lo : 0 ≤ p) (hi : p ≤ 1) (h : ∀ i, ‖z i‖ ≤ p) :
    ‖eval z P‖ ≤ mass P * p^n := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  unfold mass
  rw [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  have le : n ≤ wt d := le_of_not_gt fun bad => mem_support_iff.mp hd (v d bad)
  rw [eval_monomial,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans _ (pow_le_pow_of_le_one lo hi le)
  change ‖∏ i ∈ d.support, z i ^ d i‖ ≤ p ^ ∑ i ∈ d.support, d i
  rw [norm_prod,← prod_pow_eq_pow_sum]
  refine compare_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) _

theorem zoom_shift (z w : σ → ℂ) (P : Poly) :
    eval (fun i => w i-z i) (zoom z 1 P) = eval w P := by
  have e : (eval (fun i => w i-z i)).comp (zoom z 1) = eval w := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,zoom_C,eval_C,eval_C]
    · intro i
      rw [RingHom.comp_apply,zoom_X,map_add,map_mul,eval_C,eval_C,
        eval_X,eval_X,Complex.ofReal_one,one_mul,add_sub_cancel]
  exact DFunLike.congr_fun e P

theorem ideal_estimate (v : P ∈ (atPoint z)^n) (u : ∀ i, ‖z i‖ = 1)
    (lo : 0 ≤ p) (hi : p ≤ 1) (h : ∀ i, ‖w i-z i‖ ≤ p) :
    ‖eval w P‖ ≤ mass P * 2^P.totalDegree * p^n := by
  rw [← zoom_shift z]
  apply (value_vanish (ideal_vanish v 1) lo hi h).trans
  have e := zoom_bound (by norm_num : (0:ℝ) ≤ 1) u P
  rw [one_add_one_eq_two] at e
  exact mul_le_mul_of_nonneg_right e (by positivity)

end Growth.ScalarGrid.Perturb

end

/-! Ratios of entries near the circle and their two independent polynomial coordinates. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Perturb
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Multiscale

variable {k N s : ℕ} {p ε : ℝ} {u v w z : ℂ} {a b : Fin N → ℂ}

theorem unit_lower (h : ‖v-z‖ ≤ p) (hz : ‖z‖ = 1) (hi : p ≤ 1/4) :
    1/2 ≤ ‖v‖ := by
  have e := norm_sub_norm_le z v
  rw [norm_sub_rev,hz] at e
  linarith only [h,e,hi]

theorem division (hu : ‖u-w‖ ≤ p) (hv : ‖v-z‖ ≤ p)
    (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) (hi : p ≤ 1/4) : ‖u/v-w/z‖ ≤ 4*p := by
  have e := unit_lower hv hz hi
  have l : 0 ≤ p := (norm_nonneg _).trans hu
  have a := norm_ne_zero_iff.mp (by rw [hz];norm_num : ‖z‖ ≠ 0)
  have vp : 0 < ‖v‖ := by linarith only [e]
  have d := norm_ne_zero_iff.mp vp.ne'
  rw [div_sub_div _ _ d a,norm_div,norm_mul,hz,mul_one,div_le_iff₀ vp,
    show u*z-v*w=(u-w)*z-w*(v-z) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,hz,hw]
  nlinarith only [hu,hv,e,l]

def ratio (a : Fin N → ℂ) (j : Fin N) (φ : Fin k ↪ Fin N) := fun i => a (φ i)/a j

theorem ratio_controlled (c : Controlled s b ε) (j : Fin N) :
    Controlled s (fun i => b i/b j) ε := by
  refine ⟨c.pos,fun i => ?_,c.nonneg,?_⟩
  · rw [div_pow,c.root,c.root,div_one]
  · intro h hp hs exc
    simp only [div_pow,← sum_div,norm_div,norm_pow,c.unit,one_pow,div_one]
    exact c.moments h hp hs exc

theorem ratio_close (c : Controlled s b ε) (h : ∀ i, ‖a i-b i‖ ≤ p) (hi : p ≤ 1/4)
    (j : Fin N) (φ : Fin k ↪ Fin N) (i : Pair k) :
    ‖twin (ratio a j φ) i - twin (ratio b j φ) i‖ ≤ 4*p := by
  cases i with
  | inl i => exact division (h (φ i)) (h j) (c.unit _) (c.unit _) hi
  | inr i =>
    change ‖(a (φ i)/a j)⁻¹ - (b (φ i)/b j)⁻¹‖ ≤ 4*p
    rw [inv_div,inv_div]
    exact division (h j) (h (φ i)) (c.unit _) (c.unit _) hi

end Growth.ScalarGrid.Perturb

end

/-! The family of all admissible samples, with one representative per point. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Perturb
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Multiscale

variable {k N A L s : ℕ} {ε : ℝ}

def centers (N k L : ℕ) (ε : ℝ) : Set (Fin k → ℂ) :=
  {x | ∃ s : ℕ, s ≤ L ∧ ∃ b : Fin N → ℂ, Controlled s b ε ∧
            ∃ φ : Fin k ↪ Fin N, b ∘ φ = x}

theorem finite_centers (N k L : ℕ) (ε : ℝ) : (centers N k L ε).Finite := by
  let f (i : Fin (L+1)) (a : Fin k → Row.roots i.val) := fun j => (a j).val
  apply (Set.finite_iUnion (fun i => Set.finite_range (f i))).subset
  rintro x ⟨s,sl,b,c,φ,rfl⟩
  let i : Fin (L+1) := ⟨s,Nat.lt_succ_of_le sl⟩
  let a (j : Fin k) : Row.roots i.val :=
    ⟨b (φ j),(Polynomial.mem_nthRootsFinset c.pos _).mpr (c.root _)⟩
  exact Set.mem_iUnion.mpr ⟨i,a,rfl⟩

theorem contains_one (kn : k ≤ N) (lp : 0 < L) (ep : 0 ≤ ε) :
    (1 : Fin k → ℂ) ∈ centers N k L ε := by
  refine ⟨1,lp,fun _ => 1,⟨by decide,fun _ => one_pow _,ep,?_⟩,Fin.castLEEmb kn,rfl⟩
  intro j jp j1
  omega

theorem off_identity {b : Fin N → ℂ} (c : Controlled s b ε)
    (φ : Fin k ↪ Fin N) (free : A < s) (ap : 0 < A) (kp : 0 < k)
    (room : 8*((N:ℝ)+((A+1)/2:ℕ)*ε) ≤ (k:ℝ)*((A+1)/2:ℕ)) :
    b ∘ φ ≠ 1 := by
  have e := Sublist.pair_sample c φ ap kp room 1
  have u : A < s / Nat.gcd s 1 := by simpa using free
  have d := e.distance (w := fun _ => 1) u (by decide) le_rfl (fun _ _ => one_pow _)
  intro eq
  rw [eq,Sublist.retained_card] at d
  have all : ∀ i : Pair k, twin (1 : Fin k → ℂ) i = 1 := by
    intro i
    cases i <;> simp [twin]
  simp only [Farey.gap,all,div_one,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
    sum_const_zero,mul_zero] at d
  exact (Nat.cast_pos.mpr kp).not_ge d

end Growth.ScalarGrid.Perturb

end

/-! One selector for every admissible sample, including any choice of anchor. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Perturb
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Multiscale

open Growth.ScalarGrid.Sublist (pair_sample)
variable {k N A L J : ℕ} {ε : ℝ}

structure Inputs (N k A L J : ℕ) (ε : ℝ) : Prop where
  positive : 0 ≤ ε
  kn : k ≤ N
  ap : 0 < A
  lp : 0 < L
  kp : 4 ≤ k
  big : 1024 ≤ k*L
  room : 8*((N:ℝ)+((A+1)/2:ℕ)*ε) ≤ (k:ℝ)*((A+1)/2:ℕ)
  budget : k ≤ A^2*J
  divisors : ∀ r : ℕ, 0 < r → r ≤ L → divisorBudget r A J ≤ k
  sufficient : margin k L A J

theorem Inputs.family (v : Inputs N k A L J ε) :
    ∃ P : MvPolynomial (Pair k) ℂ,
      P-1 ∈ (atPoint (twin (1 : Fin k → ℂ)))^(J+1) ∧
      (∀ x ∈ centers N k L ε, x ≠ 1 → P ∈ (atPoint (twin x))^(J+1)) ∧
      P.totalDegree ≤ 132489*(k*L) ∧ mass P ≤ Real.exp (8300*(↑(k*L):ℝ)) := by
  classical
  let F := centers N k L ε
  let : Fintype F := (finite_centers N k L ε).fintype
  let a : F := ⟨1,contains_one v.kn v.lp v.positive⟩
  have witness : ∀ i : F, ∃ r : ℕ, r ≤ L ∧ ∃ b : Fin N → ℂ, Controlled r b ε ∧
      ∃ φ : Fin k ↪ Fin N, b ∘ φ = i.val := fun i => i.property
  choose r rl b c φ e using witness
  have s := fun i => pair_sample (c i) (φ i) v.ap
    (by have t := v.kp; omega) v.room L
  simp only [e] at s
  obtain ⟨P,ok,de,w⟩ := linear_pairs s Subtype.val_injective rl v.ap v.kp v.budget
    (fun i => degree_uniform v.ap (v.divisors _ (c i).pos (rl i)) L)
    (v.sufficient.small v.ap v.kp v.lp v.big) a
  refine ⟨P,?_,?_,?_,w.trans (v.sufficient.cost v.ap v.kp v.lp v.big)⟩
  · have ha := ok a
    rw [ite_eq_left rfl] at ha
    exact ha
  · intro x hx diff
    let i : F := ⟨x,hx⟩
    have e : i ≠ a := fun same => diff (congrArg Subtype.val same)
    have h := ok i
    rw [ite_eq_right e,sub_zero] at h
    exact h
  · have y : J ≤ k*L := ((Nat.le_succ J).trans (v.sufficient.jet_le v.ap v.big)).trans
      (Nat.le_mul_of_pos_right k v.lp)
    have z : (J:ℝ) ≤ ↑(k*L) := by exact_mod_cast y
    have u : (P.totalDegree:ℝ) ≤ 132489*(↑(k*L):ℝ) := by
      unfold linearBound at de
      linarith only [de,z]
    exact_mod_cast u

end Growth.ScalarGrid.Perturb

end

/-! Uniform estimates for perturbed samples after division by a common anchor. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Perturb
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Multiscale

variable {k N A L J : ℕ} {ε : ℝ}

theorem jet_bound {P : MvPolynomial (Pair k) ℂ}
    (de : P.totalDegree ≤ 132489*(k*L)) (m : mass P ≤ Real.exp (8300*(↑(k*L):ℝ))) :
    mass P * 2^P.totalDegree ≤ Real.exp (140789*(↑(k*L):ℝ)) := by
  have e := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) de).trans
    (base_exp (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 1+1) _)
  apply (mul_le_mul m e (by positivity) (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem Inputs.pointwise (v : Inputs N k A L J ε) :
    ∃ P : MvPolynomial (Pair k) ℂ,
      eval (twin (1 : Fin k → ℂ)) P = 1 ∧
      P.totalDegree ≤ 132489*(k*L) ∧ mass P ≤ Real.exp (8300*(↑(k*L):ℝ)) ∧
      ∀ {s : ℕ} {b a : Fin N → ℂ} {p : ℝ}, Controlled s b ε → A < s → s ≤ L →
        0 ≤ p → p ≤ 1/4 → (∀ i, ‖a i-b i‖ ≤ p) →
        ∀ (j : Fin N) (φ : Fin k ↪ Fin N),
        ‖eval (twin (ratio a j φ)) P‖ ≤ Real.exp (140789*(↑(k*L):ℝ)) * (4*p)^(J+1) := by
  obtain ⟨P,one,zero,de,m⟩ := v.family
  refine ⟨P,?_,de,m,?_⟩
  · have e := Ideal.pow_le_pow_right (show 1 ≤ J+1 by omega) one
    rw [pow_one,mem_at,map_sub,map_one,sub_eq_zero] at e
    exact e
  intro s b a p c free sl lo hi h j φ
  have z := ratio_controlled c j
  have nz : ratio b j φ ≠ 1 :=
    off_identity z φ free v.ap (by have t := v.kp; omega) v.room
  have point : ratio b j φ ∈ centers N k L ε := ⟨s,sl,_,z,φ,rfl⟩
  have u := Sublist.pair_sample z φ v.ap (by have t := v.kp; omega) v.room L
  have y : ∀ i, ‖twin (ratio b j φ) i‖ = 1 := u.unit
  exact (ideal_estimate (zero _ point nz) y (by positivity : 0 ≤ 4*p)
    (by linarith only [hi]) (ratio_close c h hi j φ)).trans
    (mul_le_mul_of_nonneg_right (jet_bound de m) (by positivity))

end Growth.ScalarGrid.Perturb

end
