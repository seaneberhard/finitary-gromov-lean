/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeriesFinite
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Trace identities in a unitary basis with first column an eigenvector. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

open Growth.ScalarGrid.Traces (powerSum term)

theorem Spectrum.zero (V W : Mat 0) : Spectrum V W (fun _ => 0) := by
  intro s
  simp [powerSum,tr,Matrix.trace]

theorem Spectrum.unturn {U V Y : Mat n} {z : Fin n → ℂ}
    (h : U ∈ unitary (Mat n)) (e : Spectrum (turn U V) (turn U Y) z) :
    Spectrum V Y z := by
  intro s
  rw [← tr_turn h,turn_mul h,turn_pow h,turn_pow h,e]

variable {V Y : Mat (n+1)} {a : ℂ} {z : Fin n → ℂ}

theorem Spectrum.cons (x : Lead V a) (e : Y*V = 1) (b : Spectrum (cut V) (cut Y) z) :
    Spectrum V Y (Fin.cons a z) := by
  intro s
  have q := x.inv e
  rw [((x.pow s.1).mul (q.pow s.2)).split,(x.pow s.1).cut_mul,x.cut_pow,q.cut_pow,b]
  rw [powerSum,powerSum,Fin.sum_univ_succ (n := n)]
  simp [term]

theorem Lead.inverse_cut (x : Lead V a) (e : Y*V = 1) : cut Y * cut V = 1 := by
  rw [← (x.inv e).cut_mul,e,cut_one]

theorem Lead.near (x : Lead V a) (s : ℕ) (ξ : ℂ) :
    ‖a^s - ξ‖ ≤ ‖V^s - ξ • (1 : Mat (n+1))‖ := by
  have e := entry_le (V^s - ξ • (1 : Mat (n+1))) 0 0
  simpa only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,
    (x.pow s).corner] using e

theorem Lead.cut_near (x : Lead V a) (s : ℕ) (ξ : ℂ) :
    ‖cut V^s - ξ • (1 : Mat n)‖ ≤ ‖V^s - ξ • (1 : Mat (n+1))‖ := by
  rw [← x.cut_pow,← cut_scalar]
  exact cut_le _

end Growth.ScalarGrid.Compression

end

/-! A single spectral list with all scalar-return bounds, for arbitrary invertible matrices. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

theorem turn_near {U : Mat n} (h : U ∈ unitary (Mat n)) (V : Mat n) (s : ℕ) (ξ : ℂ) :
    ‖turn U V^s - ξ • (1 : Mat n)‖ ≤ ‖V^s - ξ • (1 : Mat n)‖ := by
  rw [← turn_pow h,← turn_scalar h]
  exact turn_le h _

theorem schur {V Y : Mat n} (e : Y * V = 1) :
    ∃ z : Fin n → ℂ, Spectrum V Y z ∧
      ∀ (s : ℕ) (ξ : ℂ) (i : Fin n), ‖z i ^ s - ξ‖ ≤ ‖V^s - ξ • (1 : Mat n)‖ := by
  induction n with
  | zero =>
    exact ⟨_,Spectrum.zero V Y,fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,U,hU,x⟩ := first_lead V
    have iu : turn U Y * turn U V = 1 := by rw [← turn_mul hU,e,turn_one hU]
    obtain ⟨w,b,q⟩ := ih (x.inverse_cut iu)
    refine ⟨_,Spectrum.unturn hU (Spectrum.cons x iu b),?_⟩
    intro s ξ i
    apply le_trans _ (turn_near hU V s ξ)
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact x.near s ξ
    | succ i =>
      rw [Fin.cons_succ]
      exact (q s ξ i).trans (x.cut_near s ξ)

open Growth.ScalarGrid.Perturb (Fits)
open Growth.ScalarGrid.Traces (powerSum term)

def ScalarTests (V : Mat n) (s : ℕ) (ε p : ℝ) : Prop :=
  (∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ‖V^s - ξ • (1 : Mat n)‖ ≤ p) ∧
  ∀ j : ℕ, 0 < j → j < s → 2*j ≠ s → ‖tr n (V^j)‖ + n*(j*p) ≤ ε

theorem spectral_tests {V Y : Mat n} {s : ℕ} {ε p : ℝ}
    (c : ‖V‖ ≤ 1) (e : Y * V = 1) (h : ScalarTests V s ε p) :
    ∃ z : Fin n → ℂ, Spectrum V Y z ∧ Fits s z ε p := by
  obtain ⟨z,hz,t⟩ := schur e
  obtain ⟨ξ,hξ,b⟩ := h.1
  refine ⟨z,hz,?_,⟨ξ,hξ,fun i => (t s ξ i).trans b⟩,?_⟩
  · intro i
    have a := t 1 0 i
    simp only [pow_one,sub_zero,zero_smul] at a
    exact a.trans c
  intro j lo hi d
  have r : tr n (V^j) = ∑ i, z i ^ j := by
    simpa [powerSum,term] using hz (j,0)
  rw [← r]
  exact h.2 j lo hi d

end Growth.ScalarGrid.Compression

end

/-! Uniform control when the second argument is the adjoint. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

open ContinuousLinearMap

theorem complement_bound (A : Vec n →L[ℂ] Vec n) (h : ‖A‖ ≤ 1) :
    ‖1 - A * star A‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [sub_apply,one_apply_eq_self,mul_apply_eq_comp,star_eq_adjoint,one_mul]
  have q : ‖A (adjoint A x)‖ ≤ ‖adjoint A x‖ := by
    apply (A.le_opNorm _).trans
    exact mul_le_of_le_one_left (norm_nonneg _) h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ),← adjoint_inner_left,inner_self_eq_norm_sq]
  have r := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr q
  linarith only [r,sq_nonneg ‖adjoint A x‖]

theorem residual_bound (V : Mat n) (h : ‖V‖ ≤ 1) :
    ‖1 - V * star V‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM,map_sub,map_one,map_mul,map_star]
  apply complement_bound
  rwa [Matrix.l2_opNorm_toEuclideanCLM]

theorem inverse_of_close {V W : Mat n} (h : ‖1 - V * W‖ < 1) :
    ∃ Y : Mat n, Y * V = 1 := by
  have r := isUnit_one_sub_of_norm_lt_one h
  rw [sub_sub_cancel] at r
  have u : IsUnit V := isUnit_of_mul_isUnit_left r
  exact ⟨↑u.unit⁻¹,Units.inv_mul_eq_one.mpr u.unit_spec⟩

end Growth.ScalarGrid.Compression

end

/-! A scalar return controls the unitarity defect of the compression. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

open ContinuousLinearMap

variable [NeZero n] {s : ℕ} {ξ : ℂ} {p : ℝ}

theorem lower_return (A : Vec n →L[ℂ] Vec n) (h : ‖A‖ ≤ 1)
    (sp : 0 < s) (a : ‖ξ‖ = 1) (b : ‖A^s - ξ • 1‖ ≤ p) (x : Vec n) :
    (1-p) * ‖x‖ ≤ ‖A x‖ := by
  have q : ‖(A^s - ξ • 1) x‖ ≤ p * ‖x‖ :=
    (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [sub_apply,smul_apply,one_apply_eq_self,norm_sub_rev] at q
  have w := (norm_sub_norm_le (ξ • x) ((A^s) x)).trans q
  rw [norm_smul,a,one_mul] at w
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero sp.ne'
  apply le_trans (b := ‖(A^(t+1)) x‖)
  · linarith only [w]
  rw [pow_succ,mul_apply_eq_comp]
  apply (le_opNorm _ _).trans
  exact mul_le_of_le_one_left (norm_nonneg _) ((norm_pow_le _ _).trans
    (pow_le_one₀ (norm_nonneg _) h))

theorem defect_return (A : Vec n →L[ℂ] Vec n) (h : ‖A‖ ≤ 1)
    (sp : 0 < s) (a : ‖ξ‖ = 1) (b : ‖A^s - ξ • 1‖ ≤ p)
    (le : p ≤ 1) : ‖1-star A*A‖ ≤ 2*p := by
  have pn := (norm_nonneg _).trans b
  rw [norm_eq_iSup_rayleighQuotient]
  swap
  · intro x y
    change inner ℂ (x - star A (A x)) y = inner ℂ x (y - star A (A y))
    rw [inner_sub_left,inner_sub_right,star_eq_adjoint,adjoint_inner_left,adjoint_inner_right]
  apply ciSup_le
  intro x
  have w := lower_return A h sp a b x
  have q := (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr le) (norm_nonneg _)) (norm_nonneg _)).mpr w
  have u : ‖A x‖ ≤ ‖x‖ := (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  have v := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr u
  rw [rayleighQuotient,reApplyInnerSelf_apply,sub_apply,one_apply_eq_self,mul_apply_eq_comp,
    star_eq_adjoint,inner_sub_left,adjoint_inner_left,map_sub,inner_self_eq_norm_sq,
    inner_self_eq_norm_sq,abs_div,abs_sq,abs_of_nonneg (sub_nonneg.mpr v)]
  by_cases xo : x = 0
  · simpa [xo] using (show 0 ≤ 2*p by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith only [q,sq_nonneg (p*‖x‖)]

end Growth.ScalarGrid.Compression

end

/-! Quantitative almost unitarity for all scalar returns. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

variable {s : ℕ} {ξ : ℂ} {p : ℝ}

theorem adjoint_defect [NeZero n] {V : Mat n} (h : ‖V‖ ≤ 1)
    (sp : 0 < s) (a : ‖ξ‖ = 1) (b : ‖V^s - ξ • 1‖ ≤ p)
    (le : p ≤ 1) : ‖1-V*star V‖ ≤ 2*p := by
  have q : ‖star V ^ s - star ξ • (1 : Mat n)‖ ≤ p := by
    rw [← norm_star,star_sub,star_pow,star_smul,star_one,star_star,star_star]
    exact b
  let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have u : ‖f (star V) ^ s - star ξ • 1‖ ≤ p := by
    rw [← map_one f,← map_smul,← map_pow,← map_sub,Matrix.l2_opNorm_toEuclideanCLM]
    exact q
  have t : ‖f (star V)‖ ≤ 1 := by rwa [Matrix.l2_opNorm_toEuclideanCLM,norm_star]
  have e := defect_return (f (star V)) t sp ((norm_star _).trans a) u le
  rw [← map_star,star_star,← map_mul,← map_one f,← map_sub,
    Matrix.l2_opNorm_toEuclideanCLM] at e
  exact e

theorem close_endpoint {x y K : ℝ} {j : ℕ} (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1/2 → x ≤ y+K*(2*t)^(j+1)) : x ≤ y := by
  by_contra! r
  have d : 0 < x-y := sub_pos.mpr r
  let t := min ((1:ℝ)/2) ((x-y)/(4*(K+1)))
  have tp : 0 < t := by unfold t; positivity
  have tb : t ≤ 1/2 := min_le_left _ _
  have ta : t ≤ (x-y)/(4*(K+1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at ta
  have l : (2*t)^(j+1) ≤ 2*t := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by linarith only [tb]))
  linarith only [h t tp tb,ta,tp,d,mul_le_mul_of_nonneg_left l hK]

end Growth.ScalarGrid.Compression

end
