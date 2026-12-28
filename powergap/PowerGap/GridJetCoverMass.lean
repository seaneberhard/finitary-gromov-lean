/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverLoop

/-! A coefficient estimate for the entire polynomial, with no loss depending on the number of scales. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

variable {F : ℕ → ι → MvPolynomial σ ℂ} {R r : ℕ} {B : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem difference_cost (b : 1 ≤ B) (c : ∀ r ≤ R, ∀ i, mass (F r i) ≤ B^(2^r))
    (h : r < R) (i : ι) :
    mass (F (r+1) i-F r i) ≤ (4*B)^(2^(r+1)) * (1/2:ℝ)^(r+1) := by
  have u := (c r h.le i).trans (pow_le_pow_right₀ b (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.le_succ r)))
  apply (mass_sub _ _).trans
  apply (add_le_add (c _ h i) u).trans
  rw [← two_mul,mul_pow,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans b) _)
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_succ']
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show r+2 ≤ 2^(r+1) from Nat.lt_two_pow_self)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem cascade_mass (b : 1 ≤ B) (c : ∀ r ≤ R, ∀ i, mass (F r i) ≤ B^(2^r))
    (q : ℕ → ℕ) (hr : r ≤ R) (S : Finset ι) :
    mass (cascade q F r S) ≤ (4*B)^units (Fintype.card ι) q r * slack r ^ S.card := by
  have b' : 1 ≤ 4*B := by linarith
  have a := zero_le_one.trans b'
  induction r generalizing S with
  | zero =>
    rw [cascade,units,slack,pow_zero,show (2:ℝ)-1=1 by norm_num,one_pow,mul_one]
    apply (prod_cost S (c 0 hr)).trans
    rw [pow_zero,pow_one]
    exact (pow_le_pow_right₀ b (card_le_univ _)).trans
      (pow_le_pow_left₀ (zero_le_one.trans b) (by linarith) _)
  | succ r ih =>
    rw [cascade,retain]
    apply (mass_sum _ _).trans
    apply le_trans _ (allowance_sum b' (Fintype.card ι) q r S)
    apply sum_le_sum
    intro T ht
    have m := prod_cost T (difference_cost b c hr)
    have e := ih (Nat.le_of_succ_le hr) (S\T)
    rw [card_sdiff_of_subset (mem_powerset.mp (mem_filter.mp ht).1)] at e
    exact (mass_mul _ _).trans (mul_le_mul m e (mass_nonneg _) ((mass_nonneg _).trans m))

end Growth.ScalarGrid.Multiscale

end

/-! The truncated product has degree linear in the number of coordinates. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

variable {R : ℕ} {q : ℕ → ℕ} {δ : ℕ → ℝ} {F : ℕ → ι → MvPolynomial σ ℂ}
    {t B : ℝ} {w : σ → ℂ} {D : ℕ}

theorem polynomial (e : Limits (Fintype.card ι) R q δ) (z : q 0 ≤ Fintype.card ι)
    (b : 1 ≤ B) (c : ∀ r ≤ R, ∀ i, mass (F r i) ≤ B^(2^r))
    (one : ∀ r ≤ R, ∀ i, eval w (F r i) = 1)
    (deg : ∀ r ≤ R, ∀ i, (F r i).totalDegree ≤ D*2^r) :
    let k := Fintype.card ι
    let P := cascade q F R univ
    eval w P = 1 ∧ P.totalDegree ≤ D*(2*k) ∧
      mass P ≤ (4*B)^(2*k) * 2^k ∧
      ∀ (β : Type) [Fintype β] (y : (ι → β) → σ → ℂ) (t : ℝ), Input y t F R δ →
        ∑ x, mass (zoom (y x) t P) ≤ 2 := by
  have h := total_units e z
  refine ⟨cascade_one one q le_rfl _, (cascade_degree deg q le_rfl _).trans
    (Nat.mul_le_mul_left _ h), ?_, fun _ _ _ _ v => sum_bound e v⟩
  apply (cascade_mass b c q le_rfl univ).trans
  rw [card_univ]
  exact mul_le_mul (pow_le_pow_right₀ (by linarith) h)
    (pow_le_pow_left₀ (zero_le_one.trans (slack_one _)) (slack_small R) _)
    (pow_nonneg (zero_le_one.trans (slack_one _)) _) (by positivity)

end Growth.ScalarGrid.Multiscale

end

/-! Explicit dyadic cutoffs including the floors in the number of retained coordinates. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

def quota (k r : ℕ) := k / 4^r
def eps (r : ℕ) : ℝ := ((2:ℝ)^(40+10*r))⁻¹
def rounds (k : ℕ) := Nat.clog 256 k

variable {k R r : ℕ}

theorem rounds_fit (h : 4 ≤ k) : 4^rounds k ≤ k ∧ k ≤ 256^rounds k := by
  refine ⟨?_,Nat.le_pow_clog (by decide) _⟩
  by_cases p : rounds k ≤ 1
  · exact (Nat.pow_le_pow_right (by decide : 0 < 4) p).trans h
  have lo : 256^(rounds k).pred < k := Nat.pow_pred_clog_lt_self 256 (by omega)
  apply le_trans _ lo.le
  rw [show 256 = 4^4 by decide,← pow_mul,Nat.pred_eq_sub_one]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem quota_zero (k : ℕ) : quota k 0 = k := by simp [quota]

theorem quota_pos (lo : 4^R ≤ k) (h : r ≤ R) : 1 ≤ quota k r :=
  Nat.div_pos ((Nat.pow_le_pow_right (by decide) h).trans lo) (by positivity)

theorem quota_step (k r : ℕ) : 4 * quota k (r+1) ≤ quota k r := by
  rw [quota,quota,pow_succ,← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

theorem quota_lower (p : 1 ≤ quota k r) : k ≤ (4^r)*2*quota k r := by
  apply (Nat.lt_mul_div_succ k (b := 4^r) (by positivity)).le.trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (show quota k r + 1 ≤ 2 * quota k r by omega)

theorem quota_price (p : 1 ≤ quota k (r+1)) :
    (k:ℝ) * (33 * eps r) ≤ quota k (r+1) / 2 := by
  have h : k * 66 ≤ quota k (r+1) * 2^(40+10*r) := by
    apply (Nat.mul_le_mul_right 66 (quota_lower p)).trans
    rw [show 4^(r+1)*2*quota k (r+1)*66 = quota k (r+1)*(4^(r+1)*132) by ring]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_left _ (show 132 ≤ 2^8 by decide)).trans
    rw [show 4=2^2 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold eps
  rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),mul_assoc]
  norm_num
  exact_mod_cast h

theorem level_limits (lo : 4^R ≤ k) (hi : k ≤ 256^R) : Limits k R (quota k) eps := by
  refine ⟨fun _ h => quota_pos lo h, fun _ _ => by unfold eps;positivity,
    fun r _ => quota_step k r, fun _ h => quota_price (quota_pos lo h),?_⟩
  have h : k * 4 ≤ 2^(40+10*R) := by
    apply (Nat.mul_le_mul_right 4 hi).trans
    rw [show 256=2^8 by decide,show 4=2^2 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [eps,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast h

end Growth.ScalarGrid.Multiscale

end

/-! Finite orthogonality on a rotated grid of roots of unity. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

local notation "cc" => starRingEnd ℂ

theorem sq_cast (x : ℂ) : ((‖x‖^2:ℝ):ℂ) = x*cc x := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem star_unit {x : ℂ} (u : ‖x‖ = 1) : x * cc x = 1 := by
  rw [← sq_cast,u,one_pow,Complex.ofReal_one]

variable {β : Type} [Fintype β] {K : ℕ} {z : β → ℂ}

omit [Fintype β] in
theorem orthogonal (u : ∀ i, ‖z i‖ = 1) (p : ∀ i j, z i ^ K = z j ^ K)
    (inj : Function.Injective z) (i j : β) [DecidableEq β] :
    ∑ l ∈ range K, (z i * cc (z j))^l = if i = j then (K:ℂ) else 0 := by
  split
  · rename_i e
    subst j
    simp [star_unit (u i)]
  · rename_i e
    have diff : z i * cc (z j) ≠ 1 := by
      intro eq
      have co : cc (z j) ≠ 0 := right_ne_zero_of_mul_eq_one (star_unit (u j))
      exact e (inj (mul_right_cancel₀ co (eq.trans (star_unit (u j)).symm)))
    have power : (z i * cc (z j))^K = 1 := by
      rw [mul_pow,p i j,← mul_pow,star_unit (u j),one_pow]
    rw [geom_sum_eq diff,power,sub_self,zero_div]

def series (z f : β → ℂ) (l : ℕ) := ∑ i, f i * z i ^ l

theorem dual (u : ∀ i, ‖z i‖ = 1) (p : ∀ i j, z i ^ K = z j ^ K)
    (inj : Function.Injective z) (f : β → ℂ) (j : β) :
    ∑ l ∈ range K, series z f l * cc (z j ^ l) = f j * K := by
  classical
  simp only [series,sum_mul,map_pow]
  rw [sum_comm]
  simp_rw [mul_assoc,← mul_pow,← mul_sum,orthogonal u p inj]
  simp

theorem energy (u : ∀ i, ‖z i‖ = 1) (p : ∀ i j, z i ^ K = z j ^ K)
    (inj : Function.Injective z) (f : β → ℂ) :
    ∑ l ∈ range K, ‖series z f l‖^2 = (K:ℝ) * ∑ i, ‖f i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,sq_cast,mul_sum]
  have e (l : ℕ) : cc (series z f l) = ∑ j, cc (f j)*cc (z j ^ l) := by
    simp only [series,map_sum,map_mul]
  simp_rw [e,mul_sum,← mul_assoc,mul_right_comm (series z f _) (cc (f _)) _]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul,dual u p inj]
  ring

end Growth.ScalarGrid.Multiscale

end

/-! A finite Bessel bound for the geometric sum on a rotated grid. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

local notation "cc" => starRingEnd ℂ
open Growth.ScalarGrid.Farey (geom)

variable {β : Type} [Fintype β] {s K M : ℕ} {z : β → ℂ}

theorem pairing (z : β → ℂ) (M : ℕ) :
    ∑ l ∈ range M, series z (fun i => cc (geom M (z i))) l =
      ((∑ i, ‖geom M (z i)‖^2:ℝ):ℂ) := by
  rw [Complex.ofReal_sum]
  unfold series
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,sq_cast,mul_comm]
  rfl

theorem cauchy_range (f : ℕ → ℂ) (h : M ≤ K) :
    ‖∑ i ∈ range M, f i‖^2 ≤ (M:ℝ) * ∑ i ∈ range K, ‖f i‖^2 := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq (range M) (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at a
  apply ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans a).trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (by intros;positivity)) (Nat.cast_nonneg _)

theorem bessel (u : ∀ i, ‖z i‖ = 1) (p : ∀ i j, z i ^ K = z j ^ K)
    (inj : Function.Injective z) (h : M ≤ K) :
    ∑ i, ‖geom M (z i)‖^2 ≤ (M:ℝ)*K := by
  have e := cauchy_range (series z (fun i => cc (geom M (z i)))) h
  rw [pairing,Complex.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)),
    energy u p inj] at e
  simp only [Complex.norm_conj] at e
  by_cases n : (∑ i, ‖geom M (z i)‖^2:ℝ) ≤ 0
  · exact n.trans (by positivity)
  · rw [pow_two,← mul_assoc] at e
    exact le_of_mul_le_mul_right e (lt_of_not_ge n)

theorem grid_energy (sp : 0 < s) (h : s ≤ M) (u : ∀ i, ‖z i‖ = 1)
    (p : ∀ i j, z i ^ s = z j ^ s) (inj : Function.Injective z) :
    ∑ i, ‖geom M (z i)‖^2 ≤ 2*(M:ℝ)^2 := by
  let K := s * (M/s+1)
  have le : M ≤ K := (Nat.lt_mul_div_succ M sp).le
  have sh : K ≤ 2*M := by
    unfold K
    rw [mul_add,mul_one,two_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) h
  have v : ∀ i j, z i ^ K = z j ^ K := fun i j => by rw [pow_mul,p i j,← pow_mul]
  apply (bessel u v inj le).trans
  have e : (K:ℝ) ≤ 2*M := by exact_mod_cast sh
  exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

end Growth.ScalarGrid.Multiscale

end
