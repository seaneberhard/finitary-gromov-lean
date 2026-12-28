/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverCharge

/-! Uniform control of the accumulated truncation error in any subset of the coordinates. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

def cascade (q : ℕ → ℕ) (F : ℕ → ι → Poly) : ℕ → Finset ι → Poly
  | 0, S => ∏ i ∈ S, F 0 i
  | r+1, S => retain (q (r+1)) (fun i => F (r+1) i - F r i) (cascade q F r) S

variable {R : ℕ} {q : ℕ → ℕ} {δ : ℕ → ℝ} {F : ℕ → ι → MvPolynomial σ ℂ}
    {t : ℝ} {y : (ι → β) → σ → ℂ}

structure Limits (k R : ℕ) (q : ℕ → ℕ) (δ : ℕ → ℝ) : Prop where
  pos : ∀ r ≤ R, 1 ≤ q r
  nonneg : ∀ r ≤ R, 0 ≤ δ r
  shrink : ∀ r < R, 4*q (r+1) ≤ q r
  fit : ∀ r < R, (k:ℝ)*(33*δ r) ≤ q (r+1)/2
  last : (k:ℝ)*δ R ≤ 1/4

structure Input (y : (ι → β) → σ → ℂ) (t : ℝ) (F : ℕ → ι → Poly) (R : ℕ) (δ : ℕ → ℝ) :
    Prop where
  factors : ∀ r ≤ R, Across y t univ (F r) (1+δ r)
  changes : ∀ r < R, Across y t univ (fun i => F (r+1) i-F r i) (2*δ r)

theorem error_at (e : Limits (Fintype.card ι) R q δ) (v : Input y t F R δ)
    {r : ℕ} (hr : r ≤ R) (S : Finset ι) :
    Cost y t S (cascade q F r S - ∏ i ∈ S, F r i) (Real.exp (-(q r:ℝ))) := by
  induction r generalizing S with
  | zero =>
    rw [cascade,sub_self]
    exact (cost_zero _ _ _).mono (Real.exp_nonneg _)
  | succ r ih =>
    have le := Nat.le_of_succ_le hr
    have p := e.nonneg r le
    have m : (S.card:ℝ) * (33*δ r) ≤ (q (r+1):ℝ)/2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S)
        (by positivity)).trans (e.fit r hr)
    have prev : Real.exp (-(q r:ℝ)) ≤ Real.exp (-4*(q (r+1):ℝ)) := by
      rw [neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast e.shrink r hr))
    have b := cost_error (q (r+1)) ((v.changes r hr).subset (subset_univ S))
      ((v.factors r le).subset (subset_univ S)) (by positivity) (by positivity)
      (Real.exp_nonneg _) (fun T _ => ih le T)
    rw [cascade]
    simp only [sub_add_cancel] at b
    exact b.mono (contraction (e.pos _ hr) p m prev)

end Growth.ScalarGrid.Multiscale

end

/-! The sum of all the scaled norms is bounded by two. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

variable {R : ℕ} {q : ℕ → ℕ} {δ : ℕ → ℝ} {F : ℕ → ι → MvPolynomial σ ℂ}
    {t a b : ℝ} {y : (ι → β) → σ → ℂ} {P Q : MvPolynomial σ ℂ} {S : Finset ι}

theorem Cost.whole (h : Cost y t univ P a) :
    ∑ x, mass (zoom (y x) t P) ≤ a := by
  simpa [outer] using
    h (fun _ _ => 0) (by intros;exact le_rfl)

theorem Cost.add (h : Cost y t S P a) (g : Cost y t S Q b) :
    Cost y t S (P+Q) (a+b) := by
  intro W w
  rw [add_mul]
  apply le_trans _ (add_le_add (h W w) (g W w))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [map_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (mass_add _ _) (point_nonneg w _ _)

theorem last_bound {k : ℕ} (e : Limits k R q δ) : Real.exp (-(q R:ℝ)) + (1+δ R)^k ≤ 2 := by
  have h : 1 ≤ (q R:ℝ) := by exact_mod_cast e.pos R le_rfl
  have x : Real.exp (-(q R:ℝ)) ≤ 1/2 := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith only [h,Real.add_one_le_exp (q R)])
  have v := (cost_exp (n := k) (e.nonneg R le_rfl)).trans
    ((Real.exp_le_exp.mpr e.last).trans (Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num)))
  linarith only [x,v]

theorem sum_bound (e : Limits (Fintype.card ι) R q δ) (v : Input y t F R δ) :
    ∑ x, mass (zoom (y x) t (cascade q F R univ)) ≤ 2 := by
  have b := ((error_at e v le_rfl univ).add (v.factors R le_rfl).product).whole
  rw [sub_add_cancel,card_univ] at b
  exact b.trans (last_bound e)

end Growth.ScalarGrid.Multiscale

end

/-! Integer cost and coefficient budget for all the layers. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

def units (k : ℕ) (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => k
  | r+1 => units k q r + q (r+1)*2^(r+1)

def slack (r : ℕ) : ℝ := 2-(1/2:ℝ)^r

variable {q : ℕ → ℕ} {k R r : ℕ} {δ : ℕ → ℝ}

theorem spare (h : Limits k R q δ) (z : q 0 ≤ k) (hr : r ≤ R) :
    units k q r + q r*2^r ≤ 2*k := by
  induction r with
  | zero =>
    rw [units,pow_zero,mul_one,two_mul]
    exact Nat.add_le_add_left z k
  | succ r ih =>
    have p := Nat.mul_le_mul_right (2^r) (h.shrink r hr)
    rw [units,pow_succ]
    apply le_trans _ (ih (Nat.le_of_succ_le hr))
    rw [add_assoc]
    apply Nat.add_le_add_left
    exact le_trans (le_of_eq (by ring)) p

theorem total_units (h : Limits k R q δ) (z : q 0 ≤ k) :
    units k q R ≤ 2*k := (Nat.le_add_right _ _).trans (spare h z le_rfl)

theorem slack_one (r : ℕ) : 1 ≤ slack r := by
  have a := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := r)
  unfold slack
  linarith

theorem slack_small (r : ℕ) : slack r ≤ 2 := sub_le_self _ (by positivity)

theorem slack_step (r : ℕ) : (1/2:ℝ)^(r+1) + slack r = slack (r+1) := by
  unfold slack
  rw [pow_succ]
  ring

end Growth.ScalarGrid.Multiscale

end

/-! Degree and normalization of the truncated product. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

variable {F : ℕ → ι → MvPolynomial σ ℂ} {D R r : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem prod_degree {K : ℕ} {U : ι → Poly} (s : Finset ι) (h : ∀ i, (U i).totalDegree ≤ K) :
    (∏ i ∈ s, U i).totalDegree ≤ s.card*K := by
  apply (degree_prod _ _).trans
  exact (sum_le_sum fun i _ => h i).trans (by rw [sum_const,smul_eq_mul])

theorem cascade_degree (deg : ∀ r ≤ R, ∀ i, (F r i).totalDegree ≤ D*2^r)
    (q : ℕ → ℕ) (hr : r ≤ R) (S : Finset ι) :
    (cascade q F r S).totalDegree ≤ D * units (Fintype.card ι) q r := by
  induction r generalizing S with
  | zero =>
    rw [cascade,units]
    apply (prod_degree S (deg _ hr)).trans
    rw [pow_zero,mul_one,mul_comm D]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  | succ r ih =>
    have le := Nat.le_of_succ_le hr
    have h (i : ι) : (F (r+1) i - F r i).totalDegree ≤ D * 2^(r+1) :=
      (degree_sub _ _).trans (max_le (deg _ hr _) ((deg r le i).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))))
    rw [cascade,retain]
    apply degree_sum
    intro T ht
    apply (totalDegree_mul _ _).trans
    apply (Nat.add_le_add ((prod_degree T h).trans
      (Nat.mul_le_mul_right _ (mem_filter.mp ht).2)) (ih le (S\T))).trans
    rw [units]
    exact le_of_eq (by ring)

omit [Fintype ι] in
theorem cascade_one {w : σ → ℂ} (one : ∀ r ≤ R, ∀ i, eval w (F r i) = 1)
    (q : ℕ → ℕ) (hr : r ≤ R) (S : Finset ι) : eval w (cascade q F r S) = 1 := by
  induction r generalizing S with
  | zero =>
    rw [cascade,map_prod]
    exact prod_eq_one fun i _ => one 0 hr i
  | succ r ih =>
    have le := Nat.le_of_succ_le hr
    rw [cascade,retain,map_sum,sum_eq_single ∅]
    · rw [prod_empty,one_mul,ih le]
    · intro T _ ne
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
      rw [map_mul,map_prod,prod_eq_zero hi,zero_mul]
      rw [map_sub,one _ hr,one _ le,sub_self]
    · intro no
      exact (no (by simp)).elim

end Growth.ScalarGrid.Multiscale

end

/-! Coefficient bookkeeping with a summable allowance per selected coordinate. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

variable {M : ℝ} {q : ℕ → ℕ} {k r : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem prod_cost {a : ℝ} {U : ι → Poly} (S : Finset ι) (c : ∀ i, mass (U i) ≤ a) :
    mass (∏ i ∈ S, U i) ≤ a^S.card :=
  (mass_prod _ _).trans ((compare_prod (fun _ _ => mass_nonneg _)
    (fun i _ => c i)).trans (by rw [prod_const]))

theorem allowance_step (m : 1 ≤ M) (k : ℕ) (q : ℕ → ℕ) (r : ℕ)
    {n s : ℕ} (short : n ≤ q (r+1)) :
    (M^(2^(r+1)) * (1/2:ℝ)^(r+1))^n * (M^units k q r * slack r ^ (s-n)) ≤
      M^units k q (r+1) * (((1/2:ℝ)^(r+1))^n * slack r ^ (s-n)) := by
  have a := zero_le_one.trans m
  have b := zero_le_one.trans (slack_one r)
  rw [mul_pow,← pow_mul]
  calc
    _ = M^(units k q r+n*2^(r+1)) * (((1/2:ℝ)^(r+1))^n * slack r ^ (s-n)) := by
      rw [pow_add M,mul_comm (2^(r+1)) n]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [units]
      exact pow_le_pow_right₀ m (Nat.add_le_add_left (Nat.mul_le_mul_right _ short) _)

omit [Fintype ι] [DecidableEq ι] in
theorem allowance_sum (m : 1 ≤ M) (k : ℕ) (q : ℕ → ℕ) (r : ℕ) (S : Finset ι) :
    ∑ T ∈ S.powerset with T.card ≤ q (r+1),
       (M^(2^(r+1)) * (1/2:ℝ)^(r+1))^T.card * (M^units k q r * slack r ^ (S.card-T.card))
       ≤ M^units k q (r+1) * slack (r+1)^S.card := by
  have a := zero_le_one.trans m
  have b := zero_le_one.trans (slack_one r)
  rw [← slack_step,← sum_pow_mul_eq_add_pow,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun T : Finset ι => T.card ≤ q (r+1)) S.powerset) (by intros;positivity))
  exact sum_le_sum fun _ h => allowance_step m k q r (mem_filter.mp h).2

end Growth.ScalarGrid.Multiscale

end
