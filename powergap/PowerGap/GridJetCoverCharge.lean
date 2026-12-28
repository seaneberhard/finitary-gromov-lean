/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetTracePowers

/-! Grid sums on subsets, tested against arbitrary nonnegative weights in the unused coordinates. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

def outer (S : Finset ι) (f : ι → ℝ) := ∏ i ∈ univ \ S, f i

def point (W : ι → β → ℝ) (x : ι → β) (i : ι) : ℝ := W i (x i)

def count (W : ι → β → ℝ) (i : ι) : ℝ := ∑ j, W i j

def Cost (y : (ι → β) → σ → ℂ) (t : ℝ) (S : Finset ι) (P : Poly) (c : ℝ) : Prop :=
  ∀ W : ι → β → ℝ, (∀ i a, 0 ≤ W i a) →
   ∑ x, mass (zoom (y x) t P) * outer S (point W x) ≤ c * outer S (count W)

variable {y : (ι → β) → σ → ℂ} {t a b : ℝ} {P Q : MvPolynomial σ ℂ} {S T : Finset ι}

omit [Fintype β] in
theorem point_nonneg {W : ι → β → ℝ} (h : ∀ i a, 0 ≤ W i a) (S : Finset ι) (x : ι → β) :
    0 ≤ outer S (point W x) := prod_nonneg fun _ _ => h _ _

theorem count_nonneg {W : ι → β → ℝ} (h : ∀ i a, 0 ≤ W i a) (S : Finset ι) :
    0 ≤ outer S (count W) := prod_nonneg fun _ _ => sum_nonneg fun _ _ => h _ _

theorem Cost.mono (h : Cost y t S P a) (ab : a ≤ b) : Cost y t S P b :=
  fun W w => (h W w).trans (mul_le_mul_of_nonneg_right ab (count_nonneg w _))

theorem Cost.sub (h : Cost y t S P a) (g : Cost y t S Q b) : Cost y t S (P-Q) (a+b) := by
  intro W w
  rw [add_mul]
  apply le_trans _ (add_le_add (h W w) (g W w))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [map_sub,← add_mul]
  exact mul_le_mul_of_nonneg_right (mass_sub _ _) (point_nonneg w _ _)

theorem cost_one (y : (ι → β) → σ → ℂ) (t : ℝ) : Cost y t ∅ 1 1 := by
  intro W _
  simp only [map_one,mass_one,one_mul,outer,sdiff_empty,point,count]
  exact (Fintype.prod_sum W).symm.le

theorem cost_zero (y : (ι → β) → σ → ℂ) (t : ℝ) (S : Finset ι) : Cost y t S 0 0 := by
  intro W _
  simp only [map_zero,mass_zero,zero_mul,sum_const_zero,le_refl]

theorem cost_sum {α : Type} (F : Finset α) {U : α → Poly} {c : α → ℝ}
    (h : ∀ j ∈ F, Cost y t S (U j) (c j)) :
    Cost y t S (∑ j ∈ F, U j) (∑ j ∈ F, c j) := by
  intro W w
  rw [sum_mul]
  apply le_trans _ (sum_le_sum fun j hj => h j hj W w)
  rw [sum_comm (s := F)]
  apply sum_le_sum
  intro x _
  rw [map_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mass_sum _ _) (point_nonneg w _ _)

end Growth.ScalarGrid.Multiscale

end

/-! Combining bounds on disjoint sets of coordinates. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

variable {S T : Finset ι} {y : (ι → β) → σ → ℂ} {t a b : ℝ}
    {P : MvPolynomial σ ℂ} {U : ι → MvPolynomial σ ℂ}

def splice (T : Finset ι) (W f : ι → β → ℝ) (i : ι) : β → ℝ :=
  if i ∈ T then f i else W i

omit [Fintype ι] [Fintype β] in
theorem splice_nonneg {W f : ι → β → ℝ} (w : ∀ i j, 0 ≤ W i j) (g : ∀ i j, 0 ≤ f i j)
    (T : Finset ι) (i : ι) (j : β) : 0 ≤ splice T W f i j := by
  unfold splice
  split
  · exact g _ _
  · exact w _ _

omit [Fintype β] in
theorem outer_split (h : T ⊆ S) (W f : ι → β → ℝ) (A : ι → (β → ℝ) → ℝ) :
    outer (S\T) (fun i => A i (splice T W f i)) =
      outer S (fun i => A i (W i)) * ∏ i ∈ T, A i (f i) := by
  have d : Disjoint (univ \ S) T := disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (h j)
  rw [outer,sdiff_sdiff_eq_sdiff_union (subset_univ T),prod_union d,outer]
  congr 1
  · apply prod_congr rfl
    intro i hi
    rw [splice,ite_eq_right (fun ht => (mem_sdiff.mp hi).2 (h ht))]
  · apply prod_congr rfl
    intro i hi
    rw [splice,ite_eq_left hi]

def Across (y : (ι → β) → σ → ℂ) (t : ℝ) (S : Finset ι) (U : ι → Poly) (a : ℝ) : Prop :=
  ∃ f : ι → β → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i ∈ S, count f i ≤ a) ∧
    ∀ i ∈ S, ∀ x, mass (zoom (y x) t (U i)) ≤ f i (x i)

theorem Across.step (u : Across y t S U a) (h : T ⊆ S) (pos : 0 ≤ b)
    (p : Cost y t (S\T) P b) :
    Cost y t S ((∏ i ∈ T, U i)*P) (a^T.card*b) := by
  obtain ⟨f,g,n,e⟩ := u
  intro W w
  apply le_trans _ ((p (splice T W f) (splice_nonneg w g T)).trans ?_)
  · apply sum_le_sum
    intro x _
    have q : outer (S\T) (point (splice T W f) x) =
        outer S (point W x) * ∏ i ∈ T, f i (x i) :=
      outer_split h W f (fun i z => z (x i))
    rw [q,map_mul,map_prod]
    have r : mass (∏ i ∈ T, zoom (y x) t (U i)) ≤ ∏ i ∈ T, f i (x i) :=
      (mass_prod _ _).trans (compare_prod (fun _ _ => mass_nonneg _) fun i hi => e i (h hi) x)
    apply (mul_le_mul_of_nonneg_right ((mass_mul _ _).trans
      (mul_le_mul_of_nonneg_right r (mass_nonneg _))) (point_nonneg w _ _)).trans
    exact le_of_eq (by ring)
  · have q : outer (S\T) (count (splice T W f)) =
        outer S (count W) * ∏ i ∈ T, count f i :=
      outer_split h W f (fun _ z => ∑ j, z j)
    rw [q]
    have r : ∏ i ∈ T, count f i ≤ a^T.card := by
      rw [← prod_const]
      exact compare_prod (fun _ _ => sum_nonneg fun _ _ => g _ _) fun i hi => n i (h hi)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r
      (count_nonneg w _)) pos).trans
    exact le_of_eq (by ring)

omit [Fintype ι] [DecidableEq ι] in
theorem Across.subset (h : Across y t S U a) (g : T ⊆ S) : Across y t T U a := by
  obtain ⟨f,w,n,e⟩ := h
  exact ⟨f,w,fun i hi => n i (g hi),fun i hi => e i (g hi)⟩

theorem Across.product (u : Across y t S U a) :
    Cost y t S (∏ i ∈ S, U i) (a^S.card) := by
  have z : Cost y t (S\S) 1 1 := by rw [sdiff_self]; exact cost_one _ _
  simpa only [mul_one] using u.step (Subset.refl _) zero_le_one z

end Growth.ScalarGrid.Multiscale

end

/-! Two elementary inequalities for the retained terms and the remaining tail. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

variable {a b c : ℝ} {S : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
theorem sum_short (S : Finset ι) (h : ℕ) (a₀ : 0 ≤ a) (c₀ : 0 ≤ c) :
    ∑ T ∈ S.powerset with T.card ≤ h, a^T.card * c ≤ (1+a)^S.card*c := by
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ c₀
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => pow_nonneg a₀ _)).trans
  simpa only [one_pow,mul_one,add_comm] using (sum_pow_mul_eq_add_pow a 1 S).le

omit [Fintype ι] in
theorem sum_long (S : Finset ι) (h : ℕ) (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) :
    ∑ T ∈ S.powerset with ¬ T.card ≤ h, a^T.card * b^(S\T).card ≤
      (16*a+b)^S.card / 16^h := by
  rw [le_div_iff₀ (by positivity),sum_mul,← sum_pow_mul_eq_add_pow]
  let f := fun T : Finset ι => (16*a)^T.card * b^(S.card-T.card)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := f)
    (filter_subset (fun T : Finset ι => ¬ T.card ≤ h) S.powerset)
    (by intros;unfold f;positivity))
  apply sum_le_sum
  intro T ht
  obtain ⟨sub,lt⟩ := mem_filter.mp ht
  rw [card_sdiff_of_subset (mem_powerset.mp sub)]
  unfold f
  rw [mul_pow,mul_comm _ ((16:ℝ)^h),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (le_of_not_ge lt)) (by positivity)) (by positivity)

end Growth.ScalarGrid.Multiscale

end

/-! The truncated product expansion and its error in the grid norm. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

variable {y : (ι → β) → σ → ℂ} {t a b c : ℝ} {S : Finset ι}
    {U V : ι → MvPolynomial σ ℂ} {H : Finset ι → MvPolynomial σ ℂ}

def retain (q : ℕ) (U : ι → Poly) (H : Finset ι → Poly) (S : Finset ι) : Poly :=
  ∑ T ∈ S.powerset with T.card ≤ q, (∏ i ∈ T, U i) * H (S\T)

def tail (q : ℕ) (U V : ι → Poly) (S : Finset ι) : Poly :=
  ∑ T ∈ S.powerset with ¬ T.card ≤ q, (∏ i ∈ T, U i) * ∏ i ∈ S\T, V i

omit [Fintype ι] in
theorem discrepancy (q : ℕ) (U V : ι → Poly) (H : Finset ι → Poly) (S : Finset ι) :
    retain q U H S - ∏ i ∈ S, (U i + V i) =
      retain q U (fun T => H T - ∏ i ∈ T, V i) S - tail q U V S := by
  rw [prod_add,← sum_filter_add_sum_filter_not _ (fun T => T.card ≤ q)]
  unfold retain tail
  simp_rw [mul_sub,sum_sub_distrib]
  rw [sub_add_eq_sub_sub]

theorem cost_retain (q : ℕ) (u : Across y t S U a) (a₀ : 0 ≤ a) (c₀ : 0 ≤ c)
    (h : ∀ T ⊆ S, Cost y t T (H T) c) :
    Cost y t S (retain q U H S) ((1+a)^S.card*c) := by
  apply Cost.mono _ (sum_short S q a₀ c₀)
  apply cost_sum
  intro T hT
  exact u.step (mem_powerset.mp (mem_filter.mp hT).1) c₀ (h _ sdiff_subset)

theorem cost_tail (q : ℕ) (u : Across y t S U a) (v : Across y t S V b)
    (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) :
    Cost y t S (tail q U V S) ((16*a+b)^S.card/16^q) := by
  apply Cost.mono _ (sum_long S q a₀ b₀)
  apply cost_sum
  intro T hT
  exact u.step (mem_powerset.mp (mem_filter.mp hT).1) (pow_nonneg b₀ _)
    (v.subset sdiff_subset).product

theorem cost_error (q : ℕ) (u : Across y t S U a) (v : Across y t S V b)
    (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (c₀ : 0 ≤ c)
    (h : ∀ T ⊆ S, Cost y t T (H T - ∏ i ∈ T, V i) c) :
    Cost y t S (retain q U H S - ∏ i ∈ S, (U i + V i))
      ((1+a)^S.card*c+(16*a+b)^S.card/16^q) := by
  rw [discrepancy]
  exact (cost_retain q u a₀ c₀ h).sub (cost_tail q u v a₀ b₀)

end Growth.ScalarGrid.Multiscale

end

/-! The error contracts when the cap is quartered and the change in each factor is small. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

theorem exp_bound : Real.exp (5/2) ≤ 16 := by
  have a := Real.exp_bound_div_one_sub_of_interval
    (x := 1/6) (by norm_num) (by norm_num)
  have e := pow_le_pow_left₀ (Real.exp_pos _).le a 15
  rw [← Real.exp_nat_mul,show (↑(15:ℕ):ℝ)*(1/6)=5/2 by norm_num] at e
  exact e.trans (by norm_num)

theorem cost_exp {n : ℕ} {a : ℝ} (p : 0 ≤ a) : (1+a)^n ≤ Real.exp (n*a) := by
  rw [Real.exp_nat_mul,add_comm]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

theorem two_exp {b : ℝ} (h : 1 ≤ b) :
    Real.exp (-3*b) + Real.exp (-2*b) ≤ Real.exp (-b) := by
  have a : Real.exp (-3*b) ≤ Real.exp (-2*b) := Real.exp_le_exp.mpr (by linarith)
  have c : 2 ≤ Real.exp b := by linarith only [Real.add_one_le_exp b,h]
  apply (add_le_add_left a _).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right c (Real.exp_nonneg _)).trans
  rw [← Real.exp_add,show b+ -2*b = -b by ring]

theorem contraction {q n : ℕ} {δ c : ℝ} (h : 1 ≤ q) (p : 0 ≤ δ)
    (low : (n:ℝ)*(33*δ) ≤ q/2) (prev : c ≤ Real.exp (-4*(q:ℝ))) :
    (1+2*δ)^n*c + (16*(2*δ)+(1+δ))^n/16^q ≤ Real.exp (-(q:ℝ)) := by
  apply le_trans _ (two_exp (by exact_mod_cast h : (1:ℝ) ≤ q))
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left prev (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right (cost_exp (by positivity)) (Real.exp_nonneg _)).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [low,Nat.cast_nonneg (α := ℝ) q]
  · have base : Real.exp (↑q*(5/2)) ≤ 16^q := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_bound _
    rw [show 16*(2*δ)+(1+δ) = 1+33*δ by ring]
    rw [div_le_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left base (Real.exp_nonneg _))
    rw [← Real.exp_add]
    exact (cost_exp (by positivity)).trans (Real.exp_le_exp.mpr (by linarith only [low]))

end Growth.ScalarGrid.Multiscale

end
