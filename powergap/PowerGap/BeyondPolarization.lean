/- Growth project. A finite polarization identity for the moment comparison.
   Apache-2.0.

   The alternating signs are taken over all subsets, including the empty
   subset. The power of the linear form is the exact number of slots.
   The total variation bound includes the normalization by that number.
-/
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public noncomputable section
namespace Growth.Polarize
open Finset
open scoped RealInnerProductSpace Matrix BigOperators
set_option maxHeartbeats 620000
variable {ι : Type*}

def delta (s : Finset ι) (x : ι → ℝ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, (-1:ℝ)^(s.card+t.card) * (b + ∑ i ∈ t, x i)^n

theorem shifted [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (x : ι → ℝ) (b : ℝ) (n : ℕ) :
    delta (insert i s) x b n = delta s x (b+x i) n - delta s x b n := by
  unfold delta
  rw [sum_powerset_insert hi, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have h : i ∉ t := notMem_of_mem_powerset_of_notMem ht hi
  rw [card_insert_of_notMem hi, card_insert_of_notMem h, sum_insert h,
      show s.card+1+(t.card+1) = s.card+t.card+2 by omega,
      show s.card+1+t.card = s.card+t.card+1 by omega, pow_succ, pow_succ,
      add_assoc b]
  ring

theorem jump (u v : ℝ) (n : ℕ) :
    (u+v)^n-u^n = ∑ j ∈ range n, u^j*v^(n-j)*(n.choose j : ℝ) := by
  rw [add_pow, sum_range_succ]
  simp

theorem shifted_sum [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (x : ι → ℝ) (b : ℝ) (n : ℕ) :
    delta (insert i s) x b n =
      ∑ j ∈ range n, delta s x b j * (x i)^(n-j) * (n.choose j : ℝ) := by
  rw [shifted hi]
  unfold delta
  rw [← sum_sub_distrib]
  simp_rw [sum_mul]
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sub, add_right_comm b, jump, mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem vanish (s : Finset ι) (x : ι → ℝ) (b : ℝ) (n : ℕ) (h : n < s.card) :
    delta s x b n = 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp at h
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [shifted_sum hi]
    refine sum_eq_zero fun j hj => ?_
    rw [ih j (by rw [mem_range] at hj; omega), zero_mul, zero_mul]

theorem full (s : Finset ι) (x : ι → ℝ) (b : ℝ) :
    delta s x b s.card = (s.card.factorial : ℝ) * ∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [delta]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, shifted_sum hi, sum_range_succ,
        sum_eq_zero (f := fun j => delta s x b j * x i ^ (s.card+1-j) *
          ((s.card+1).choose j : ℝ)) (fun j hj => by
          rw [vanish _ _ _ _ (mem_range.mp hj), zero_mul, zero_mul]),
        ih, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right,
        Nat.factorial_succ, prod_insert hi, Nat.cast_mul]
    ring

variable [Fintype ι]
def coeff (t : Finset ι) : ℝ :=
  (-1:ℝ)^(Fintype.card ι+t.card) / (Fintype.card ι).factorial

theorem polar (x : ι → ℝ) :
    (∏ i, x i) = ∑ t : Finset ι, coeff t * (∑ i ∈ t, x i)^(Fintype.card ι) := by
  classical
  have h := full univ x 0
  simp only [card_univ, delta, powerset_univ, zero_add] at h
  have pos : (0:ℝ) < (Fintype.card ι).factorial := by positivity
  apply mul_left_cancel₀ pos.ne'
  rw [← h, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, coeff, mul_div_cancel₀ _ pos.ne']

theorem mass :
    (∑ t : Finset ι, |coeff t|) * (Fintype.card ι : ℝ)^(Fintype.card ι)
      ≤ (2 * Real.exp 1)^(Fintype.card ι) := by
  classical
  have val (t : Finset ι) : |coeff t| = ((Fintype.card ι).factorial : ℝ)⁻¹ := by
    unfold coeff
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity),
        one_div]
  simp_rw [val]
  rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_nat_mul, mul_one, mul_comm, ← div_eq_mul_inv]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def partialSum (x : ι → E) (t : Finset ι) := ∑ i ∈ t, x i

theorem polar_inner (x : ι → E) (v : E) :
    (∏ i, ⟪v, x i⟫) =
      ∑ t : Finset ι, coeff t * ⟪v,partialSum x t⟫ ^ Fintype.card ι := by
  simp_rw [partialSum, inner_sum]
  exact polar (fun i => ⟪v,x i⟫)

end Growth.Polarize
end


/- Growth project. Moments of sums from a finite family.
   Apache-2.0.

   'Cap y p b' bounds the normalized p-th moment against every test vector.
   The theorem 'accumulation' bounds the moment of order 2p of a sum from
   independent copies of y. The theorem 'block_bound' handles every subset
   in the polarization formula 'power_product'.
-/

@[expose] public noncomputable section
namespace Growth.Accumulation
open Finset
open scoped RealInnerProductSpace BigOperators
set_option maxHeartbeats 620000
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem jensen (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (p : ℕ) :
    (𝔼 i, f i)^p ≤ 𝔼 i, f i ^ p := by
  let w : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
  have pos : (0:ℝ) < Fintype.card ι := by positivity
  have hw : ∑ i, w i = 1 := by
    rw [show w = fun _ => (Fintype.card ι : ℝ)⁻¹ from rfl, sum_const,
      nsmul_eq_mul, card_univ, mul_inv_cancel₀ pos.ne']
  have t := (convexOn_pow p).map_sum_le (t := univ) (w := w) (p := f)
    (fun _ _ => inv_nonneg.mpr pos.le) hw (fun i _ => hf i)
  simp only [smul_eq_mul,w,← mul_sum] at t
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, div_eq_inv_mul]
  exact t

theorem half_moment (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (p : ℕ) {A : ℝ}
    (h : (𝔼 i, ((f i)^2) ^ p) ≤ A ^ p) :
    (𝔼 i, f i ^ p)^2 ≤ A ^ p := by
  apply le_trans (jensen (fun i => f i ^ p) (fun i => pow_nonneg (hf i) _) 2)
  convert h using 1
  exact expect_congr rfl fun i _ => pow_right_comm _ _ _

theorem two_term (x y A B : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 0 < A) (hB : 0 < B) (p : ℕ) :
    (x+y)^p ≤ (A+B)^p * (A/(A+B)*((x/A)^p) + B/(A+B)*((y/B)^p)) := by
  have hs : 0 < A+B := by positivity
  have t := (convexOn_pow p).2 (show x/A ∈ Set.Ici (0:ℝ) from div_nonneg hx hA.le)
    (show y/B ∈ Set.Ici (0:ℝ) from div_nonneg hy hB.le)
    (show 0 ≤ A/(A+B) by positivity) (show 0 ≤ B/(A+B) by positivity)
    (by rw [← add_div,div_self hs.ne'])
  simp only [smul_eq_mul] at t
  rw [show A/(A+B)*(x/A)+B/(A+B)*(y/B) = (x+y)/(A+B) by field_simp,
      div_pow] at t
  rw [mul_comm ((A+B)^p)]
  exact (div_le_iff₀ (pow_pos hs p)).mp t

omit [Nonempty ι] in
theorem triangle (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {p : ℕ} {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (fa : (𝔼 i, (f i)^p) ≤ A^p) (gb : (𝔼 i, (g i)^p) ≤ B^p) :
    (𝔼 i, (f i + g i)^p) ≤ (A+B)^p := by
  apply le_trans (expect_le_expect (s := univ)
    (fun i _ => two_term _ _ _ _ (hf i) (hg i) ha hb p))
  simp_rw [div_pow,div_eq_mul_inv,← mul_expect,expect_add_distrib,← mul_expect,← expect_mul]
  have f1 : (𝔼 i, (f i)^p) * (A^p)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact fa
  have g1 : (𝔼 i, (g i)^p) * (B^p)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact gb
  have t := add_le_add (mul_le_mul_of_nonneg_left f1
      (show 0 ≤ A * (A + B)⁻¹ by positivity))
    (mul_le_mul_of_nonneg_left g1 (show 0 ≤ B * (A + B)⁻¹ by positivity))
  rw [mul_one, mul_one, ← add_mul, mul_inv_cancel₀ (by positivity)] at t
  exact mul_le_of_le_one_right (by positivity) t

variable {σ E : Type*} [Fintype σ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Cap (y : ι → E) (p : ℕ) (b : ℝ) : Prop :=
  ∀ u : E, (𝔼 i, |⟪u,y i⟫|^p) ≤ (b * ‖u‖)^p

theorem refresh [DecidableEq σ] (i : σ) (F : (σ → ι) → ℝ) :
    (𝔼 f, F f) = 𝔼 f : σ → ι, 𝔼 j : ι, F (Function.update f i j) := by
  let e : ((σ → ι) × ι) ≃ ((σ → ι) × ι) :=
    Equiv.mk (fun x => (Function.update x.1 i x.2, x.1 i))
      (fun x => (Function.update x.1 i x.2, x.1 i))
      (by intro x; simp) (by intro x; simp)
  have t := Fintype.expect_equiv e
    (fun x => F (Function.update x.1 i x.2)) (fun x => F x.1) (fun x => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at t
  simpa only [expect_const univ_nonempty] using t.symm

omit [InnerProductSpace ℝ E] in
theorem scalar_step {b A : ℝ} (ha : 0 < A)
    (small : b^2 * A ≤ 9) (p : ℕ) (v : ι → E)
    (old : (𝔼 i, (‖v i‖^2)^p) ≤ A^p) :
    (𝔼 i, (b * ‖v i‖)^p) ≤ 3^p := by
  simp_rw [mul_pow,← mul_expect]
  have t := half_moment (fun i => ‖v i‖) (fun i => norm_nonneg _) p old
  have a : (b^p * (𝔼 i, ‖v i‖^p))^2 ≤ ((3:ℝ)^p)^2 := by
    rw [mul_pow,pow_right_comm b,pow_right_comm (3:ℝ)]
    refine le_trans (mul_le_mul_of_nonneg_left t (by positivity)) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num; exact small) _
  exact le_of_sq_le_sq a (by positivity)

theorem next_norm {b A : ℝ} (ha : 0 < A) (small : b^2*A ≤ 9)
    {p : ℕ} (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1) (cap : Cap y p b)
    {c : ℝ} (hc : |c| ≤ 1) {J : Type*} [Fintype J] [Nonempty J] (v : J → E)
    (old : (𝔼 i, (‖v i‖^2)^p) ≤ A^p) :
    (𝔼 i, 𝔼 j, (‖v i + c • y j‖^2)^p) ≤ (A+7)^p := by
  let f : J × ι → ℝ := fun ij => ‖v ij.1‖^2
  let g : J × ι → ℝ := fun ij => 2 * |⟪v ij.1,y ij.2⟫|
  have f0 : ∀ ij, 0 ≤ f ij := fun ij => sq_nonneg _
  have g0 : ∀ ij, 0 ≤ g ij := fun ij => by dsimp [g]; positivity
  have fA : (𝔼 ij, (f ij)^p) ≤ A^p := by
    rw [← univ_product_univ, expect_product]
    simpa only [f,expect_const univ_nonempty] using old
  have gB : (𝔼 ij, (g ij)^p) ≤ 6^p := by
    rw [← univ_product_univ, expect_product]
    simp only [g, mul_pow,← mul_expect]
    rw [show (6:ℝ)=2*3 by norm_num, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans (expect_le_expect (fun i _ => cap (v i)))
      (scalar_step ha small p v old)
  have y1 (j : ι) : ‖c • y j‖^2 ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact pow_le_one₀ (by positivity) (le_trans (mul_le_of_le_one_left (norm_nonneg _) hc) (unit j))
  have t := triangle f g f0 g0 ha (by norm_num) fA gB
  have u := triangle (fun ij => f ij + g ij) (fun _ => 1)
    (fun ij => add_nonneg (f0 ij) (g0 ij)) (fun _ => zero_le_one)
    (by positivity) one_pos t (by rw [expect_const univ_nonempty])
  rw [show A+6+1=A+7 by ring,← univ_product_univ,expect_product] at u
  refine le_trans (expect_le_expect fun i _ => expect_le_expect fun j _ => ?_) u
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ p
  simp only [norm_add_sq_real, real_inner_smul_right, f, g]
  have hi : c*⟪v i,y j⟫ ≤ |⟪v i,y j⟫| := le_trans (le_abs_self (c*⟪v i,y j⟫)) (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hc)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by norm_num))) (y1 j)

theorem on_subset [Nonempty σ] [DecidableEq σ] {p : ℕ} (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1)
    {b : ℝ} (scale : b^2 * (Fintype.card σ : ℝ) ≤ 1)
    (cap : Cap y p b) (a : σ → ℝ) (ha : ∀ i, |a i| ≤ 1) (s : Finset σ) :
    (𝔼 z : σ → ι, (‖∑ j ∈ s, a j • y (z j)‖^2)^p) ≤ (2+7*(s.card:ℝ))^p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, norm_zero, card_empty, Nat.cast_zero,expect_const univ_nonempty]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  | @insert i s h ih =>
    have ht : (s.card:ℝ) ≤ Fintype.card σ := by exact_mod_cast card_le_univ s
    have n1 : 1 ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
    have small : b^2 * (2+7*(s.card:ℝ)) ≤ 9 := by
      have hh := mul_le_mul_of_nonneg_left
        (show 2+7*(s.card:ℝ) ≤ 9*(Fintype.card σ:ℝ) by linarith) (sq_nonneg b)
      linarith
    let v (z : σ → ι) := ∑ j ∈ s, a j • y (z j)
    have step := next_norm (by positivity) small y unit cap (ha i) v ih
    rw [card_insert_of_notMem h, Nat.cast_add, Nat.cast_one,
      show (2:ℝ)+7*((s.card:ℝ)+1)=2+7*(s.card:ℝ)+7 by ring,refresh i]
    refine le_trans (le_of_eq ?_) step
    refine expect_congr rfl fun z _ => expect_congr rfl fun t _ => ?_
    rw [sum_insert h, Function.update_self, add_comm]
    have hrest : (∑ j ∈ s, a j • y (Function.update z i t j)) = v z :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
    rw [hrest]

theorem accumulation [Nonempty σ] [DecidableEq σ] {m p : ℕ} (hm : m = 2*p)
    (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1)
    {b : ℝ} (scale : b^2 * (Fintype.card σ : ℝ) ≤ 1)
    (cap : Cap y p b) (a : σ → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    (𝔼 z : σ → ι, ‖∑ j, a j • y (z j)‖^m) ≤
      (3*Real.sqrt (Fintype.card σ))^m := by
  have h := on_subset y unit scale cap a ha univ
  rw [card_univ] at h
  simp_rw [hm,pow_mul]
  refine le_trans h (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have n1 : 1 ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith

open Polarize
variable {r k : ℕ}

def slots (y : ι → E) (z : Fin r → ι) : Fin r × Fin k → E :=
  fun ij => y (z ij.1)

def mult (t : Finset (Fin r × Fin k)) (i : Fin r) : ℝ :=
  ((t.filter (fun j => j.1 = i)).card : ℝ)

theorem mult_le (t : Finset (Fin r × Fin k)) (i : Fin r) : mult t i ≤ k := by
  unfold mult
  rw [Nat.cast_le]
  refine le_trans (b := (univ : Finset (Fin k)).card) ?_ (by simp)
  refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
  intro x hx y hy e
  exact Prod.ext (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) e

omit [Fintype ι] [Nonempty ι] in
theorem group (y : ι → E) (z : Fin r → ι) (t : Finset (Fin r × Fin k))
    (hk : 0 < k) :
    partialSum (slots y z) t =
      (k:ℝ) • ∑ i, (mult t i / k) • y (z i) := by
  have h : 0 < (k:ℝ) := by positivity
  unfold partialSum
  rw [← sum_fiberwise t Prod.fst (slots y z), smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_div_cancel₀ _ h.ne']
  unfold mult
  rw [Nat.cast_smul_eq_nsmul, ← sum_const]
  exact sum_congr rfl fun j hj => by rw [slots, (mem_filter.mp hj).2]

theorem block_bound {m p : ℕ} (hm : m = 2*p)
    (hr : 0 < r) (hk : 0 < k) (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1)
    {b : ℝ} (scale : b^2 * (r:ℝ) ≤ 1) (cap : Cap y p b)
    (t : Finset (Fin r × Fin k)) :
    (𝔼 z : Fin r → ι, ‖partialSum (slots y z) t‖^m) ≤
       ((k:ℝ)*(3*Real.sqrt r))^m := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have sk : 0 < (k:ℝ) := by positivity
  have ha (i : Fin r) : |mult t i / k| ≤ 1 := by
    have hn : 0 ≤ mult t i := by unfold mult; positivity
    rw [abs_of_nonneg (by positivity), div_le_iff₀ sk, one_mul]
    exact mult_le t i
  have h := accumulation (σ := Fin r) hm y unit
    (b := b) (by rwa [Fintype.card_fin]) cap (fun i => mult t i / k) ha
  rw [Fintype.card_fin,mul_pow] at h
  simp_rw [group y _ t hk,norm_smul,Real.norm_eq_abs,abs_of_pos sk,mul_pow,← mul_expect]
  exact mul_le_mul_of_nonneg_left h (by positivity)

omit [Nonempty ι] in
theorem power_product (y : ι → E) (u : E) (r k : ℕ) :
    (𝔼 i, ⟪u,y i⟫^k)^r =
    𝔼 z : Fin r → ι, ∑ t : Finset (Fin r × Fin k),
      coeff t * ⟪u,partialSum (slots y z) t⟫^(r*k) := by
  rw [expect_pow,Fintype.piFinset_univ]
  refine expect_congr rfl fun z _ => ?_
  have h := polar_inner (slots (k := k) y z) u
  rw [Fintype.prod_prod_type,Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  simpa only [slots,prod_const,card_univ,Fintype.card_fin] using h

end Growth.Accumulation
end

/- Growth project. A finite dimension-free moment inequality for incidences.
   Apache-2.0.

   The theorem 'interpolate' compares short mixed moments with two linear
   projection bounds on one family and one longer moment on the other.
   The theorem 'alternatives' uses an incidence lower bound, returning a
   signed cap at one of two scales or a large moment. All sums use uniform
   measures. No growth theorem is asserted.
-/

@[expose] public noncomputable section
namespace Growth.Interpolation
open Finset Polarize Accumulation
open scoped RealInnerProductSpace Matrix BigOperators
set_option maxHeartbeats 740000
variable {ι J E : Type*} [Fintype ι] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gram (z : J → E) (m : ℕ) : Matrix J J ℝ :=
  Matrix.of fun i j => ⟪z i,z j⟫^m

omit [Fintype J] in
theorem positive (z : J → E) (m : ℕ) : (gram z m).PosSemidef := by
  induction m with
  | zero =>
    convert Matrix.posSemidef_gram ℝ (fun _ : J => (1 : ℝ)) using 1
    ext i j
    simp [gram]
  | succ m ih =>
    convert ih.hadamard (Matrix.posSemidef_gram ℝ z) using 1
    ext i j
    simp [gram, pow_succ]

def form (m : ℕ) (z : J → E) (w : J → ℝ) (x : E) : ℝ :=
  ∑ j, w j * ⟪x,z j⟫^m

theorem schwarz_raw (z : J → E) (m : ℕ) (a b : J → ℝ) :
    (∑ i, a i * form m z b (z i))^2 ≤
      (∑ i, a i * form m z a (z i)) * (∑ i, b i * form m z b (z i)) := by
  classical
  let T : Matrix (Fin 2) J ℝ := Matrix.of fun x => if x = 0 then a else b
  let A := T * gram z m * Tᴴ
  have h : A.PosSemidef := (positive z m).mul_mul_conjTranspose_same T
  have val (x y : Fin 2) :
      A x y = ∑ i, T x i * form m z (T y) (z i) := by
    simp only [A,Matrix.mul_assoc,Matrix.mul_apply,Matrix.conjTranspose_apply, star_trivial,
      form, gram,Matrix.of_apply]
    exact sum_congr rfl fun i _ => by
      congr 1
      exact sum_congr rfl fun j _ => mul_comm _ _
  have hy : A 1 0 = A 0 1 := by simpa using congrFun (congrFun h.isHermitian.eq 0) 1
  have hd := h.det_nonneg
  rw [Matrix.det_fin_two,hy,← sq] at hd
  have h0 : T 0 = a := rfl
  have h1 : T 1 = b := rfl
  simpa only [val,h0,h1] using sub_nonneg.mp hd

theorem expectation (f : ι → ℝ) :
    (∑ i, (Fintype.card ι : ℝ)⁻¹ * f i) = 𝔼 i, f i := by
  rw [← mul_sum,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

theorem schwarz (x : ι → E) (z : J → E) (w : J → ℝ) (m : ℕ) :
    (𝔼 i, form m z w (x i))^2 ≤
      (𝔼 i, 𝔼 j, ⟪x i,x j⟫^m) * (∑ i, w i * form m z w (z i)) := by
  let a : ι ⊕ J → ℝ := Sum.elim (fun _ => (Fintype.card ι : ℝ)⁻¹) (fun _ => 0)
  let b : ι ⊕ J → ℝ := Sum.elim (fun _ => 0) w
  have t := schwarz_raw (Sum.elim x z) m a b
  simpa only [form,a,b,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,
    sum_const_zero,zero_add,add_zero,expectation] using t

theorem schwarz_bound (x : ι → E) (z : J → E) (w : J → ℝ)
    {m : ℕ} (hm : Even m) {B C : ℝ} (hb : 0 ≤ B)
    (h : ∀ v : E, |form m z w v| ≤ B * ‖v‖^m)
    (mass : (∑ j, |w j| * ‖z j‖^m) ≤ C) :
    (𝔼 i, form m z w (x i))^2 ≤
      (𝔼 i, 𝔼 j, ⟪x i,x j⟫^m) * (B*C) := by
  apply le_trans (schwarz x z w m)
  have nn : 0 ≤ 𝔼 i, 𝔼 j, ⟪x i,x j⟫^m :=
    expect_nonneg fun i _ => expect_nonneg fun j _ => hm.pow_nonneg _
  apply mul_le_mul_of_nonneg_left _ nn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mass hb)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

variable {κ : Type*} [Fintype κ] {r k : ℕ}

def values (y : ι → E) (a : (Fin r → ι) × Finset (Fin r × Fin k)) : E :=
  partialSum (slots y a.1) a.2

def weight (a : (Fin r → ι) × Finset (Fin r × Fin k)) : ℝ :=
  (Fintype.card (Fin r → ι) : ℝ)⁻¹ * coeff a.2

theorem expand (y : ι → E) (r k : ℕ) (v : E) :
    form (r*k) (values (r := r) (k := k) y) weight v =
      (𝔼 i, ⟪v,y i⟫^k)^r := by
  rw [power_product]
  unfold form values weight
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,← mul_sum, Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

theorem cap_form (y : ι → E) (r k : ℕ) (hk : Even k)
    {a : ℝ} (c : Cap y k a) (v : E) :
    |form (r*k) (values (r := r) (k := k) y) weight v|
      ≤ a^(r*k) * ‖v‖^(r*k) := by
  rw [expand, abs_pow,← mul_pow,mul_comm r,pow_mul]
  have n : 0 ≤ 𝔼 i, ⟪v,y i⟫^k := expect_nonneg fun _ _ => hk.pow_nonneg _
  rw [abs_of_nonneg n]
  apply pow_le_pow_left₀ n
  simpa only [hk.pow_abs] using c v

theorem block_cost (hr : 0 < r) (k : ℕ) :
    (∑ t : Finset (Fin r × Fin k), |coeff t|) * ((k:ℝ)*(3*Real.sqrt r))^(r*k)
      ≤ (6*Real.exp 1 / Real.sqrt r)^(r*k) := by
  have h := mass (ι := Fin r × Fin k)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  have sq := Real.sq_sqrt (show 0 ≤ (r:ℝ) by positivity)
  have pos : 0 < Real.sqrt (r:ℝ) := by positivity
  have eq : (k:ℝ) * (3 * Real.sqrt r) =
      ((r:ℝ)*k) * (3 / Real.sqrt r) := by
    rw [← mul_div_assoc, eq_div_iff pos.ne']
    linear_combination 3*(k:ℝ)*sq
  rw [eq,mul_pow,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
  rw [← mul_pow,show 2*Real.exp 1*(3/Real.sqrt r)=6*Real.exp 1 / Real.sqrt r by ring]

variable [Nonempty ι]
theorem cost {p : ℕ} (hm : r*k = 2*p) (hr : 0 < r) (hk : 0 < k)
    (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1) {b : ℝ} (scale : b^2 * r ≤ 1)
    (cap : Cap y p b) :
    (∑ j, |weight j| * ‖values (r := r) (k := k) y j‖^(r*k))
      ≤ (6*Real.exp 1 / Real.sqrt r)^(r*k) := by
  have eq :
      (∑ j, |weight j| * ‖values (r := r) (k := k) y j‖^(r*k)) =
      ∑ t : Finset (Fin r × Fin k), |coeff t| *
        (𝔼 z : Fin r → ι, ‖partialSum (slots y z) t‖^(r*k)) := by
    rw [Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← expectation, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [weight,values,abs_mul,abs_of_nonneg (show 0 ≤
      (Fintype.card (Fin r → ι) : ℝ)⁻¹ by positivity)]
    ring
  rw [eq]
  refine le_trans ?_ (block_cost hr k)
  rw [sum_mul]
  exact sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (block_bound hm hr hk y unit scale cap t) (abs_nonneg _)

variable [Nonempty κ]
def mixed (x : κ → E) (y : ι → E) (k : ℕ) : ℝ :=
  𝔼 i, 𝔼 j, |⟪x i,y j⟫|^k

theorem compare {p : ℕ} (hm : r*k = 2*p) (hr : 0 < r) (hk : 0 < k)
    (he : Even k) (x : κ → E) (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1)
    {a b : ℝ} (scale : b^2*r ≤ 1) (line : Cap y k a) (high : Cap y p b) :
    (mixed x y k ^ r)^2 ≤ mixed x x (r*k) *
        (a^(r*k) * (6*Real.exp 1 / Real.sqrt r)^(r*k)) := by
  have pos : Even (r*k) := hm ▸ even_two_mul p
  have h := schwarz_bound x (values (r := r) (k := k) y) weight pos
    (B := a^(r*k)) (pos.pow_nonneg _) (cap_form y r k he line)
    (cost hm hr hk y unit scale high)
  simp_rw [expand] at h
  unfold mixed
  simp only [he.pow_abs, pos.pow_abs]
  have nn : ∀ i, 0 ≤ 𝔼 j, ⟪x i,y j⟫^k :=
    fun i => expect_nonneg fun j _ => he.pow_nonneg _
  apply le_trans _ h
  apply pow_le_pow_left₀ (pow_nonneg (expect_nonneg (fun i _ => nn i)) _)
  exact jensen _ nn r

theorem interpolate {p : ℕ} (hm : r*k = 2*p) (hr : 0 < r) (hk : 0 < k)
    (he : Even k) (x : κ → E) (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1)
    {a b α γ : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (scale : b^2*r ≤ 1) (line : Cap y k a) (high : Cap y p b)
    (inc : α^k ≤ mixed x y k) (upper : mixed x x (r*k) ≤ γ^(r*k)) :
    α^2 * Real.sqrt r ≤ 6 * Real.exp 1 * a * γ := by
  have hc := compare hm hr hk he x y unit scale line high
  have lhs := pow_le_pow_left₀ (pow_nonneg (pow_nonneg hα _) r)
    (pow_le_pow_left₀ (pow_nonneg hα _) inc r) 2
  have rhs := mul_le_mul_of_nonneg_right upper
    (show 0 ≤ a^(r*k) * (6*Real.exp 1 / Real.sqrt r)^(r*k) by positivity)
  have t := le_trans lhs (le_trans hc rhs)
  rw [← pow_mul α k r, Nat.mul_comm k r, pow_right_comm, ← mul_pow, ← mul_pow] at t
  have w : α^2 ≤ γ*(a*(6*Real.exp 1/Real.sqrt r)) :=
    le_of_pow_le_pow_left₀ (Nat.ne_of_gt (Nat.mul_pos hr hk)) (by positivity) t
  rw [← mul_div_assoc a,← mul_div_assoc γ,le_div_iff₀ (by positivity)] at w
  exact w.trans_eq (by ring)

theorem numerical {p : ℕ} (hm : r*k = 2*p) (hr : 0 < r) (hk : 0 < k)
    (he : Even k) (x : κ → E) (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1)
    {q b : ℝ} (hq : 1 < q) (hc : 6*Real.exp 1 < q^7)
    (size : q^991 ≤ Real.sqrt r) (scale : b^2*r ≤ 1) (high : Cap y p b)
    (inc : (q⁻¹^2004)^k ≤ mixed x y k)
    (upper : mixed x x (r*k) ≤ (q⁻¹^1040)^(r*k)) :
    ¬ Cap y k (q⁻¹^1984) := by
  intro line
  have q0 : 0 < q := by linarith
  have t := interpolate hm hr hk he x y unit (by positivity)
    (by positivity) (by positivity) scale line high inc upper
  have bad := lt_of_le_of_lt
    (le_trans (mul_le_mul_of_nonneg_left size (show 0 ≤ (q⁻¹^2004)^2 by positivity)) t)
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc
      (show 0 < q⁻¹^1984 by positivity)) (show 0 < q⁻¹^1040 by positivity))
  have eq : (q⁻¹ ^ 2004)^2 * q^991 = q^7 * q⁻¹ ^ 1984 * q⁻¹ ^ 1040 := by
    simp only [inv_pow]
    field_simp
  exact (ne_of_lt bad) eq

def hit (u : E) (y : ι → E) (c : ℝ) : ℝ :=
  𝔼 i, if c ≤ ⟪u,y i⟫ then 1 else 0

omit [Nonempty ι] in
theorem one_point (z : E) (hz : ‖z‖ ≤ 1) (u : E) (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 ≤ c) (p : ℕ) :
    |⟪u,z⟫|^p ≤ c^p + (if c ≤ ⟪u,z⟫ then 1 else 0) +
       (if c ≤ ⟪-u,z⟫ then 1 else 0) := by
  have ht : |⟪u,z⟫| ≤ 1 := by
    simpa only [hu,one_mul] using (abs_real_inner_le_norm u z).trans
      (by rw [hu,one_mul]; exact hz : ‖u‖ * ‖z‖ ≤ 1)
  have hw := pow_le_one₀ (abs_nonneg _) ht (n := p)
  have cn := pow_nonneg hc p
  rw [inner_neg_left]
  split_ifs with h g g
  · linarith
  · linarith
  · linarith
  · simp only [add_zero]
    apply pow_le_pow_left₀ (abs_nonneg _) _ p
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cap_of_hit (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1)
    {a c η : ℝ} (hc : 0 ≤ c) {p : ℕ} (hp : 0 < p)
    (ineq : c^p+η+η ≤ a^p)
    (h : ∀ u : E, ‖u‖ = 1 → hit u y c ≤ η) :
    Cap y p a := by
  intro v
  by_cases hv : v = 0
  · simp [hv,zero_pow hp.ne']
  have hn := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  have t := expect_le_expect (s := univ) (fun i _ => one_point (y i) (unit i) u hu hc p)
  rw [expect_add_distrib,expect_add_distrib,expect_const univ_nonempty] at t
  have t' : (𝔼 i, |⟪u,y i⟫|^p) ≤ a^p := by
    exact le_trans t ((add_le_add (add_le_add le_rfl (h u hu))
      (h (-u) (by rw [norm_neg,hu]))).trans ineq)
  have d (i : ι) : |⟪v,y i⟫| = |⟪u,y i⟫| * ‖v‖ := by
    dsimp [u]
    rw [real_inner_smul_left,abs_mul,abs_of_pos (by positivity : 0 < ‖v‖⁻¹)]
    field_simp
  simp_rw [d,mul_pow,← expect_mul]
  exact mul_le_mul_of_nonneg_right t' (by positivity)

def incidence (x : κ → E) (y : ι → E) (δ : ℝ) : ℝ :=
  𝔼 i, 𝔼 j, if δ ≤ |⟪x i,y j⟫| then 1 else 0

omit [Nonempty ι] [Nonempty κ] in
theorem first_moment (x : κ → E) (y : ι → E) (k : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    δ^k * incidence x y δ ≤ mixed x y k := by
  unfold incidence mixed
  simp_rw [mul_expect]
  refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
  split_ifs with h
  · rw [mul_one]
    exact pow_le_pow_left₀ hδ h k
  · rw [mul_zero]
    exact pow_nonneg (abs_nonneg _) _

theorem tail_gap {q : ℝ} (hq : 3 ≤ q) (n : ℕ) {d h : ℕ}
    (hd : n < d) (hh : 0 < h) :
    (q⁻¹ ^ d)^h + (q⁻¹ ^ d)^h + (q⁻¹ ^ d)^h ≤ (q⁻¹ ^ n)^h := by
  have q0 : 0 < q := by linarith
  have one : (1:ℝ) ≤ q := by linarith
  have e : n*h+1 ≤ d*h := by
    have := Nat.mul_lt_mul_of_pos_right hd hh
    omega
  rw [← pow_mul, ← pow_mul, ← two_mul,show ∀ x : ℝ, 2*x+x=3*x from fun x => by ring,
      inv_pow,inv_pow,← div_eq_mul_inv, div_le_iff₀ (by positivity),
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_right hq (by positivity))
    (by rw [mul_comm, ← pow_succ]; exact pow_le_pow_right₀ one e)

theorem alternatives {p : ℕ} (hm : r*k = 2*p) (hr : 0 < r) (hk : 0 < k)
    (he : Even k) (x : κ → E) (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1)
    {q : ℝ} (hq : 3 ≤ q) (hc : 6*Real.exp 1 < q^7)
    (size : (r:ℝ) = q^1982)
    (inc : (q⁻¹)^k ≤ incidence x y (q⁻¹^2003)) :
    (∃ u, ‖u‖ = 1 ∧ (q⁻¹^1986)^k < hit u y (q⁻¹^1986)) ∨
    (∃ u, ‖u‖ = 1 ∧ (q⁻¹^992)^p < hit u y (q⁻¹^992)) ∨
    (q⁻¹^1040)^(r*k) < mixed x x (r*k) := by
  by_contra! h
  have hp : 0 < p := by
    have := Nat.mul_pos hr hk
    omega
  have q0 : 0 < q := by linarith
  have sz : q^991 ≤ Real.sqrt r := by
    rw [size, show q^1982 = (q^991)^2 by rw [← pow_mul], Real.sqrt_sq (by positivity)]
  have sc : (q⁻¹ ^ 991)^2 * (r:ℝ) ≤ 1 := by
    rw [size,← pow_mul,inv_pow,show 991*2=1982 by rfl, inv_mul_cancel₀ (by positivity)]
  have hi := cap_of_hit y unit (by positivity) hp (tail_gap hq 991
    (d := 992) (by decide) hp) h.2.1
  have lo := cap_of_hit y unit (by positivity) hk (tail_gap hq 1984
    (d := 1986) (by decide) hk) h.1
  have lower := le_trans (mul_le_mul_of_nonneg_left inc
      (show 0 ≤ (q⁻¹ ^ 2003)^k by positivity))
    (first_moment x y k (by positivity))
  rw [← mul_pow,← pow_succ] at lower
  exact numerical hm hr hk he x y unit (by linarith) hc sz sc hi lower h.2.2 lo

end Growth.Interpolation
end

/- Growth project. Two incompatible trace estimates.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.DoubleTrace
open Finset Interpolation Accumulation
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 650000

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q b a z : ℝ} {m p r k u j : ℕ}

theorem trim (hz : 0 ≤ z) (ha : 0 < a) (h : m ≤ p) :
    z ^ m ≤ a ^ m + z ^ p / a ^ (p-m) := by
  rcases le_total z a with hza|haz
  · exact (pow_le_pow_left₀ hz hza _).trans (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le (by positivity : 0 ≤ a ^ m)
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ z^m * z^(p-m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haz _) (by positivity)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]

variable [Nonempty κ] [Nonempty ι]

theorem shorten (x : κ → E) (ha : 0 < a) (hp : m ≤ p) (hm : 0 < m)
    (h : mixed x x p ≤ a ^ p) : mixed x x m ≤ (2*a)^m := by
  have t : mixed x x m ≤ a^m + mixed x x p / a^(p-m) := by
    have e := expect_le_expect (s := univ) (fun i _ => expect_le_expect (s := univ)
      (fun j _ => trim (abs_nonneg ⟪x i,x j⟫) ha hp))
    simpa only [mixed, expect_add_distrib, expect_const univ_nonempty, ← expect_div] using e
  have s : mixed x x p / a^(p-m) ≤ a^m := by
    rw [div_le_iff₀ (by positivity), ← pow_add, Nat.add_sub_of_le hp]
    exact h
  refine t.trans ((add_le_add le_rfl s).trans ?_)
  rw [← two_mul, mul_pow]
  have c : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m from hm)
  exact mul_le_mul_of_nonneg_right c (by positivity)

theorem small_cap (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1) (hq : 3 ≤ q)
    (hk : 0 < k) (d : ℕ)
    (h : ∀ u : E, ‖u‖ = 1 → hit u y (q⁻¹^(d+1)) ≤ (q⁻¹^(d+1))^k) :
    Cap y k (q⁻¹^d) := by
  have q0 : 0 < q := by linarith
  exact cap_of_hit y unit (by positivity) hk (tail_gap hq d (Nat.lt_succ_self d) hk) h

end Growth.DoubleTrace
end

@[expose] public noncomputable section
namespace Growth.DoubleTrace
open Finset Interpolation Accumulation
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 650000

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q b a z : ℝ} {m p r k u j : ℕ}

variable [Nonempty κ] [Nonempty ι]

structure Row (x : κ → E) (y : ι → E) (q z : ℝ) (p k r u j : ℕ) : Prop where
  active : 0 < r
  positive : 0 < k
  even : Even k
  within : r*k ≤ p
  lower : q^(2*u) ≤ (r:ℝ)
  budget : (r:ℝ) ≤ q^1988
  low : ∀ v : E, ‖v‖ = 1 → hit v y (q⁻¹^(j+1)) ≤ (q⁻¹^(j+1))^k
  high : ∀ v : E, ‖v‖ = 1 → hit v y (q⁻¹^995) ≤ (q⁻¹^995)^(r*k/2)
  incidence_bound : (2/3 : ℝ)^k ≤ incidence x y (z/2)

theorem apply_row (x : κ → E) (y : ι → E) (unit : ∀ i, ‖y i‖ ≤ 1)
    (hq : 3 ≤ q) (hz : 0 ≤ z) (ha : 0 < a)
    (upper : mixed x x p ≤ (2*a)^p)
    (f : Row x y q z p k r u j) :
    z^2 * q^u ≤ 216 * Real.exp 1 * q⁻¹^j * a := by
  have q0 : 0 < q := by linarith
  have pos := Nat.mul_pos f.active f.positive
  have hm : r*k = 2*(r*k/2) := (Nat.mul_div_cancel' ((even_iff_two_dvd.mp f.even).mul_left r)).symm
  have hp : 0 < r*k/2 := by omega
  have hi := small_cap y unit hq hp 994 f.high
  have lo := small_cap y unit hq f.positive j f.low
  have sc : (q⁻¹^994)^2*(r:ℝ) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left f.budget (by positivity : 0 ≤ (q⁻¹^994)^2))
    rw [← pow_mul, show 994*2 = 1988 by rfl, inv_pow, inv_mul_cancel₀ (by positivity)]
  have l : (z/3)^k ≤ mixed x y k := by
    have inc := mul_le_mul_of_nonneg_left f.incidence_bound (show 0 ≤ (z/2)^k by positivity)
    rw [← mul_pow, show z/2*(2/3)=z/3 by ring] at inc
    exact inc.trans (first_moment x y k (by positivity))
  have g := shorten x (show 0 < 2*a by positivity) f.within pos upper
  have i := interpolate hm f.active f.positive f.even x y unit (by positivity)
    (by positivity) (by positivity) sc lo hi l g
  have w : q^u ≤ Real.sqrt r := by
    rw [← Real.sqrt_sq (show 0 ≤ q^u by positivity)]
    apply Real.sqrt_le_sqrt
    rw [← pow_mul, Nat.mul_comm]
    exact f.lower
  have s := (mul_le_mul_of_nonneg_left w (show 0 ≤ (z/3)^2 by positivity)).trans i
  linarith only [s]

end Growth.DoubleTrace
end

@[expose] public noncomputable section
namespace Growth.DoubleTrace
open Finset Interpolation Accumulation
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 650000

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q b a z : ℝ} {m p r k u j : ℕ}

theorem first (hq : 3 ≤ q) (he : 216 * Real.exp 1 < q^3)
    (g : (q⁻¹^2002)^2 * q^470 ≤ 216 * Real.exp 1 * q⁻¹^1993 * max b (q⁻¹^4000)) :
    q⁻¹^1544 ≤ b := by
  have q0 : 0 < q := by linarith
  have q1 : 1 ≤ q := by linarith
  by_contra! h
  have small : max b (q⁻¹^4000) ≤ q⁻¹^1544 := by
    apply max_le h.le
    rw [inv_pow, inv_pow]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ q1 (by decide))
  have t := g.trans (mul_le_mul_of_nonneg_left small (by positivity))
  have u := lt_of_le_of_lt t (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right he (show 0 < q⁻¹^1993 by positivity)) (by positivity))
  have eq : (q⁻¹ ^ 2002)^2 * q^470 = q^3 * q⁻¹^1993 * q⁻¹^1544 := by
    simp only [inv_pow]
    field_simp
  exact (ne_of_lt u) eq

theorem second (hq : 3 ≤ q) (he : 216 * Real.exp 1 < q^3) (hb : q⁻¹^1544 ≤ b)
    (g : b^2 * q^66 ≤ 216 * Real.exp 1 * q⁻¹^1580 * b) : False := by
  have q0 : 0 < q := by linarith
  have q1 : 1 ≤ q := by linarith
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  rw [sq, mul_assoc, mul_comm b, mul_le_mul_iff_left₀ b0] at g
  have t := (mul_le_mul_of_nonneg_right hb (show 0 ≤ q^66 by positivity)).trans g
  have u := lt_of_le_of_lt t (mul_lt_mul_of_pos_right
    (he.trans_le (pow_le_pow_right₀ q1 (by decide : 3 ≤ 102))) (by positivity))
  have eq : q⁻¹^1544 * q^66 = q^102 * q⁻¹^1580 := by
    simp only [inv_pow]
    field_simp
  exact (ne_of_lt u) eq

theorem incompatible [Nonempty ι] [Nonempty κ] (x : κ → E) (y : ι → E)
    (unit : ∀ i, ‖y i‖ ≤ 1) (hq : 3 ≤ q) (he : 216 * Real.exp 1 < q^3)
    (upper : mixed x x p ≤ (2 * max b (q⁻¹^4000))^p)
    (f : ∃ k r, Row x y q (q⁻¹^2002) p k r 470 1993)
    (g : q⁻¹^1544 ≤ b → ∃ k r, Row x y q b p k r 66 1580) : False := by
  have q0 : 0 < q := by linarith
  have ha : 0 < max b (q⁻¹^4000) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨k,r,f⟩ := f
  have hb := first hq he (apply_row x y unit hq (by positivity) ha upper f)
  obtain ⟨k',r',g⟩ := g hb
  have s := apply_row x y unit hq (le_trans (by positivity) hb) ha upper g
  have h : q⁻¹^4000 ≤ q⁻¹^1544 := by
    rw [inv_pow, inv_pow]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (show 1 ≤ q by linarith) (by decide))
  rw [max_eq_left (h.trans hb)] at s
  exact second hq he hb s

end Growth.DoubleTrace
end

@[expose] public noncomputable section
namespace Growth.LabelCaps
open Finset Interpolation Accumulation DoubleTrace Real
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 550000
variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q b a z t c D H g w B : ℝ} {m p r k u j : ℕ}

def fraction (s : Finset ι) : ℝ := (s.card : ℝ) / Fintype.card ι

theorem rate (P : ι → Prop) [DecidablePred P] :
    (𝔼 i : ι, if P i then (1:ℝ) else 0) = fraction (univ.filter P) := by
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter]
  simp [fraction]

theorem hit_eq (v : E) (y : ι → E) (c : ℝ) :
    hit v y c = fraction (univ.filter fun i => c ≤ ⟪v, y i⟫) := by
  exact rate _

omit [Fintype ι] in
theorem sum_cap (v : E) (hv : ‖v‖ = 1) (y : ι → E)
    (s : Finset ι) (hs : ∀ i ∈ s, c ≤ ⟪v,y i⟫) :
    (s.card : ℝ) * c ≤ ‖∑ i ∈ s, y i‖ := by
  calc
    _ = ∑ _i ∈ s, c := by simp
    _ ≤ ∑ i ∈ s, ⟪v,y i⟫ := sum_le_sum hs
    _ = ⟪v,∑ i ∈ s, y i⟫ := (inner_sum ..).symm
    _ ≤ |⟪v,∑ i ∈ s, y i⟫| := le_abs_self _
    _ ≤ _ := by simpa only [hv,one_mul] using abs_real_inner_le_norm v (∑ i ∈ s, y i)

def Means (y : ι → E) (D b : ℝ) : Prop :=
  ∀ s : Finset ι, exp (-D) ≤ fraction s → ‖∑ i ∈ s, y i‖ ≤ (s.card:ℝ)*b

theorem tail (y : ι → E) (h : Means y D b) (hb : b < c) (v : E) (hv : ‖v‖ = 1) :
    hit v y c < exp (-D) := by
  rw [hit_eq]
  let s := univ.filter fun i => c ≤ ⟪v,y i⟫
  by_contra! hs
  have size : 0 < fraction s := (exp_pos _).trans_le hs
  have pos : 0 < (s.card:ℝ) := by
    by_contra! h0
    exact size.not_ge (div_nonpos_of_nonpos_of_nonneg h0 (by positivity))
  have a := sum_cap v hv y s (c := c) (fun i hi => (mem_filter.mp hi).2)
  exact (mul_lt_mul_of_pos_left hb pos).not_ge (a.trans (h s hs))

theorem incidence_size [Nonempty κ] (x : κ → E) (y : ι → E)
    (h : ∀ i, a ≤ fraction (univ.filter fun j => c ≤ |⟪x i, y j⟫|)) :
    a ≤ incidence x y c := by
  unfold incidence
  calc
    _ = 𝔼 _i : κ, a := (Fintype.expect_const a).symm
    _ ≤ _ := expect_le_expect fun i _ => by rw [rate]; exact h i
end Growth.LabelCaps
end
@[expose] public noncomputable section
namespace Growth.LabelCaps
open Finset Interpolation Accumulation DoubleTrace Real
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 550000
variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q b a z t c D H g w B : ℝ} {m p r k u j : ℕ}

def scale (t d : ℝ) := exp (d*t)

theorem scale_pos (t d : ℝ) : 0 < scale t d := exp_pos _

theorem scale_add (t a b : ℝ) :
    scale t (a+b) = scale t a * scale t b := by
  rw [scale, add_mul, exp_add]; rfl

theorem scale_neg (t a : ℝ) : scale t (-a) = (scale t a)⁻¹ := by
  rw [scale, neg_mul, exp_neg]; rfl

theorem scale_mul (t a : ℝ) (k : ℕ) :
    scale t a ^ k = scale t (a*k) := by
  rw [scale, scale, ← exp_nat_mul]
  congr 1; ring

theorem negative (t : ℝ) (n : ℕ) :
    (scale t 500)⁻¹ ^ n = scale t (-500*(n:ℝ)) := by
  rw [← scale_neg,scale_mul]

theorem decay (t : ℝ) (n k : ℕ) :
    ((scale t 500)⁻¹ ^ n)^k = exp (-(500*(n:ℝ)*k*t)) := by
  rw [negative,scale_mul,scale]
  congr 1; ring

theorem cap_bound (y : ι → E) (h : Means y D b)
    (gap : b < scale t (-500*(j:ℝ))) (room : 500*(j:ℝ)*k*t ≤ D)
    (v : E) (hv : ‖v‖ = 1) :
    hit v y ((scale t 500)⁻¹^j) ≤ ((scale t 500)⁻¹^j)^k := by
  rw [decay,negative]
  exact (tail y h gap v hv).le.trans (exp_le_exp.mpr (neg_le_neg room))

theorem plentiful (h : D ≤ (k:ℝ)/4) : (2/3:ℝ)^k ≤ exp (-D) := by
  have h0 : (2/3:ℝ) ≤ exp (-(1/4)) := by linarith [add_one_le_exp (-(1/4))]
  refine (pow_le_pow_left₀ (by norm_num) h0 k).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  linarith

theorem incidences [Nonempty κ] (x : κ → E) (y : ι → E)
    (h : ∀ i, exp (-D) ≤ fraction (univ.filter fun j => c ≤ |⟪x i, y j⟫|))
    (room : D ≤ (k:ℝ)/4) :
    (2/3:ℝ)^k ≤ incidence x y c :=
  (plentiful room).trans (incidence_size x y h)
end Growth.LabelCaps
end
@[expose] public noncomputable section
namespace Growth.LabelCaps
open Finset Interpolation Accumulation DoubleTrace Real
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 550000
variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q b a z t c D H g w B : ℝ} {m p r k u j : ℕ}

def Permits (t H g D : ℝ) : Prop :=
  2 * scale t g * (H * scale t (-999200) + D + 40000000*t) ≤ H/2

/-- A uniform bound for averages over large subsets, with the cost
    of the subset recorded as a logarithmic deficit. -/
def LargeMeans (y : ι → E) (t H : ℝ) : Prop :=
  ∀ g D : ℝ, 0 ≤ g → g ≤ 999150 → 0 ≤ D → Permits t H g D →
    Means y D (2 * scale t (-(997000+g)/2))

theorem scale_mono (ht : 0 ≤ t) (h : a ≤ b) : scale t a ≤ scale t b :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right h ht)

theorem double_scale (ht : 2 ≤ t) (h : a+1 ≤ b) :
    2 * scale t a < scale t b := by
  have e : 2 < scale t 1 := by
    rw [scale,one_mul]
    linarith [add_one_le_exp t]
  calc
    _ < scale t 1 * scale t a := mul_lt_mul_of_pos_right e (scale_pos t a)
    _ = scale t (1+a) := (scale_add ..).symm
    _ ≤ _ := scale_mono (by linarith) (by linarith)

theorem by_means (y : ι → E) (ht : 2 ≤ t) (hm : LargeMeans y t H)
    (hg : 0 ≤ g) (hg' : g ≤ 999150)
    (gap : 500*(j:ℝ)+1 ≤ (997000+g)/2)
    (cost : Permits t H g (500*(j:ℝ)*k*t))
    (v : E) (hv : ‖v‖ = 1) :
    hit v y ((scale t 500)⁻¹^j) ≤ ((scale t 500)⁻¹^j)^k := by
  have t0 : 0 < t := by linarith
  exact cap_bound y (hm _ _ hg hg' (by positivity) cost)
    (double_scale ht (by linarith)) le_rfl v hv

theorem smaller_cost (h : Permits t H g B) (le : D ≤ B) :
    Permits t H g D := by
  unfold Permits at h ⊢
  have e := scale_pos t g
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl le) le_rfl)
    (by positivity)).trans h
end Growth.LabelCaps
end
@[expose] public noncomputable section
namespace Growth.LogCosts
open LabelCaps Real
set_option maxHeartbeats 650000
variable {t H g D K a b x y : ℝ} {p k u j : ℕ}
theorem half_log_two : (1:ℝ)/2 ≤ log 2 := by
  linarith only [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem unit_log_two : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]


structure Range (t H : ℝ) : Prop where
  clock : 1000000000000 ≤ t
  lower : scale t 3999999 ≤ H
  upper : H ≤ scale t 4008500

theorem Range.ht (h : Range t H) : 0 < t := by linarith [h.clock]
theorem Range.large (h : Range t H) : 2 ≤ t := by linarith [h.clock]
theorem Range.volume (h : Range t H) : 0 < H := (scale_pos ..).trans_le h.lower

theorem one_scale (ht : 0 ≤ t) (ha : 0 ≤ a) : 1 ≤ scale t a :=
  one_le_exp (mul_nonneg ha ht)

theorem scale_one (ht : 1000000000000 ≤ t) :
    1000000000000 < scale t 1 := by
  rw [scale,one_mul]
  linarith [add_one_le_exp t]

theorem enlarge (ht : 1000000000000 ≤ t) (hc : x ≤ 1000000000000)
    (h : a+1 ≤ b) : x * scale t a < scale t b := by
  calc
    _ < scale t 1 * scale t a :=
      mul_lt_mul_of_pos_right (hc.trans_lt (scale_one ht)) (scale_pos ..)
    _ = scale t (1+a) := (scale_add ..).symm
    _ ≤ _ := scale_mono (by linarith) (by linarith)

theorem charge (ht : 1000000000000 ≤ t) :
    1000000000*t ≤ scale t 2 := by
  have t0 : 0 ≤ t := by linarith
  have s : t ≤ scale t 1 := by
    rw [scale,one_mul]
    linarith [add_one_le_exp t]
  exact (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 1000000000)).trans
    (enlarge ht (by norm_num) (by norm_num)).le

theorem base (h : Range t H) :
    3 ≤ scale t 500 ∧ 216 * exp 1 < scale t 500 ^ 3 := by
  have e : exp 1 ≤ scale t 1 := exp_le_exp.mpr (by linarith [h.large])
  constructor
  · exact le_trans (by norm_num : (3:ℝ) ≤ 1000000000000)
      ((scale_one h.clock).le.trans (scale_mono h.ht.le (by norm_num)))
  rw [scale_mul]
  exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 216)).trans_lt
    (enlarge h.clock (by norm_num) (by norm_num))

theorem beats (h : Range t H) (a b : ℝ) (ab : a+b ≤ 3999999) :
    scale t a * scale t b ≤ H := by
  rw [← scale_add]
  exact (scale_mono h.ht.le ab).trans h.lower

theorem shifted (h : Range t H) (a : ℝ) :
    scale t (3999999+a) ≤ H*scale t a ∧ H*scale t a ≤ scale t (4008500+a) := by
  rw [scale_add,scale_add]
  exact ⟨mul_le_mul_of_nonneg_right h.lower (scale_pos ..).le,
    mul_le_mul_of_nonneg_right h.upper (scale_pos ..).le⟩
end Growth.LogCosts
end
@[expose] public noncomputable section
namespace Growth.LogCosts
open LabelCaps Real
set_option maxHeartbeats 650000
variable {t H g D K a b x y : ℝ} {p k u j : ℕ}

theorem permits (h : Range t H) (hg : g ≤ 999150)
    (pos : 1 ≤ K) (room : K * scale t (g+2) ≤ H)
    (price : D ≤ 4000000*K*t) :
    Permits t H g D := by
  have t0 := h.ht
  have H0 := h.volume
  have G := scale_pos t g
  have K0 : 0 ≤ K := by linarith
  have vol : 16 * scale t g * (H*scale t (-999200)) ≤ H := by
    have c : 16 * scale t (g + -999200) ≤ 1 := by
      have a := enlarge h.clock (x := 16) (a := g + -999200) (b := 0)
        (by norm_num) (by linarith)
      simpa only [scale, zero_mul, exp_zero] using a.le
    rw [scale_add] at c
    calc
      _ = 16 * (scale t g * scale t (-999200)) * H := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right c H0.le).trans (by rw [one_mul])
  have letter : 16 * scale t g * (D + 40000000*t) ≤ H := by
    have d : 16 * (D + 40000000*t) ≤ K*scale t 2 := by
      calc
        _ ≤ K * (1000000000*t) := by nlinarith [mul_le_mul_of_nonneg_right pos t0.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left (charge h.clock) K0
    calc
      _ = scale t g * (16 * (D + 40000000*t)) := by ring
      _ ≤ scale t g * (K * scale t 2) := mul_le_mul_of_nonneg_left d G.le
      _ = K * scale t (g+2) := by rw [scale_add]; ring
      _ ≤ _ := room
  unfold Permits
  linarith only [vol,letter,H0]

theorem allow (h : Range t H) (hg : g ≤ 999150)
    (pos : 1 ≤ K) (room : K * scale t (g+2) ≤ H)
    (len : (k:ℝ) ≤ 4*K) (rate : j ≤ 2000) :
    Permits t H g (500*(j:ℝ)*k*t) := by
  apply permits h hg pos room
  have j' : (j:ℝ) ≤ 2000 := by exact_mod_cast rate
  apply mul_le_mul_of_nonneg_right _ h.ht.le
  have a := mul_le_mul_of_nonneg_right j' (show 0 ≤ (k:ℝ) by positivity)
  linarith only [a,len]

theorem half_cost (h : Range t H) (hB : a+1 ≤ b) :
    4 * scale t a ≤ scale t b :=
  (enlarge h.clock (by norm_num) hB).le

def firstK (t H : ℝ) := H*scale t (-999000)
def firstD (t H : ℝ) := H*scale t (-999200) + scale t 3000100
def secondK (t : ℝ) := scale t 3411000
def secondD (t H : ℝ) := H*scale t (-999200) + scale t 3408100
def commonK (t : ℝ) := scale t 3480000

theorem first_inc (h : Range t H) : firstD t H ≤ firstK t H / 2 := by
  have a := mul_le_mul_of_nonneg_left
    (half_cost h (a := -999200) (b := -999000) (by norm_num)) h.volume.le
  have b := (half_cost h (a := 3000100) (b := 3999999 + -999000)
    (by norm_num)).trans (shifted h (-999000)).1
  unfold firstD firstK
  linarith only [a,b]

theorem second_inc (h : Range t H) : secondD t H ≤ secondK t / 2 := by
  have a := (mul_le_mul_of_nonneg_left (shifted h (-999200)).2
    (by norm_num : (0:ℝ) ≤ 4)).trans
    (half_cost h (b := 3411000) (by norm_num))
  have b := half_cost h (a := 3408100) (b := 3411000) (by norm_num)
  unfold secondD secondK
  linarith only [a,b]
end Growth.LogCosts
end
@[expose] public noncomputable section
namespace Growth.LogCosts
open LabelCaps Real
set_option maxHeartbeats 650000
variable {t H g D K a b x y : ℝ} {p k u j : ℕ}

theorem first_size (h : Range t H) :
    1 ≤ firstK t H ∧ firstK t H ≤ scale t 3009500 := by
  exact ⟨(one_scale h.ht.le (by norm_num : (0:ℝ) ≤ 3999999 + -999000)).trans
    (shifted h (-999000)).1,
    (shifted h (-999000)).2.trans (scale_mono h.ht.le (by norm_num))⟩

theorem first_room (h : Range t H) :
    firstK t H * scale t (998400+2) ≤ H := by
  unfold firstK
  rw [mul_assoc,← scale_add]
  apply mul_le_of_le_one_right h.volume.le
  have c := scale_mono h.ht.le
    (by norm_num : (-999000:ℝ)+(998400+2) ≤ 0)
  simpa only [scale,zero_mul,exp_zero] using c

theorem second_room (h : Range t H) :
    1 ≤ secondK t ∧ secondK t * scale t (587000+2) ≤ H :=
  ⟨one_scale h.ht.le (by norm_num), beats h _ _ (by norm_num)⟩

theorem common_room (h : Range t H) :
    1 ≤ commonK t ∧ commonK t * scale t (0+2) ≤ H :=
  ⟨one_scale h.ht.le (by norm_num), beats h _ _ (by norm_num)⟩

def order (a : ℝ) : ℕ := 2 * ⌈a⌉₊

theorem interval (ha : 1 ≤ a) :
    0 < order a ∧ Even (order a) ∧
      2*a ≤ (order a:ℝ) ∧ (order a:ℝ) ≤ 4*a := by
  have hp : 0 < a := by linarith
  have ce : 0 < ⌈a⌉₊ := Nat.one_le_ceil_iff.mpr hp
  refine ⟨Nat.mul_pos (by decide) ce, even_two_mul _, ?_, ?_⟩
  · unfold order
    push_cast
    linarith [Nat.le_ceil a]
  · unfold order
    push_cast
    linarith [Nat.ceil_lt_add_one hp.le]

theorem upper (ha : 1 ≤ a) : (order a:ℝ) ≤ 4*a :=
  (interval ha).2.2.2

theorem special (h : Range t H) :
    Permits t H 998400 (500*1994*(order (firstK t H):ℝ)*t) ∧
    Permits t H 587000 (500*1581*(order (secondK t):ℝ)*t) := by
  constructor
  · simpa only [Nat.cast_ofNat] using allow h (g := 998400) (j := 1994) (by norm_num)
      (first_size h).1 (first_room h) (upper (first_size h).1) (by decide)
  · simpa only [Nat.cast_ofNat] using allow h (g := 587000) (j := 1581) (by norm_num)
      (second_room h).1 (second_room h).2 (upper (second_room h).1) (by decide)

theorem shared (h : Range t H) (le : k ≤ order (commonK t)) :
    Permits t H 0 (500*(995:ℝ)*k*t) := by
  have e := (Nat.cast_le (α := ℝ)).mpr le
  simpa only [Nat.cast_ofNat] using allow h (g := 0) (j := 995) (by norm_num)
    (common_room h).1 (common_room h).2
    (e.trans (upper (common_room h).1)) (by decide)
end Growth.LogCosts
end
@[expose] public noncomputable section
namespace Growth.LogCosts
open LabelCaps Real
set_option maxHeartbeats 650000
variable {t H g D K a b x y : ℝ} {p k u j : ℕ}

def blocks (t : ℝ) (u : ℕ) : ℕ := ⌈scale t (1000*(u:ℝ))⌉₊

theorem blocks_range (h : Range t H) (hi : u ≤ 470) :
    0 < blocks t u ∧ scale t 500 ^ (2*u) ≤ (blocks t u:ℝ) ∧
      (blocks t u:ℝ) ≤ 2 * scale t (1000*(u:ℝ)) ∧
      (blocks t u:ℝ) ≤ scale t 500 ^ 1988 := by
  have hp := scale_pos t (1000*(u:ℝ))
  have low := one_scale h.ht.le (show (0:ℝ) ≤ 1000*(u:ℝ) by positivity)
  have e : (blocks t u:ℝ) ≤ 2 * scale t (1000*(u:ℝ)) := by
    unfold blocks
    linarith [Nat.ceil_lt_add_one hp.le]
  refine ⟨Nat.one_le_ceil_iff.mpr hp, ?_, e, ?_⟩
  · rw [scale_mul]
    exact (scale_mono h.ht.le (by push_cast; linarith :
      500*((2*u:ℕ):ℝ) ≤ 1000*(u:ℝ))).trans (Nat.le_ceil _)
  · rw [scale_mul]
    have v : (u:ℝ) ≤ 470 := by exact_mod_cast hi
    exact e.trans (double_scale h.large (by push_cast; linarith)).le

theorem enough (h : Range t H) (pos : 1 ≤ K) (up : K ≤ scale t a)
    (hi : u ≤ 470) (gap : 1000*(u:ℝ) + a + 1 ≤ 3480000) :
    blocks t u * order K ≤ order (commonK t) := by
  have x := (blocks_range h hi).2.2.1
  have z := (upper pos).trans (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 4))
  have fit : 4 * scale t (1000*(u:ℝ) + a) ≤ commonK t := half_cost h gap
  rw [scale_add] at fit
  have e := (interval (common_room h).1).2.2.1
  have r := mul_le_mul x z (by positivity) (mul_nonneg (by norm_num) (scale_pos ..).le)
  have w : (blocks t u:ℝ) * order K ≤ (order (commonK t):ℝ) := by
    linarith only [r,fit,e]
  exact_mod_cast w

theorem first_fit (h : Range t H) :
    blocks t 470 * order (firstK t H) ≤ order (commonK t) :=
  enough h (first_size h).1 (first_size h).2 (by decide) (by norm_num)

theorem second_fit (h : Range t H) :
    blocks t 66 * order (secondK t) ≤ order (commonK t) :=
  enough h (second_room h).1 (le_refl (scale t 3411000)) (by decide) (by norm_num)
end Growth.LogCosts
end
@[expose] public noncomputable section
namespace Growth.TerminalIncidence
open Finset Interpolation DoubleTrace LabelCaps LogCosts Real
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 800000

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b a z t c D H g K : ℝ} {p k u j : ℕ}

def Translates (x : κ → E) (y : ι → E) (a D : ℝ) : Prop :=
  ∀ i, exp (-D) ≤ fraction (univ.filter fun j => a/2 ≤ |⟪x i,y j⟫|)

theorem high_cap (h : Range t H) (y : ι → E) (hm : LargeMeans y t H)
    (hp : k ≤ order (commonK t)) (v : E) (hv : ‖v‖ = 1) :
    hit v y ((scale t 500)⁻¹ ^ 995) ≤ ((scale t 500)⁻¹ ^ 995)^k := by
  refine by_means (j := 995) (g := 0) y h.large hm (by norm_num)
    (by norm_num) (by norm_num) ?_ v hv
  simpa only [Nat.cast_ofNat] using shared h hp

theorem obtain_row [Nonempty κ] (h : Range t H) (x : κ → E) (y : ι → E)
    (pos : 1 ≤ K) (hi : u ≤ 470)
    (fit : blocks t u * order K ≤ order (commonK t))
    (hg : 0 ≤ g) (hg' : g ≤ 999150)
    (gap : 500*((j+1:ℕ):ℝ) + 1 ≤ (997000+g)/2)
    (cost : Permits t H g (500*((j+1:ℕ):ℝ)*(order K)*t))
    (hm : LargeMeans y t H) (hd : D ≤ K/2) (tr : Translates x y z D) :
    Row x y (scale t 500) z (order (commonK t)) (order K) (blocks t u) u j := by
  obtain ⟨hr,lo,_,bud⟩ := blocks_range h hi
  obtain ⟨hp,ev,e,_⟩ := interval pos
  refine ⟨hr,hp,ev,fit,lo,bud,?_,?_,?_⟩
  · exact by_means y h.large hm hg hg' gap cost
  · exact high_cap h y hm ((Nat.div_le_self _ _).trans fit)
  · exact incidences x y tr (by linarith only [hd,e])

theorem close [Nonempty ι] [Nonempty κ] (h : Range t H) (x : κ → E) (y : ι → E)
    (unit : ∀ i, ‖y i‖ ≤ 1) (hm : LargeMeans y t H)
    (up : mixed x x (order (commonK t)) ≤ (2*max b (scale t (-2000000)))^(order (commonK t)))
    (weak : Translates x y (scale t (-1001000)) (firstD t H))
    (strong : scale t (-772000) ≤ b → Translates x y b (secondD t H)) : False := by
  obtain ⟨hq,he⟩ := base h
  obtain ⟨f,s⟩ := special h
  refine incompatible (p := order (commonK t)) (b := b) x y unit hq he ?_ ?_ ?_
  · rw [negative]
    norm_num
    exact up
  · rw [negative]
    refine ⟨_,_,obtain_row (u := 470) (j := 1993) h x y (first_size h).1 (by decide) (first_fit h)
      (g := 998400) (by norm_num) (by norm_num) (by norm_num) ?_ hm (first_inc h) ?_⟩
    · norm_num at f ⊢; exact f
    · norm_num; exact weak
  · rw [negative]
    intro hb
    refine ⟨_,_,obtain_row (u := 66) (j := 1580) h x y (second_room h).1 (by decide) (second_fit h)
      (g := 587000) (by norm_num) (by norm_num) (by norm_num) ?_ hm (second_inc h) ?_⟩
    · norm_num at s ⊢; exact s
    · norm_num at hb; exact strong hb
end Growth.TerminalIncidence
end
@[expose] public noncomputable section
namespace Growth.TerminalIncidence
open Finset Interpolation DoubleTrace LabelCaps LogCosts Real
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 800000

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b a z t c D H g K : ℝ} {p k u j : ℕ}

theorem cutoff (h : Range t H) (lower : scale t (-2000000) ≤ a) :
    exp (-scale t 3510000) ≤ a ^ order (commonK t) := by
  have e := upper (common_room h).1
  have c := mul_le_mul_of_nonneg_left e (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2000000) h.ht.le)
  have v : 8000000*t ≤ scale t 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num) h.ht.le) (charge h.clock)
  have b : 2000000*t*(order (commonK t)) ≤ scale t 3510000 := by
    refine c.trans ?_
    calc
      _ = 8000000*t*commonK t := by ring
      _ ≤ scale t 2 * commonK t := mul_le_mul_of_nonneg_right v (scale_pos ..).le
      _ ≤ scale t 3510000 := by
        unfold commonK
        rw [← scale_add]
        exact scale_mono h.ht.le (by norm_num)
  refine le_trans ?_ (pow_le_pow_left₀ (scale_pos t (-2000000)).le lower _)
  rw [scale_mul]
  unfold scale at b ⊢
  rw [exp_le_exp]
  linarith only [b]

theorem power_cost (h : Range t H) :
    2 * exp (scale t 3460000) ≤ (2:ℝ)^order (commonK t) := by
  have cost : 4 * scale t 3460000 ≤ commonK t :=
    half_cost h (by norm_num)
  have one := one_scale h.ht.le (by norm_num : (0:ℝ) ≤ 3460000)
  have e := (interval (common_room h).1).2.2.1
  have l : exp (1/2) ≤ 2 := by
    have i := add_one_le_exp (-(1/2))
    rw [exp_neg] at i
    have p := exp_pos (1/2)
    have u := mul_le_mul_of_nonneg_right i p.le
    rw [inv_mul_cancel₀ p.ne'] at u
    linarith only [u]
  calc
    _ ≤ exp 1 * exp (scale t 3460000) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos ..).le
    _ ≤ exp (1/2) ^ order (commonK t) := by
      rw [← exp_add,← exp_nat_mul,exp_le_exp]
      linarith only [cost,one,e]
    _ ≤ _ := pow_le_pow_left₀ (exp_pos ..).le l _

theorem remove_loss (h : Range t H) (lower : scale t (-2000000) ≤ a)
    (count : z ≤ exp (scale t 3460000) *
      (a ^ order (commonK t) + exp (-scale t 3510000))) :
    z ≤ (2*a)^order (commonK t) := by
  have s := cutoff h lower
  have a0 := (scale_pos ..).trans_le lower
  refine count.trans ?_
  rw [mul_pow]
  calc
    _ ≤ exp (scale t 3460000) * (a^order (commonK t) + a^order (commonK t)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl s) (exp_pos ..).le
    _ = 2*exp (scale t 3460000)*a^order (commonK t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (power_cost h) (by positivity)
end Growth.TerminalIncidence
end
@[expose] public noncomputable section
namespace Growth.TerminalIncidence
open Finset Interpolation DoubleTrace LabelCaps LogCosts Real
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 800000

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b a z t c D H g K : ℝ} {p k u j : ℕ}

def PairCount (x : κ → E) (A : κ → κ → Prop) (t : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → (∀ i j, A i j → |⟪x i,x j⟫| ≤ a) →
      mixed x x (order (commonK t)) ≤ exp (scale t 3460000) *
        (a ^ order (commonK t) + exp (-scale t 3510000))

theorem moment_one [Nonempty κ] (x : κ → E) (unit : ∀ i, ‖x i‖ ≤ 1) (p : ℕ) :
    mixed x x p ≤ 1 := by
  have s (i j : κ) : |⟪x i,x j⟫|^p ≤ 1 := by
    apply pow_le_one₀ (abs_nonneg _)
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (unit i) (unit j) (norm_nonneg _) zero_le_one).trans (by norm_num))
  have e := expect_le_expect (s := univ) (fun i _ =>
    expect_le_expect (s := univ) fun j _ => s i j)
  simpa only [mixed,expect_const univ_nonempty] using e

theorem impossible [Nonempty ι] [Nonempty κ] (h : Range t H)
    (x : κ → E) (y : ι → E) (A : κ → κ → Prop)
    (ux : ∀ i, ‖x i‖ ≤ 1) (uy : ∀ i, ‖y i‖ ≤ 1)
    (count : PairCount x A t) (hm : LargeMeans y t H)
    (weak : Translates x y (scale t (-1001000)) (firstD t H))
    (strong : ∀ i j, A i j → scale t (-772000) ≤ |⟪x i,x j⟫| →
      Translates x y |⟪x i,x j⟫| (secondD t H)) : False := by
  classical
  let val (w : κ × κ) := if A w.1 w.2 then |⟪x w.1,x w.2⟫| else 0
  obtain ⟨⟨i,j⟩,_,e⟩ := univ.exists_max_image val univ_nonempty
  let b := val (i,j)
  let a := max b (scale t (-2000000))
  have low : scale t (-2000000) ≤ a := le_max_right _ _
  have a0 := (scale_pos ..).trans_le low
  have high (s d : κ) (hs : A s d) : |⟪x s,x d⟫| ≤ a := by
    have q : val (s,d) ≤ b := e (s,d) (mem_univ _)
    simpa only [val,hs,ite_true] using (q.trans (le_max_left b (scale t (-2000000))))
  refine close (b := b) h x y uy hm ?_ weak ?_
  · by_cases ha : a < 1
    · exact remove_loss h low (count a a0 ha high)
    · refine (moment_one x ux _).trans ?_
      apply one_le_pow₀
      change 1 ≤ 2*a
      linarith
  · intro hb
    have p : A i j := by
      by_contra ne
      have z : b = 0 := by simp [b,val,ne]
      exact (scale_pos ..).not_ge (hb.trans_eq z)
    have eq : b = |⟪x i,x j⟫| := by simp [b,val,p]
    rw [eq] at hb ⊢
    exact strong i j p hb
end Growth.TerminalIncidence
end
