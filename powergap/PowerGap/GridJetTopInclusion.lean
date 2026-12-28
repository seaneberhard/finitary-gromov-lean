/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetTopSlots

/-! Expansion of the sum over distinct labels in products of power sums. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ℕ}

theorem represent_injective (np : 0 < N) (s : Finset ι) (d : ι → Slot) :
    Represents (injectiveSum (N := N) s d) s.card (size s d)
      (budget N (Fintype.card ι) s.card) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [card_empty,show size ∅ d = 0 by simp [size]]
    exact represent_empty N d
  | @insert i s h ih =>
    let C := budget N (Fintype.card ι) s.card
    have a := (ih d).attach (d i)
    have u : ∀ j ∈ s, Represents (injectiveSum (N := N) s (merge d j (d i)))
        (s.card+1) (size s d + charge (d i)) C := by
      intro j hj
      rw [← size_merge d hj (d i)]
      exact (ih _).relax (Nat.le_succ _) le_rfl le_rfl
    have b := represent_sum (F := fun j => injectiveSum (N := N) s (merge d j (d i)))
      (C := fun _ => C) s u
    have e := (a.sub b).scale (N:ℂ)⁻¹
    have lt : s.card < Fintype.card ι := by
      have v := card_le_univ (insert i s)
      rwa [card_insert_of_notMem h] at v
    have nz : (N:ℂ) ≠ 0 := by exact_mod_cast np.ne'
    simp only [← insert_sum h,inv_mul_cancel_left₀ nz,norm_inv,Complex.norm_natCast,
      sum_const,nsmul_eq_mul,C,budget_step np lt] at e
    rw [card_insert_of_notMem h,show size (insert i s) d = size s d + charge (d i)
      by rw [size,sum_insert h,add_comm,size]]
    exact e

theorem power_sum_expansion (np : 0 < N) (d : ι → Slot) :
    Represents (fun z : Fin N → ℂ => ∑ x : ι → Fin N, inc univ d x z)
      (Fintype.card ι) (size univ d) (Fintype.card ι).factorial := by
  have h := represent_injective np univ d
  rw [card_univ,budget_stop] at h
  exact h

end Growth.ScalarGrid.Traces

end

/-! Encode a ratio monomial including both powers of the anchor at its own index. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Seam (mass mass_nonneg)
open MvPolynomial

variable {k N : ℕ}

abbrev Label (k : ℕ) := Option (Fin k)
abbrev Assignment (k N : ℕ) := Label k → Fin N

def encode (d : Pair k →₀ ℕ) : Label k → Slot
  | none => (∑ i, d (Sum.inr i), ∑ i, d (Sum.inl i))
  | some i => (d (Sum.inl i), d (Sum.inr i))

def sample (x : Assignment k N) (z : Fin N → ℂ) := fun i : Fin k => z (x (some i))/z (x none)

theorem encode_size (d : Pair k →₀ ℕ) :
    size univ (encode d) = 2 * (d.sum fun _ n => n) := by
  rw [size,Fintype.sum_option,Finsupp.sum_fintype _ _ (by intros;rfl),Fintype.sum_sum_type]
  simp only [charge,encode,sum_add_distrib]
  omega

theorem encode_monomial (d : Pair k →₀ ℕ) (x : Assignment k N)
    (z : Fin N → ℂ) :
    (d.prod fun i n => (twin (sample x z) i)^n) = mon univ (encode d) x z := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_sum_type,
    mon,Fintype.prod_option]
  simp only [twin,Sum.elim_inl,Sum.elim_inr,sample,term,encode,inv_div]
  simp only [div_eq_mul_inv,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
  ring

open Classical in
def assignments (k N : ℕ) : Finset (Assignment k N) :=
  univ.filter Function.Injective

theorem mem_assignments {x : Assignment k N} :
    x ∈ assignments k N ↔ Function.Injective x := by
  classical
  simp [assignments]

theorem assignments_pos (h : k+1 ≤ N) : 0 < (assignments k N).card := by
  have e : Fintype.card (Label k) ≤ Fintype.card (Fin N) := by
    unfold Label
    rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
    exact h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e
  exact card_pos.mpr ⟨f,mem_assignments.mpr f.injective⟩

theorem mon_assignments (d : Pair k →₀ ℕ) (z : Fin N → ℂ) :
    (∑ x ∈ assignments k N, (d.prod fun i n => (twin (sample x z) i)^n)) =
      injectiveSum univ (encode d) z := by
  classical
  rw [assignments,sum_filter,injectiveSum]
  simp only [inc,coe_univ,Set.injOn_univ,encode_monomial]

end Growth.ScalarGrid.Traces

end

/-! Average a paired polynomial over all ordered distinct tuples, with power sum budgets. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Seam (mass mass_nonneg)
open MvPolynomial

variable {k N : ℕ}

def sampledSum (P : MvPolynomial (Pair k) ℂ) (z : Fin N → ℂ) :=
  ∑ x ∈ assignments k N, eval (twin (sample x z)) P

def averaged (P : MvPolynomial (Pair k) ℂ) (z : Fin N → ℂ) :=
  ((assignments k N).card:ℂ)⁻¹ * sampledSum P z

theorem sampled_monomials (P : MvPolynomial (Pair k) ℂ) :
    sampledSum (N := N) P = fun z =>
      ∑ d ∈ P.support, P.coeff d * injectiveSum univ (encode d) z := by
  funext z
  unfold sampledSum
  conv_lhs => rw [P.as_sum]
  simp only [map_sum,eval_monomial]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← mul_sum,mon_assignments]

theorem sum_representation (np : 0 < N) (P : MvPolynomial (Pair k) ℂ) :
    Represents (sampledSum (N := N) P) (k+1) (2*P.totalDegree) (mass P * (k+1).factorial) := by
  rw [sampled_monomials,mass,sum_mul]
  apply represent_sum
  intro d hd
  have e := represent_injective np univ (encode d)
  rw [card_univ,budget_stop,encode_size] at e
  have c : Fintype.card (Label k) = k+1 := by
    unfold Label
    rw [Fintype.card_option,Fintype.card_fin]
  rw [c] at e
  exact (e.scale (P.coeff d)).relax le_rfl (Nat.mul_le_mul_left _ (le_totalDegree hd)) le_rfl

theorem average_representation (h : k+1 ≤ N) (P : MvPolynomial (Pair k) ℂ) :
    Represents (averaged (N := N) P) (k+1) (2*P.totalDegree) (mass P * (k+1).factorial) := by
  have e := (sum_representation (by omega : 0 < N) P).scale (((assignments k N).card:ℂ)⁻¹)
  have u : (1:ℝ) ≤ ↑(assignments k N).card := by exact_mod_cast assignments_pos h
  refine e.relax le_rfl le_rfl (mul_le_of_le_one_left (mul_nonneg (mass_nonneg _)
    (Nat.cast_nonneg _)) ?_)
  rw [norm_inv,Complex.norm_natCast]
  exact inv_le_one_iff₀.mpr (Or.inr u)

end Growth.ScalarGrid.Traces

end

/-! A single trace expression for all the approximate scalar returns. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Seam (mass mass_nonneg)
open MvPolynomial

variable {k N : ℕ}

open Growth.ScalarGrid.Perturb (Inputs Fits ratio)
variable {P : MvPolynomial (Pair k) ℂ} {z : Fin N → ℂ} {A L J : ℕ} {ε : ℝ}

theorem averaged_one (h : k+1 ≤ N) (c : eval (twin (1 : Fin k → ℂ)) P = 1) :
    averaged (N := N) P 1 = 1 := by
  have nz : ((assignments k N).card:ℂ) ≠ 0 := by exact_mod_cast (assignments_pos h).ne'
  have e (x : Assignment k N) : sample x 1 = 1 := by funext i; simp [sample]
  simp only [averaged,sampledSum,e,c,sum_const,nsmul_eq_mul,mul_one,inv_mul_cancel₀ nz]

theorem averaged_bound (h : k+1 ≤ N) {M : ℝ}
    (u : ∀ (j : Fin N) (φ : Fin k ↪ Fin N), ‖eval (twin (ratio z j φ)) P‖ ≤ M) :
    ‖averaged P z‖ ≤ M := by
  have p : (0:ℝ) < ↑(assignments k N).card := Nat.cast_pos.mpr (assignments_pos h)
  rw [averaged,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ p,sampledSum]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  let φ : Fin k ↪ Fin N := ⟨fun i => x (some i),
    (mem_assignments.mp hx).comp (Option.some_injective _)⟩
  exact u (x none) φ

theorem trace_selector (v : Inputs N k A L J ε) (h : k+1 ≤ N) :
    ∃ f : Expression, f.eval (1 : Fin N → ℂ) = 1 ∧
      f.factors ≤ k+1 ∧ f.degree ≤ 264978*(k*L) ∧
      f.mass ≤ Real.exp (8300*(↑(k*L):ℝ)) * (k+1).factorial ∧
      ∀ {s : ℕ} {a : Fin N → ℂ} {p : ℝ}, A < s → s ≤ L → 0 ≤ p → p ≤ 1/4 →
        Fits s a ε p → (∀ i, 1/2 ≤ ‖a i‖) ∧
        ‖f.eval a‖ ≤ Real.exp (140789*(↑(k*L):ℝ)) * (4*p)^(J+1) := by
  obtain ⟨P,e,d,m,small⟩ := v.scalar_selector
  obtain ⟨f,r,w,y,u⟩ := average_representation h P
  refine ⟨f,(r _).trans (averaged_one h e),w,by omega,
    u.trans (mul_le_mul_of_nonneg_right m (Nat.cast_nonneg _)),?_⟩
  intro s a p free sl lo hi fit
  obtain ⟨nz,est⟩ := small free sl lo hi fit
  rw [r]
  exact ⟨nz,averaged_bound h est⟩

end Growth.ScalarGrid.Traces

end
