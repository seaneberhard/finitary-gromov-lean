/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeamBox

/-! One product of the filters handles all the competing divisors. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (divisors)

structure Global (r L A J : ℕ) (w : σ → ℂ) (S : Finset σ) (P : Poly) : Prop where
  wt : mass P ≤ 1
  deg : (P.totalDegree:ℝ) ≤ (divisors r).card * price L A J
  val : eval w P = 1
  vanishes : ∀ d ∈ divisors r, active r L A J d w S → kills r L A J d P S

variable {r L A J : ℕ} {w : σ → ℂ} {S : Finset σ}

theorem combine (P : ℕ → Poly) (h : ∀ d ∈ divisors r, Valid r L A J d w S (P d)) :
    Global r L A J w S (∏ d ∈ divisors r, P d) := by
  constructor
  · apply (mass_prod _ _).trans
    apply (compare_prod (g := fun _ => (1:ℝ)) (fun _ _ => mass_nonneg _)
      (fun d hd => (h d hd).wt)).trans
    simp
  · have b := degree_prod (divisors r) P
    have c : ((∏ d ∈ divisors r, P d).totalDegree:ℝ) ≤ ∑ d ∈ divisors r, ((P d).totalDegree:ℝ) := by
      exact_mod_cast b
    apply c.trans
    apply (sum_le_sum (fun d hd => (h d hd).deg)).trans
    rw [sum_const,nsmul_eq_mul]
  · rw [map_prod]
    exact prod_eq_one fun d hd => (h d hd).val
  · intro d hd a s sp sl g t z hz
    exact Ideal.prod_mem _ hd ((h d hd).vanishes a s sp sl g t z hz)

theorem global_exists (rp : 0 < r) (rl : r ≤ L) (ap : 0 < A)
    (J : ℕ) (w : σ → ℂ) (S : Finset σ) :
    ∃ P : Poly, Global r L A J w S P := by
  classical
  have all : ∀ d : ℕ, ∃ Q : Poly, d ∈ divisors r → Valid r L A J d w S Q := by
    intro d
    by_cases hd : d ∈ divisors r
    · obtain ⟨Q,hQ⟩ := filter_exists rp rl ap J w S d hd
      exact ⟨Q,fun _ => hQ⟩
    · exact ⟨1, fun h => (hd h).elim⟩
  have e : ∀ d ∈ divisors r, Valid r L A J d w S (Classical.choose (all d)) :=
    fun d hd => Classical.choose_spec (all d) hd
  exact ⟨_,combine _ e⟩

end Growth.ScalarGrid.Seam

end

/-! A single product has zero jets at every sufficiently close distinct centre. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (Controlled gap mismatch alternative divisors)

variable {r s L A J : ℕ} {w z : σ → ℂ} {S : Finset σ} {P : MvPolynomial σ ℂ} {ε : ℝ}

theorem evaluation (x : σ → ℂ) (unit : ∀ i, ‖x i‖ = 1) (p : Poly) :
    ‖eval x p‖ ≤ mass p := by
  rw [MvPolynomial.eval_eq]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun d _ => by
    rw [norm_mul, norm_prod]
    simp only [norm_pow,unit,one_pow,prod_const_one,mul_one,le_refl]

theorem Global.exact_mass (h : Global r L A J w S P) (unit : ∀ i, ‖w i‖ = 1) :
    mass P = 1 := by
  have b := evaluation w unit P
  rw [h.val,norm_one] at b
  exact h.wt.antisymm b

theorem center_value (r L A J : ℕ) (nz : ∀ i ∈ S, w i ≠ 0) :
    eval w (onGrid r L A J w S) = 1 := by
  have k := Ideal.pow_le_pow_right (Nat.succ_pos J : 1 ≤ J+1) (onGrid_center r L A J nz)
  rw [pow_one,mem_at,map_sub,map_one,sub_eq_zero] at k
  exact k

variable [Fintype σ]

theorem Global.close (h : Global r L A J w S P)
    (cw : Controlled r w ε) (cz : Controlled s z ε)
    (rl : r ≤ L) (sl : s ≤ L) (ap : 0 < A)
    (room : 8*((Fintype.card σ:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ))
    (budget : S.card ≤ A^2*J) (diff : 0 < (mismatch w z S).card)
    (near : 4*((A:ℝ)*L)^2 * gap w z S < S.card) :
    P * onGrid r L A J w S ∈ (atPoint z)^(J+1) := by
  have nz : ∀ i ∈ S, w i ≠ 0 := fun i _ => norm_ne_zero_iff.mp (by rw [cw.unit]; norm_num)
  obtain ⟨a,_,cases⟩ := (alternative cw cz S rl sl ap room budget).resolve_left near.not_ge
  rcases cases with ⟨i,hi,_,q⟩ | ⟨mem,both,few⟩
  · have hd : r.gcd s ∈ divisors r := by
      have dv := Nat.gcd_dvd_left r s
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd cw.pos dv)),dv⟩
    exact Ideal.mul_mem_right _ _
      (h.vanishes _ hd ⟨i,hi,q⟩ s cz.pos sl rfl a z (fun i _ => cz.root i))
  · exact Ideal.mul_mem_left _ _ (onGrid_hit mem nz both diff few)

end Growth.ScalarGrid.Seam

end

/-! At a fixed centre a polynomial of bounded cost kills all nearby competing jets. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type} [Fintype σ]

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap Controlled divisors mismatch)

variable {r L A J : ℕ} {w : σ → ℂ} {S : Finset σ} {ε : ℝ}

def totalPrice (r L A J : ℕ) : ℝ :=
  (divisors r).card * price L A J + ↑(3*J*((divisors r).card*A*L))

theorem near_filter (cw : Controlled r w ε) (rl : r ≤ L) (ap : 0 < A)
    (room : 8*((Fintype.card σ:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ))
    (budget : S.card ≤ A^2*J) :
    ∃ Q : Poly, eval w Q = 1 ∧ mass Q ≤ allowanceMass S.card J ∧
      (Q.totalDegree:ℝ) ≤ totalPrice r L A J ∧
      ∀ s : ℕ, s ≤ L → ∀ z : σ → ℂ, Controlled s z ε → 0 < (mismatch w z S).card →
        4*((A:ℝ)*L)^2 * gap w z S < S.card → Q ∈ (atPoint z)^(J+1) := by
  obtain ⟨P,h⟩ := global_exists cw.pos rl ap J w S
  have nz : ∀ i ∈ S, w i ≠ 0 := fun i _ => norm_ne_zero_iff.mp (by rw [cw.unit]; norm_num)
  refine ⟨P * onGrid r L A J w S, ?_, ?_, ?_, fun s sl z cz dif n =>
    h.close cw cz rl sl ap room budget dif n⟩
  · rw [map_mul,h.val,center_value _ _ _ _ nz,one_mul]
  · apply (mass_mul _ _).trans
    rw [h.exact_mass cw.unit,one_mul]
    exact onGrid_mass _ _ _ _ fun i _ => cw.unit i
  · have d := totalDegree_mul P (onGrid r L A J w S)
    have de : ((P * onGrid r L A J w S).totalDegree:ℝ) ≤ P.totalDegree +
        ((onGrid r L A J w S).totalDegree:ℝ) := by exact_mod_cast d
    apply de.trans
    apply add_le_add h.deg
    exact_mod_cast onGrid_degree cw.pos L A J w S

end Growth.ScalarGrid.Seam

end
