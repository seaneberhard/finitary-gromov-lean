/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Form

/-! One vector controls all requested linear functionals and avoids
every small quadratic test, including all specified permutations of a
single quadratic form. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

variable {ι I J : Type} [Fintype ι] [DecidableEq ι] {a M B L : ℝ} {k : ℕ}
namespace Form
variable (P : Form ι)

theorem rotate_apply (σ : Equiv.Perm ι) (x : ι → ℝ) :
    P.A.submatrix σ.symm σ.symm *ᵥ x =
      shift σ *ᵥ (P.A *ᵥ (shift σ.symm *ᵥ x)) := by
  funext i
  simp only [BGT.Local.Paths.shift_apply]
  change (∑ j, P.A (σ.symm i) (σ.symm j) * x j) =
    ∑ j, P.A (σ.symm i) j * (shift σ.symm *ᵥ x) j
  rw [← Equiv.sum_comp σ (fun j => P.A (σ.symm i) (σ.symm j) * x j)]
  simp [BGT.Local.Paths.shift_apply]

theorem rotate_value (σ : Equiv.Perm ι) (x : ι → ℝ) :
    x ⬝ᵥ P.A.submatrix σ.symm σ.symm *ᵥ x =
      P.energy (shift σ.symm *ᵥ x) := by
  rw [P.rotate_apply,dotProduct_comm,moved_adj,dotProduct_comm]
  rfl

def rotate (σ : Equiv.Perm ι) : Form ι where
  A := P.A.submatrix σ.symm σ.symm
  sym := by rw [transpose_submatrix,P.sym]
  contract x := by
    rw [P.rotate_value,P.rotate_apply,moved_len]
    exact P.contract _

theorem rotate_trace (σ : Equiv.Perm ι) : (P.rotate σ).A.trace = P.A.trace := by
  exact Equiv.sum_comp σ.symm (fun i => P.A i i)

theorem rotate_energy (σ : Equiv.Perm ι) (x : ι → ℝ) :
    (P.rotate σ).energy x = P.energy (shift σ.symm *ᵥ x) :=
  P.rotate_value _ _

end Form

omit [DecidableEq ι] in
theorem from_signed (v x : ι → ℝ)
    (upper : direction v ⬝ᵥ x < L) (lower : (-direction v) ⬝ᵥ x < L) :
    |x ⬝ᵥ v| ≤ L * len v := by
  rw [neg_dotProduct] at lower
  rw [dotProduct_comm,dot_dir] at upper lower
  rcases (len_nn v).eq_or_lt with h|h
  · simpa only [← h,mul_zero] using dot_le x v
  rw [abs_le]
  exact ⟨by linarith only [(lt_div_iff₀ h).mp (show -L < x ⬝ᵥ v / len v from by linarith)],
    ((div_lt_iff₀ h).mp upper).le⟩

theorem select (s : Finset I) (u : Finset J) (v : I → ι → ℝ) (σ : J → Equiv.Perm ι)
    (P : Form ι) (b : ι → ℝ) (trace : 2*k + 4 ≤ P.A.trace)
    (size : 2 + len b^2 ≤ M) (ha : 0 < a) (fit : M*a ≤ 1) (kp : 1 ≤ k)
    (charge : 2 * (Fintype.card ι:ℝ) + 2*s.card + u.card*((k:ℝ)*M^(k+1)) ≤ B)
    (large : 2 ≤ L) (up : B < exp L) (low : B < ((2*a)^(k+1))⁻¹) :
    ∃ x : ι → ℝ, (∀ i ∈ s, |x ⬝ᵥ v i| ≤ L * len (v i)) ∧
      ∀ j ∈ u, a < P.energy (shift (σ j).symm *ᵥ (x+b)) := by
  let S := (univ : Finset Bool) ×ˢ s
  let f := fun i : Bool × I => if i.1 then direction (v i.2) else -direction (v i.2)
  let Q := fun j => (P.rotate (σ j)).shifted b
  have unit (i : Bool × I) (_ : i ∈ S) : f i ⬝ᵥ f i ≤ 1 := by
    rw [dot_self]
    have a : len (f i) ≤ 1 := by
      unfold f
      split <;> simpa only [len_neg] using len_dir (v i.2)
    exact (pow_le_pow_left₀ (len_nn _) a 2).trans (by norm_num)
  have spread (j : J) (_ : j ∈ u) : (Q j).Spread k M :=
    (P.rotate (σ j)).spread b (by rwa [P.rotate_trace]) size
  have cost : 2*(Fintype.card ι:ℝ) + S.card + u.card*((k:ℝ)*M^(k+1)) ≤ B := by
    simpa [S] using charge
  obtain ⟨x,t,z⟩ := test_point S u f Q unit spread ha (by nlinarith [sq_nonneg (len b)])
    fit kp cost large up low
  refine ⟨x,fun i hi => from_signed (v i) x ?_ ?_,?_⟩
  · exact t (true,i) (mem_product.mpr ⟨mem_univ _,hi⟩)
  · exact t (false,i) (mem_product.mpr ⟨mem_univ _,hi⟩)
  intro j hj
  rw [← P.rotate_energy]
  exact z j hj

end BGT.Gap.Power.Test
