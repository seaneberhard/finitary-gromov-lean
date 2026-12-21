/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkNear
public import PowerGap.BulkPositive
public import PowerGap.BulkCost

/-! A dense cluster can carry significant weight only where the combined density is large. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Bulk
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {I : Type} [Fintype I] {D : ℝ} {g : ℕ → ℂ} {Y : I → ℂ}
  {r L : ℕ} {b : I → Finset I}

theorem piece_small {f : I → ℝ} {i : I} (p : 0 ≤ D)
    (fee : 1024*D < (r:ℝ)*K)
    (h : r ≤ (b i).card)
    (nn : ∀ j, 0 ≤ f j)
    (x : ∑ j, f j ≤ 16*D)
    (cl : ∀ j ∈ b i, f i ≤ f j + (K:ℝ)/32) :
    f i ≤ (K:ℝ)/16 := by
  have q (j : I) (hj : j ∈ b i) : f i - (K:ℝ)/32 ≤ f j :=
    sub_le_iff_le_add.mpr (cl j hj)
  have u := (sum_le_sum q).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => nn j)).trans x)
  rw [sum_const,nsmul_eq_mul] at u
  have z : 1024*D < ((b i).card:ℝ)*K :=
    fee.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))
  have pos : 0 < ((b i).card:ℝ) :=
    pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) z) (by positivity)
  apply le_of_mul_le_mul_left _ pos
  linarith only [u,z,p]

omit [Fintype I] in
theorem near_weight (a : Grid N g) (np : m < N)
    (u : ∀ i, ‖Y i‖ = 1) (e : 0 ≤ ρ) (j : ρ ≤ 1)
    (cl : ∀ i, ∀ h ∈ b i, (N:ℝ)^2 * ‖Y i-Y h‖ ≤ (K:ℝ)/32)
    (k : ℕ) (i : I) (h : I) (w : h ∈ b i) :
    lens m (Y i*ρ*g k) ≤ lens m (Y h*ρ*g k) + (K:ℝ)/32 := by
  simp only [mul_assoc]
  exact lens_close (u i) (u h) (by rw [norm_mul,a.unit,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg e]; exact j) np.le (cl i h w)

theorem Grid.density (a : Grid N g) (mp : 0 < m) (np : m < N)
    (unit : ‖z‖ = 1) (e : 0 ≤ ρ) (j : ρ ≤ 1) (tiny : (N:ℝ)*ρ^m ≤ 1/8)
    (k : ℕ) : 0 ≤ lens m (z*ρ*g k) ∧ lens m (z*ρ*g k) ≤ N := by
  have eq : ‖z*ρ*g k‖ = ρ := by
    rw [norm_mul,a.unit,mul_one,norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e]
  exact ⟨sum_positive mp (eq.le.trans j) (by rw [eq]; exact
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr np.le) (by positivity)).trans tiny),
    lens_upper np (eq.le.trans j)⟩

end BGT.Gap.Power.Rotations.Sketch.Bulk
