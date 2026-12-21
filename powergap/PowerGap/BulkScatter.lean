/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkPieces

/-! A bound for the total number of labels with too many neighbors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Bulk
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {I : Type} [Fintype I] {D : ℝ} {g : ℕ → ℂ} {Y : I → ℂ}
  {r L : ℕ} {b : I → Finset I} {H : ℕ → ℝ}

theorem scatter (a : Grid N g) (np : m+m < N) (kp : 0 < K) (fit : K ≤ m)
    (e : 0 ≤ ρ) (j : ρ ≤ 1) (half : 1/2 ≤ ρ^K) (tiny : (N:ℝ)*ρ^m ≤ 1/8)
    (p : 0 ≤ D) (unit : ∀ i, ‖Y i‖ = 1)
    (cl : ∀ i, ∀ h ∈ b i, (N:ℝ)^2 * ‖Y i-Y h‖ ≤ (K:ℝ)/32)
    (cost : 1024*D < (r:ℝ)*K)
    (loss : 1024*D*(∑ k ∈ range N, H k) < (L:ℝ)*K)
    (pos : ∀ k, 0 ≤ H k)
    (mass : ∀ k ∈ range N,
      ∑ i, lens m (Y i*ρ*g k) ≤ 8*D+4*D*H k)
    (A : Finset I) (large : L ≤ 4*A.card) :
    ∃ i ∈ A, (b i).card ≤ r := by
  by_contra! bad
  have mn : m < N := by omega
  have nn : 0 < N := by omega
  let f (i : I) (k : ℕ) := lens m (Y i*ρ*g k)
  have val (i : I) (k : ℕ) : 0 ≤ f i k ∧ f i k ≤ N :=
    a.density (by omega) mn (unit i) e j tiny k
  have paid (k : ℕ) (hk : k ∈ range N) :
      ∑ i ∈ A, f i k ^ 2 ≤ ((K:ℝ)/16)*∑ i ∈ A, f i k + 16*N*D*H k := by
    have dom : ∑ i ∈ A, f i k ≤ ∑ i, f i k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (val i k).1)
    refine square_charge p (pos k) (fun i _ => (val i k).1) (fun i _ => (val i k).2) dom ?_ ?_
    · exact fun h i hi => piece_small (b := b) (i := i) (f := fun z => f z k) p cost (bad i hi).le (fun z => (val z k).1) h
        (near_weight a mn unit e j cl k i)
    intro h
    have d : ∑ i, f i k ≤ 8*D+4*D*H k := mass k hk
    linarith only [d,h,p]
  have q (i : I) (_ : i ∈ A) : (N:ℝ)*K ≤ 8*∑ k ∈ range N, f i k ^ 2 := by
    have hw : ‖Y i*ρ‖ = ρ := by
      rw [norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e]
    exact a.lower np fit (hw.le.trans j) (by rw [hw]; exact half)
  have v := many_large nn (fun i (_ : i ∈ A) => a.mass mn (Y i*ρ)) q paid
  have l : (L:ℝ) ≤ 4*A.card := by exact_mod_cast large
  linarith only [loss,v,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) K)]

end BGT.Gap.Power.Rotations.Sketch.Bulk
