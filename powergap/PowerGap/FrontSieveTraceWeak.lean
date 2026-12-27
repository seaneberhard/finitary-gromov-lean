/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceProbe

/-! Independent replacements of a family by a weaker family in sums of squares. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

variable {A B : Type} [Fintype A] [Fintype B] {U V : A → Table I}
  {S T : B → Table I}

theorem rotate_four (g : A → I → B → I → ℝ) :
    (∑ a, ∑ i, ∑ b, ∑ j, g a i b j) = ∑ i, ∑ b, ∑ j, ∑ a, g a i b j := by
  let f := fun a => fun p : I × B × I => g a p.1 p.2.1 p.2.2
  simpa only [f, Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ) (f := f))

theorem both_sides (h : Weaker V U) (k : Weaker T S)
    (Z : Table I → Table I → I → I → ℝ)
    (left : ∀ Y i j, ∃ f : Table I →ₗ[ℝ] ℝ, ∀ X, Z X Y i j = f X)
    (right : ∀ X i j, ∃ f : Table I →ₗ[ℝ] ℝ, ∀ Y, Z X Y i j = f Y) :
    (∑ a, ∑ i, ∑ b, ∑ j, Z (V a) (T b) i j ^ 2) ≤
     ∑ a, ∑ i, ∑ b, ∑ j, Z (U a) (S b) i j ^ 2 := by
  refine le_trans (b := ∑ a, ∑ i, ∑ b, ∑ j, Z (U a) (T b) i j ^ 2) ?_ ?_
  · rw [rotate_four, rotate_four (fun a i b j => Z (U a) (T b) i j ^ 2)]
    refine sum_le_sum fun i _ => sum_le_sum fun b _ => sum_le_sum fun j _ => ?_
    obtain ⟨f,w⟩ := left (T b) i j
    simp only [w]
    exact h f
  · refine sum_le_sum fun a _ => sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun b j => Z (U a) (S b) i j ^ 2)]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨f,w⟩ := right (U a) i j
    simp only [w]
    exact k f

theorem Weaker.gram (h : Weaker V U) (k : Weaker T S) :
    pair (rowGram V) (rowGram T) ≤ pair (rowGram U) (rowGram S) := by
  rw [row_pair, row_pair]
  exact both_sides h k front
    (fun Y i j => ⟨frontL Y i j, fun _ => rfl⟩)
    (fun X i j => ⟨frontR X i j, fun _ => rfl⟩)

theorem Weaker.comm (h : Weaker V U) (k : Weaker T S) :
    error V T ≤ error U S := by
  exact both_sides h k (fun X Y i j => front X Y i j - back X Y i j)
    (fun Y i j => ⟨frontL Y i j - backL Y i j, fun _ => rfl⟩)
    (fun X i j => ⟨frontR X i j - backR X i j, fun _ => rfl⟩)

end Growth.Sieve
