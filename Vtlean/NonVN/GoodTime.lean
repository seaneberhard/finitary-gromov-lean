import Vtlean.HarmonicSumLog
import Vtlean.GrowthEntropy
import Vtlean.JointEntropy

/-!
# The good entropy time between R^0.6 and R^0.65

The underlying harmonic sum, entropy telescoping, support bound and
nonnegativity are the existing vtlean lemmas.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {x d : ℝ}

theorem entropy_interval (hx : 40 ≤ x) :
    x/40 < ∑ k ∈ Finset.Ico ⌊exp (3/5*x)⌋₊ ⌊exp (13/20*x)⌋₊, (1:ℝ)/(k+1) := by
  let a := ⌊exp (3/5*x)⌋₊
  let b := ⌊exp (13/20*x)⌋₊
  have hab : a ≤ b := Nat.floor_mono (exp_le_exp.mpr (by linarith))
  have ha : (a:ℝ)+1 ≤ exp (3/5*x+1) := by
    have hf : (a:ℝ) ≤ exp (3/5*x) := Nat.floor_le (exp_pos _).le
    rw [exp_add]
    have hu : 1 ≤ exp (3/5*x) := Real.one_le_exp_iff.mpr (by linarith)
    nlinarith [Real.add_one_le_exp 1]
  have hb : exp (13/20*x) < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hloga := (Real.log_le_iff_le_exp (by positivity : 0 < (a:ℝ)+1)).mpr ha
  have hlogb := (Real.lt_log_iff_exp_lt (by positivity : 0 < (b:ℝ)+1)).mpr hb
  exact lt_of_lt_of_le (by linarith) (Vtlean.harmonic_shifted_ge_log_diff a b hab)

/-- Increment h k corresponds to the paper's h(k+1). The output is
indexed by k to avoid introducing a subtraction on natural numbers. -/
theorem good_time (h : ℕ → ℝ) (hx : 40 ≤ x) (hd : 1 ≤ d)
    (hpos : ∀ k, 0 ≤ h k) (hsum : ∑ k ∈ Finset.range ⌊exp x⌋₊, h k ≤ d*x) :
    ∃ k : ℕ, exp (3/5*x) < (k:ℝ)+1 ∧ (k:ℝ)+1 ≤ exp (13/20*x) ∧
      ((k:ℝ)+1)*h k ≤ 40*d := by
  let I := Finset.Ico ⌊exp (3/5*x)⌋₊ ⌊exp (13/20*x)⌋₊
  have hsub : I ⊆ Finset.range ⌊exp x⌋₊ := by
    intro k hk
    apply Finset.mem_range.mpr
    exact (Finset.mem_Ico.mp hk).2.trans_le (Nat.floor_mono (exp_le_exp.mpr (by linarith)))
  by_contra! hbad
  have hh : 40*d * (∑ k ∈ I, (1:ℝ)/(k+1)) ≤ ∑ k ∈ I, h k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ico.mp hk
    have h₁ : exp (3/5*x) < (k:ℝ)+1 :=
      (Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr hk₁) le_rfl)
    have h₂ : (k:ℝ)+1 ≤ exp (13/20*x) := by
      rw [←Nat.cast_succ]
      exact (Nat.cast_le.mpr hk₂).trans (Nat.floor_le (exp_pos _).le)
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith [hbad k h₁ h₂]
  have hu := hh.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hpos k)).trans hsum)
  have hl := mul_lt_mul_of_pos_left (entropy_interval hx) (by linarith : 0 < 40*d)
  unfold I at hu
  linarith

/-- The good time for the actual random walk in the existing vtlean project. -/
theorem graph_good_time {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (Γ : Vtlean.VTGraph V) (v : V) (hx : 40 ≤ x) (hd : 1 ≤ d)
    (hb : log (Γ.b v ⌊exp x⌋₊) ≤ d*x) :
    ∃ k : ℕ, exp (3/5*x) < (k:ℝ)+1 ∧ (k:ℝ)+1 ≤ exp (13/20*x) ∧
      ((k:ℝ)+1)*Γ.incrementalEntropy k v ≤ 40*d := by
  apply good_time _ hx hd (fun k => Γ.incrementalEntropy_nonneg k v)
  rw [←Γ.entropyAt_eq_sum]
  exact (Γ.entropyAt_le_log_b _ v).trans hb

end Vtlean.NonVN
