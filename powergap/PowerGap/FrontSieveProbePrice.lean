/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveProbeLower

/-! A logarithmic squared number of probes suffices, uniformly on all test vectors. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Sample

variable {A B R : Type} {n k J h : ℕ}

open Matrix
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {X Y : Matrix I I ℝ} {u : I → ℝ}

theorem price {d b : ℝ} (small : d ≤ 2^h)
    (enough : 128*(h:ℝ)^2 ≤ J*b^2) (N : ℝ) (hp : 0 ≤ N) :
    (J:ℝ)^h * (h:ℝ)^(2*h) * (d*(4*N)^(2*h)) ≤
      (b/2*N*J)^(2*h) := by
  have step : (J:ℝ)*h^2*(2*(4*N)^2) ≤ (b/2*N*J)^2 := by
    have z := mul_le_mul_of_nonneg_right enough
      (show 0 ≤ (J:ℝ)*N^2 by positivity)
    linarith only [z]
  calc
    _ ≤ (J:ℝ)^h * (h:ℝ)^(2*h) * (2^h*(4*N)^(2*h)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small
        (by positivity)) (by positivity)
    _ = ((J:ℝ)*h^2*(2*(4*N)^2))^h := by
      simp only [mul_pow,← pow_mul]
    _ ≤ ((b/2*N*J)^2)^h := pow_le_pow_left₀ (by positivity) step h
    _ = _ := (pow_mul _ _ _).symm

def sample (U : A → Matrix I I ℝ) (f : Fin J → A) :=
  ∑ i, centered U (f i)

theorem probes [Nonempty A] (U : A → Matrix I I ℝ) (p : ∀ x, IsRot (U x))
    (h : ℕ) (dyadic : h = 2^k) (dim : (Fintype.card I : ℝ) ≤ 2^h)
    {b : ℝ} (nonneg : 0 ≤ b) (enough : 128*(h:ℝ)^2 ≤ J*b^2) :
    ∃ f : Fin J → A, ∀ y : I → ℝ, 0 < y ⬝ᵥ y →
      y ⬝ᵥ (sample U f *ᵥ y) ≤ (b/2*Fintype.card A*J) * (y ⬝ᵥ y) := by
  have aux (v : Fin (2*h) → A) :
      Matrix.traceAddMonoidHom I ℝ (word fun i => centered U (v i)) ≤
      Fintype.card I * (4*(Fintype.card A:ℝ))^(2*h) := by
    have z := product_bound U p v 1 (IsRot.one I)
    rw [one_mul] at z
    exact (le_abs_self _).trans z
  obtain ⟨f,r⟩ := pick _ (centered_zero U) _ J (by rw [dyadic]; positivity)
    (by positivity) aux
  have symm : (sample U f)ᵀ = sample U f := by
    simp only [sample,transpose_sum,centered_symm]
  refine ⟨f,fun y hy => trace_test (by positivity) symm hy dyadic ?_⟩
  exact r.trans (price dim enough _ (by positivity))

end Sample
end Growth.Sieve
