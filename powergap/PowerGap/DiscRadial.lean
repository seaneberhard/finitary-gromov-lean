/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscMaximal

/-! Maximal cost may be used at a phase and its conjugate for a real coefficient sequence. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def realPoly (n : ℕ) (f : ℕ → ℝ) (z : ℂ) := poly n (fun j => (f j : ℂ)) z

theorem realPoly_conj (n : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    realPoly n f (conj z) = conj (realPoly n f z) := by
  simp only [realPoly,poly,map_sum,map_mul,map_pow,Complex.conj_ofReal]

def OnRadius (u z : ℂ) := ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (z=s*u ∨ z=conj (s*u))

theorem OnRadius.conjugate (v : OnRadius z w) : OnRadius z (conj w) := by
  obtain ⟨s,a,b,rfl|rfl⟩ := v
  · exact ⟨s,a,b,Or.inr rfl⟩
  rw [starRingEnd_apply,starRingEnd_apply,star_star]
  exact ⟨s,a,b,Or.inl rfl⟩

def Rate (h N : ℕ) (ε : ℝ) := ((h:ℝ)+1)^2*((N:ℝ)*(N*ε^2))

theorem radial_exists (l : N ≤ 2^h) {f : ℕ → ℝ} (b : ∀ i < N, |f i| ≤ ε) :
    ∃ A : ℕ → ℝ, (∑ k ∈ range N, A k ≤ Rate h N ε) ∧
      ∀ k ∈ range N, 0 ≤ A k ∧ ∀ z, OnRadius (phase N k) z → ‖realPoly N f z‖^2 ≤ A k := by
  obtain ⟨A,c,a⟩ := maximal_exists (ε := ε) le_rfl l (f := fun i => (f i:ℂ))
    (fun i hi => by rw [Complex.norm_real,Real.norm_eq_abs]; exact b i hi)
  refine ⟨A,a,fun k hk => ?_⟩
  have p := (sq_nonneg _).trans (c k hk 0 (Nat.zero_le N))
  refine ⟨p,fun z w => ?_⟩
  obtain ⟨s,x,y,hz⟩ := w
  have u := abel x y (n := N) (ε := √(A k)) (z := phase N k)
    (f := fun i => (f i:ℂ)) (fun i hi => Real.le_sqrt_of_sq_le (c k hk i hi))
  have d : ‖realPoly N f (s*phase N k)‖^2 ≤ A k :=
    (pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq (Real.sq_sqrt p)
  rcases hz with rfl|rfl
  · exact d
  rw [realPoly_conj,Complex.norm_conj]
  exact d

end Disc

end Sketch
end BGT.Gap.Power.Rotations
