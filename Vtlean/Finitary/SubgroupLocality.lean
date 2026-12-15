import Vtlean.Finitary.PointwiseCommutator
import Vtlean.Finitary.WordBallTransport

/-! # Local coefficient variation along short subgroup words -/

open scoped Pointwise commutatorElement

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- Telescope left-generator differences while keeping every intermediate translate
inside the prescribed ambient ball. -/
theorem local_left_word_difference (S T : Finset G) (f : G → ℝ)
    {q N r M : ℕ} (hT : T ⊆ wordBall S q) (hroom : q * N + r ≤ M)
    {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ t ∈ T, ∀ x ∈ wordBall S M, |f (t * x) - f x| ≤ C) :
    ∀ n ≤ N, ∀ h ∈ wordBall T n, ∀ y ∈ wordBall S r,
      |f (h * y) - f y| ≤ (n : ℝ) * C := by
  intro n
  induction n with
  | zero =>
      intro _ h hh y _
      have : h = 1 := by simpa using hh
      simp [this]
  | succ n ih =>
      intro hn h hh y hy
      obtain ⟨t, ht, z, hz, rfl⟩ := Finset.mem_mul.mp
        (show h ∈ insert 1 T * wordBall T n by simpa [wordBall, pow_succ'] using hh)
      have hzy : z * y ∈ wordBall S M := by
        have h := wordBall_mul_mem S (wordBall_subset_scaled hT n hz) hy
        exact wordBall_mono S ((Nat.add_le_add_right (Nat.mul_le_mul_left q (by omega)) r).trans hroom) h
      have hlocal : |f (t * (z * y)) - f (z * y)| ≤ C := by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simpa using hC
        · exact hstep t ht _ hzy
      have hi := ih (by omega) z hz y hy
      have htriangle := abs_sub_le (f (t * (z * y))) (f (z * y)) (f y)
      rw [mul_assoc]
      push_cast
      linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Contracted commutator witnesses give locality for the whole short subgroup ball. -/
theorem coefficient_subgroup_locality (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S T : Finset G) (hS : S.Nonempty)
    (hsymS : ∀ s ∈ S, s⁻¹ ∈ S) (hsymT : ∀ t ∈ T, t⁻¹ ∈ T)
    (hgradient : ∀ (v : E) (x : G), (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x) ^ 2 ≤ ‖v‖ ^ 2)
    {q N r M : ℕ} (hT : T ⊆ wordBall S q) (hroom : q * N + r ≤ M) (hqM : q ≤ M)
    {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hqδ : (q : ℝ) * δ ≤ τ)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hwitness : ∀ t ∈ T, ∃ a ∈ wordBall S q, ∃ b ∈ wordBall S q, ∃ g ∈ wordBall S q,
      t = g * ⁅a, b⁆ * g⁻¹ ∧ representationDisplacement ρ U a ≤ τ ∧ representationDisplacement ρ U b ≤ τ)
    (u : U) (hu : ‖(u : E)‖ = 1) {h y : G} (hh : h ∈ wordBall T N) (hy : y ∈ wordBall S r) :
    |coefficientMap ρ k (u : E) (h * y) - coefficientMap ρ k (u : E) y| ≤
      54 * (N : ℝ) * (M : ℝ) * Real.sqrt S.card * τ := by
  have hstep : ∀ t ∈ T, ∀ x ∈ wordBall S M,
      |coefficientMap ρ k (u : E) (t * x) - coefficientMap ρ k (u : E) x| ≤
        54 * (M : ℝ) * Real.sqrt S.card * τ := by
    intro t ht x hx
    obtain ⟨a, ha, b, hb, g, hg, heq, haτ, hbτ⟩ := hwitness t⁻¹ (hsymT t ht)
    have hgδ := representation_leakage_wordBall_le ρ U S hδ hleak (wordBall_inv_mem S hsymS hg)
    change ‖projectionLeakage U (orthogonalOperator (ρ g⁻¹))‖ ≤ (q : ℝ) * δ at hgδ
    have h := coefficient_commutator_pointwise_of_small_entries ρ k U S hS hsymS hgradient u hu
      (wordBall_mono S hqM ha) (wordBall_mono S hqM hb) (wordBall_mono S hqM hg) hx
      haτ hbτ (hgδ.trans hqδ)
    rwa [← heq, inv_inv] at h
  have h := local_left_word_difference S T (coefficientMap ρ k (u : E)) hT hroom
    (by positivity) hstep N le_rfl h hh y hy
  nlinarith only [h]

end Vtlean.Finitary
