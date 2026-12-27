/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveProbeCount

/-! Resampling one coordinate cancels every isolated occurrence without any gain or loss in dimension. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Sample

variable {A B R : Type} {n k J h : ℕ}

def exchange (j : Fin J) (p : (Fin J → A) × A) : (Fin J → A) × A :=
  (fun i => if i = j then p.2 else p.1 i, p.1 j)

theorem exchange_inv (j : Fin J) :
    Function.Involutive (exchange (A := A) j) := by
  rintro ⟨f,x⟩
  apply Prod.ext
  · funext i
    by_cases b : i = j
    · subst i; simp [exchange]
    · simp [exchange,b]
  · simp [exchange]

variable [Fintype A] [Nonempty A] [Ring R]

theorem resample (D : A → R) (mean : ∑ x, D x = 0)
    (T : R →+ ℝ) (w : Fin n → Fin J) (h : Single w) :
    (∑ u : Fin J → A, T (word fun i => D (u (w i)))) = 0 := by
  obtain ⟨p,s⟩ := h
  let g (u : Fin J → A) := T (word fun i => D (u (w i)))
  have vanish (u : Fin J → A) : (∑ x, g (exchange (w p) (u,x)).1) = 0 := by
    let Y (x : A) (i : Fin n) := D ((exchange (w p) (u,x)).1 (w i))
    have zero : ∑ x, Y x p = 0 := by simpa [Y,exchange] using mean
    have same : ∀ i, i ≠ p → ∀ x y, Y x i = Y y i := by
      intro i ne x y
      simp [Y,exchange,s i ne]
    change (∑ x, T (word (Y x))) = _
    rw [← map_sum,cancel Y p zero same,map_zero]
  let e := (exchange_inv (A := A) (w p)).toPerm _
  have q := Equiv.sum_comp e (fun t => g t.1)
  change (∑ t, g (exchange (w p) t).1) = (∑ t : (Fin J → A) × A, g t.1) at q
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at q
  simp only [vanish,sum_const_zero,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at q
  exact (mul_eq_zero.mp q.symm).resolve_left (by positivity)

theorem pick (D : A → R) (mean : ∑ x, D x = 0)
    (T : R →+ ℝ) (J : ℕ) (hp : 0 < h) {C : ℝ} (cp : 0 ≤ C)
    (bound : ∀ f : Fin (2*h) → A, T (word fun i => D (f i)) ≤ C) :
    ∃ u : Fin J → A, T ((∑ i, D (u i))^(2*h)) ≤ (J:ℝ)^h * (h:ℝ)^(2*h) * C := by
  classical
  obtain ⟨s,sz,single⟩ := count_repeated h J hp
  let g (w : Fin (2*h) → Fin J) (u : Fin J → A) := T (word fun i => D (u (w i)))
  have eq : (∑ u : Fin J → A, T ((∑ i, D (u i))^(2*h))) =
      ∑ w ∈ s, ∑ u, g w u := by
    simp only [expand,map_sum]
    rw [Finset.sum_comm]
    symm
    exact sum_subset (subset_univ _) (fun w _ hw => resample D mean T w (single w hw))
  have control : (∑ u : Fin J → A, T ((∑ i, D (u i))^(2*h))) ≤
        ∑ _u : Fin J → A, (J:ℝ)^h * (h:ℝ)^(2*h)*C := by
    rw [eq,Finset.sum_comm]
    refine sum_le_sum fun u _ => ?_
    refine (sum_le_sum (s := s) (fun w _ => bound (fun i => u (w i)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz) cp
  by_contra! f
  exact (not_lt_of_ge control) (sum_lt_sum_of_nonempty univ_nonempty fun u _ => f u)

end Sample
end Growth.Sieve
