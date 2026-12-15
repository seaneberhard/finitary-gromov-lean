import Vtlean.NonVN.Walk

/-!
# From conditional gains to many word-ball values

Averaging the credit over short prefixes loses at most a factor two.
The endpoint entropy loss, including the rounding correction, is at most 3.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open Info
variable {S : Finset G} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N n : ℕ} {R F ρ V a B : ℝ}

theorem backwards_harmonic (h : n ≤ N) (ha : 0 ≤ a) :
    a * (log ((N:ℝ)+1) - log ((n:ℝ)+1)) ≤
      ∑ i ∈ Finset.range N, if n < N-i then a/(↑(N-i):ℝ) else 0 := by
  let g := fun j : ℕ => if n ≤ j then a/((j:ℝ)+1) else 0
  have he : (Finset.range N).filter (fun j => n ≤ j) = Finset.Ico n N := by
    ext j
    simp [and_comm]
  calc
    _ ≤ a * ∑ j ∈ Finset.Ico n N, (1:ℝ)/(j+1) :=
      mul_le_mul_of_nonneg_left (Vtlean.harmonic_shifted_ge_log_diff n N h) ha
    _ = ∑ j ∈ Finset.range N, g j := by
      rw [Finset.mul_sum,←he,Finset.sum_filter]
      simp [g,div_eq_mul_inv]
    _ = ∑ i ∈ Finset.range N, g (N-1-i) := (Finset.sum_range_reflect _ _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have h1 : n ≤ N-1-i ↔ n < N-i := by omega
      have h2 : ((N-1-i:ℕ):ℝ)+1 = ((N-i:ℕ):ℝ) := by
        rw [←Nat.cast_succ, show (N-1-i).succ = N-i by omega]
      simp only [g,h1,h2]

namespace Marking
variable (h : Marking S)

def creditAt (K : Finset G) (n N : ℕ) (a : ℝ) (i : ℕ) (x : G) : ℝ := by
  classical
  exact if n < N-i ∧ x ∈ K then a/(↑(N-i):ℝ) else 0

omit [Group G] in
theorem credit_mass {K A : Finset G} {q : G → ℝ} (hq : Law A q) (n N i : ℕ) (a : ℝ) :
    ∑ x ∈ A, q x*creditAt K n N a i x =
      (1-outside A q K)*(if n < N-i then a/(↑(N-i):ℝ) else 0) := by
  classical
  have he : (1-outside A q K) = ∑ x ∈ A, (if x ∈ K then q x else 0) := by
    unfold outside
    rw [←hq.mass,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by split <;> simp_all
  rw [he,Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by
    unfold creditAt
    by_cases hx : x ∈ K <;> by_cases hi : n < N-i <;> simp [hx,hi]

include h

/-- Test the conditional mean bound only on short prefixes and only in
the chosen range of remaining times. The tail bound is uniform in time. -/
theorem walk_packing {f : G → E}
    (hn : n ≤ N) (hN : (N:ℝ) ≤ R) (hρ : 0 ≤ ρ) (hρR : ρ/2 ≤ R)
    (hr : F^2*N ≤ ρ^2) (hvol : log ((ball S R).card:ℝ) ≤ V)
    (htail : 2*exp (V-F^2/8) ≤ 1/2) (herror : 2*exp (V-F^2/8)*V ≤ 1)
    (hB : 0 < B) (ha : 0 ≤ a)
    (hc : ∀ i < N, n < N-i → ∀ x ∈ ball S (i:ℝ), x ∈ ball S (ρ/2) →
      Credit (ball S R) S (h.prob (N-i) x) (uniform S)
        (fun t => h.prob (N-(i+1)) (x*t)) f B (a/(↑(N-i):ℝ))) :
    ∃ M : Finset G, M ⊆ ball S (ρ/2) ∧ M.Nonempty ∧
      (∀ z ∈ M, ∀ z' ∈ M, z ≠ z' → B < dist (f z) (f z')) ∧
      a/2 * (log ((N:ℝ)+1)-log ((n:ℝ)+1)) - 3 ≤ log (M.card:ℝ) := by
  classical
  let P := h.process hN
  let K := ball S (ρ/2)
  let gain := creditAt K n N a
  have hK : K ⊆ ball S R := ball_mono hρR
  have hget : P.Gets f B gain := by
    intro i hi x hx
    change Credit (ball S R) S (h.prob (N-i) x) (uniform S)
      (fun t => h.prob (N-(i+1)) (x*t)) f B (creditAt K n N a i x)
    unfold creditAt
    split
    · next he => exact hc i hi he.1 x hx he.2
    · exact .inl le_rfl
  obtain ⟨M,hM,hne,hsep,hm⟩ := P.endpoint_packing hK ⟨1,one_ball _ _⟩ hB hget
  refine ⟨M,hM,hne,hsep,?_⟩
  have hl : a/2 * (log ((N:ℝ)+1)-log ((n:ℝ)+1)) ≤
      ∑ i ∈ Finset.range N, P.avg i (gain i) := by
    apply (backwards_harmonic hn (by positivity : 0 ≤ a/2)).trans
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hout := (h.tail_bound hi'.le hρ hr hvol (ball S (i:ℝ))
      (ball_mono ((Nat.cast_le.mpr hi'.le).trans hN))).trans htail
    change _ ≤ ∑ x ∈ ball S (i:ℝ), h.prob i 1 x * creditAt K n N a i x
    rw [credit_mass (h.walk_law i)]
    split
    · have hhalf : 1/2 ≤ 1-outside (ball S (i:ℝ)) (h.prob i 1) K := by unfold K; linarith
      exact le_trans (le_of_eq (by ring : a/2/(↑(N-i):ℝ) = 1/2*(a/(↑(N-i):ℝ))))
        (mul_le_mul_of_nonneg_right hhalf (by positivity))
    · simp
  have hv : 0 ≤ log ((ball S R).card:ℝ) := log_nonneg (P.root.one_le_card)
  have he := (mul_le_mul (h.tail_bound le_rfl hρ hr hvol _ (Finset.Subset.refl _)) hvol
    hv (by positivity)).trans herror
  have hlog : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold K at hm
  linarith

end Marking

end Vtlean.NonVN
