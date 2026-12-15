import Vtlean.Finitary.MultiscaleGrowthTransport
import Vtlean.Finitary.MultiscalePotential

/-! # Feeding actual ball states into the checked finite-coordinate potential -/

namespace Vtlean.Finitary

open scoped BigOperators

/-- The manuscript's initial potential factor is the actual finite reciprocal
sum for the chosen time ladder. -/
noncomputable def multiscaleInitialPotentialFactor (n : ℕ) : ℝ :=
  ∑ j : Fin n, 1 / packingRadiusExponent j

theorem multiscaleInitialPotentialFactor_ge_one {n : ℕ} (hn : 0 < n) :
    1 ≤ multiscaleInitialPotentialFactor n := by
  let j : Fin n := ⟨0, hn⟩
  have hterm : (1 : ℝ) / packingRadiusExponent j ≤ multiscaleInitialPotentialFactor n := by
    change 1 / packingRadiusExponent j ≤ ∑ h : Fin n, 1 / packingRadiusExponent h
    exact Finset.single_le_sum
      (fun (h : Fin n) _ => div_nonneg zero_le_one (packingRadiusExponent_bounds h).1.le)
      (Finset.mem_univ j)
  norm_num [j, packingRadiusExponent] at hterm
  linarith

theorem multiscale_initial_potential (d : ℝ) (n : ℕ) :
    (∑ j : Fin n, d / packingRadiusExponent j) = multiscaleInitialPotentialFactor n * d := by
  dsimp only [multiscaleInitialPotentialFactor]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The exact actual-state update decreases the finite inner potential. -/
theorem multiscale_updated_potential_drop (q : ℕ → ℝ) {n i : ℕ} (hi : i < n)
    {θ K B D : ℝ} (hK : 0 < K) (hB : 0 < B) (hθ : 0 ≤ θ)
    (hθmax : θ ≤ 0.00000001) (hD : 0 ≤ D)
    (hP : ∑ j : Fin n, q j ≤ B) (hκ : multiscaleBudget θ K B D < 1) :
    ∑ j : Fin n, multiscaleUpdatedDegree q i (D / (2432 * K))
      (multiscaleBudget θ K B D) j ≤ (∑ j : Fin n, q j) - D / (4864 * K) := by
  have h := multiscale_vector_potential_step
    (fun j : Fin n => q j) (fun j : Fin n => multiscaleUpdatedDegree q i
      (D / (2432 * K)) (multiscaleBudget θ K B D) j) ⟨i, hi⟩
    (c := 1 / 2432) hK hB (by norm_num) hθ (by norm_num at *; linarith) hD hP hκ
    (fun j => by
      dsimp only [multiscaleUpdatedDegree]
      have heq : (j : ℕ) = i ↔ j = (⟨i, hi⟩ : Fin n) :=
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have hdrop : D / (2432 * K) = (1 / 2432 : ℝ) * D / K := by ring
      simp only [heq, hdrop]
      exact le_rfl)
  have heq : (1 / 2432 : ℝ) * D / (2 * K) = D / (4864 * K) := by ring
  simpa only [heq] using h

variable {G : Type*} [Group G] [DecidableEq G]

/-- A finite prefix of actual multiscale ball states supplies terminal
nonnegativity internally. Its exact updates then give all rank, word and
radius budgets through the already proved scalar potential. -/
theorem multiscale_actual_state_control (S : ℕ → Finset G) (R e : ℕ → ℝ)
    (q : ℕ → ℕ → ℝ) {n : ℕ} (j : ℕ → Fin n) (D : ℕ → ℝ)
    {θ K B : ℝ} (hK : 0 < K) (hB : 0 < B) (hθ : 0 ≤ θ)
    (hθmax : θ ≤ 0.00000001) (hP0 : ∑ h : Fin n, q 0 h ≤ B) (t : ℕ)
    (hR : 1 < R t) (hstate : MultiscaleGrowthBounds (S t) (R t) (e t) (q t) n)
    (hD : ∀ i < t, 1 ≤ D i) (hκ : ∀ i < t, multiscaleBudget θ K B (D i) < 1)
    (hupdate : ∀ i < t, ∀ h < n, q (i + 1) h ≤
      multiscaleUpdatedDegree (q i) (j i) (D i / (2432 * K))
        (multiscaleBudget θ K B (D i)) h) :
    (∑ i ∈ Finset.range t, D i ≤ 4864 * K * B) ∧
    (∑ i ∈ Finset.range t, multiscaleBudget θ K B (D i) ≤ 0.01) ∧
    (0.99 ≤ ∏ i ∈ Finset.range t, (1 - multiscaleBudget θ K B (D i))) ∧
    (∏ i ∈ Finset.range t, (1 - multiscaleBudget θ K B (D i)) ≤ 1) ∧
    (t : ℝ) ≤ 4864 * K * B := by
  have hnonneg := (multiscale_growth_degrees_nonneg (S t) hR hstate).2
  have hPn : 0 ≤ ∑ h : Fin n, q t h :=
    Finset.sum_nonneg fun h _ => hnonneg h h.isLt
  have hstep : ∀ i < t, ∀ h : Fin n, q (i + 1) h ≤
      (q i h - if h = j i then (1 / 2432 : ℝ) * D i / K else 0) /
        (1 - multiscaleBudget θ K B (D i)) := by
    intro i hi h
    have h' := hupdate i hi h h.isLt
    dsimp only [multiscaleUpdatedDegree] at h'
    have heq : (h : ℕ) = (j i : ℕ) ↔ h = j i :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simpa only [heq, show D i / (2432 * K) = (1 / 2432 : ℝ) * D i / K by ring] using h'
  have h := multiscale_induction_control (fun (i : ℕ) (h : Fin n) => q i h) j D
    (c := 1 / 2432) hK hB (by norm_num) hθ (by norm_num at *; linarith)
    hP0 t hPn hD hκ hstep
  have heq : 2 * K * B / (1 / 2432 : ℝ) = 4864 * K * B := by ring
  simpa only [heq] using h

end Vtlean.Finitary
