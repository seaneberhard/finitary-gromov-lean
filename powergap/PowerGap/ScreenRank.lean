/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrderScreen
public import PowerGap.FilterCard

/-! Multiply the Gram powers by the real detector. A factor two in its bound is absorbed by a slightly tighter ordinary correlation threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}
variable [Nontrivial E] {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H Q N t m k M : ℕ} {a ε θ u : ℝ} {D : Finset (Rot E)}

theorem Screen.rank [Fintype I] (w : Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K) (b : Early D J ε θ) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (f : I → Rot E) (safe : ∀ i j, EarlyOrbit D J H Q ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (v : I → F) (unit : ∀ i, ‖v i‖ = 1)
    (deg : orderDegree N t Q m ≤ M) (kp : 0 < k) (decay : a^N ≤ u^k)
    (pair : ∀ i j, i ≠ j → 2*|⟪v i,v j⟫| ≤ u ∨ Resonance J Q ((f i)⁻¹*f j))
    (small : 2*(filterRank (finrank ℝ E) (finrank ℝ F) k M:ℝ)*(u^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*filterRank (finrank ℝ E) (finrank ℝ F) k M := by
  obtain ⟨W,p,one,rows⟩ := coordinate_space f (stdOrthonormalBasis ℝ E)
  rw [Fintype.card_fin] at p
  obtain ⟨T,mem,diag,bound,hit⟩ := w.matrix s b en tiny f safe thin one rows
  have corr (i j : I) (ne : i ≠ j) : |⟪v i,v j⟫^k*T i j| ≤ u^k := by
    rw [abs_mul,abs_pow]
    rcases pair i j ne with e|e
    · have cap : |T i j| ≤ 2^k := (bound i j).trans
        (le_self_pow₀ (by norm_num) kp.ne')
      refine (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ |⟪v i,v j⟫|^k)).trans ?_
      rw [mul_comm,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) e _
    have l : |⟪v i,v j⟫| ≤ 1 := by simpa [unit] using abs_real_inner_le_norm (v i) (v j)
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) l)).trans
      ((hit i j ne e).trans decay)
  have g := polynomial_code (a := u) (stdOrthonormalBasis ℝ F) v unit p M k T
    (fun i => row_power_mono one deg (mem i)) diag corr
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at g
  exact g (by simpa only [filterRank,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using small)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
