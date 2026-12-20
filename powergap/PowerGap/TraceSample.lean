/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FirstMoment
public import PowerGap.WeightedRows

/-! One support point with simultaneous control of the residuals in both orientations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

def coordinateError (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E)
    (m : ℕ) (i : Fin 4) (k : ℕ) : ℝ :=
  loopSum R (adjoint (R i)*X^(m+1)) X (spun Z U) k

def sumErrors (L : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :=
  ∑ m ∈ range (L+1), rowWeight m * ∑ i, ∑ k ∈ range L, (coordinateError R X Z U m i k)^2

theorem sumErrors_nonneg (L : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :
    0 ≤ sumErrors L R X Z U :=
  sum_nonneg fun m _ => mul_nonneg (rowWeight_pos m).le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem atom_witness {f : Rot E → ℝ} (h : law.mean f ≤ ε) :
    ∃ x ∈ law.atoms, f x.2 ≤ ε := by
  have ne : law.atoms.Nonempty := by
    by_contra! e
    have u := law.total
    simp [e] at u
  obtain ⟨x,a,b⟩ := exists_min_image law.atoms (fun y => f y.2) ne
  refine ⟨x,a,le_trans ?_ h⟩
  conv_lhs => rw [← law.mean_const (f x.2)]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (b y hy) (law.pos y hy)

variable [Nontrivial E]

theorem error_expectation (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E)) :
    law.mean (sumErrors L (units4 J K) X Z) ≤
      2*(4*(L*(1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+1)*(dR E)⁻¹))) := by
  have aux (m : ℕ) (i : Fin 4) (k : ℕ) (u : k ∈ range L) :
      law.mean (fun U => (coordinateError (units4 J K) X Z U m i k)^2) ≤
        1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+1)*(dR E)⁻¹ := by
    have l := mem_range.mp u
    have r := mul_small ((adjoint.norm_map _).le.trans (units4_bound s i)) (pow_small x (m+1))
    refine (trace_residual_square (k := k) big dim a s x z r (by omega)).trans ?_
    have h := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have b := dR_nonneg E
    gcongr
    exact_mod_cast l
  unfold sumErrors
  simp_rw [expect_sum,weighted_mean,expect_sum]
  apply rowWeight_bound
  · have := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have := dR_nonneg E
    positivity
  intro m
  refine (sum_le_sum fun i _ =>
    sum_le_sum fun k hk => aux m i k hk).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]

theorem sample_errors (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E)) :
    ∃ u ∈ law.atoms,
      sumErrors L (units4 J K) X Z u.2 + sumErrors L (units4 J K) Z X u.2⁻¹ ≤
        2*(2*(4*(L*(1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+1)*(dR E)⁻¹)))) := by
  apply atom_witness (f := fun U => sumErrors L (units4 J K) X Z U +
    sumErrors L (units4 J K) Z X U⁻¹)
  rw [Law.mean_add,rev,two_mul]
  exact add_le_add (error_expectation big dim a s x z small)
    (error_expectation big dim a s z x small)

end Sketch
end BGT.Gap.Power.Rotations
