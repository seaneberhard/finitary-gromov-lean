/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Signs

/-! Real, complex and quaternionic forms of the approximate scalar lemma. The alternatives are explicit improvements of the list of imaginary units. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap Submodule

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I} {A : I → Rot E} {r : ℕ}
  {J K Y Z : E →L[ℝ] E} {τ ε g δ : ℝ}

structure ScalarTest (s : Finset I) (A : I → Rot E) (r : ℕ) (τ ε g δ : ℝ) : Prop where
  hard : Rigid s (fun i => op (A i)) r τ
  rp : 0 < r
  room : r ≤ finrank ℝ E
  ep : 0 ≤ ε
  gp : 0 < g
  small : g ≤ 1
  fit : cutError (finrank ℝ E) g ε ≤ τ
  sq : (finrank ℝ E : ℝ) * g ≤ δ
  root : √((finrank ℝ E : ℝ)*g) ≤ δ

def Fits (Y J K : E →L[ℝ] E) (r : ℕ) (δ : ℝ) :=
  ∃ a b c d : ℝ,
    RankError (Y - (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K))) (8*r) (4*δ)

theorem RankError.sum_sub {X W : E →L[ℝ] E} {j : ℕ} {σ : ℝ}
    (h : RankError (Y-X) r δ) (k : RankError (Z-W) j σ) :
    RankError (Y+Z-(X+W)) (r+j) (δ+σ) := by
  rw [add_sub_add_comm]
  exact h.add k

theorem ScalarTest.dp (h : ScalarTest s A r τ ε g δ) : 0 ≤ δ :=
  (Real.sqrt_nonneg _).trans h.root

theorem ScalarTest.symmetric (h : ScalarTest s A r τ ε g δ)
    (y : Controlled s A Y ε) (symm : Y.toLinearMap.IsSymmetric) :
    ∃ a : ℝ, RankError (Y - a • 1) (2*r) δ := by
  have gp := h.gp
  have step : (finrank ℝ E : ℝ)^2 * (g⁻¹*ε) ≤ τ :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [h.ep] : ε ≤ 2*ε) (by positivity)) (by positivity)) h.fit
  obtain ⟨c,P,_,dim,_,res⟩ := h.hard.median h.rp h.room symm y.fixed gp step
  exact ⟨c,rankError_proj dim.le (res.trans h.sq)⟩

theorem ScalarTest.imaginary (h : ScalarTest s A r τ ε g δ) (j : Imaginary J)
    (c : Central s A J) (y : SkewPart s A Y ε) (comm : Y*J = J*Y) :
    ∃ a : ℝ, RankError (Y - a • J) (2*r) δ := by
  have symm : (Y*J).toLinearMap.IsSymmetric := by
    apply isSelfAdjoint_iff_isSymmetric.mp
    rw [IsSelfAdjoint,star_eq_adjoint,transpose_mul,j.skew,y.skew,neg_mul_neg,comm]
  obtain ⟨a,z⟩ := h.symmetric (y.toControlled.right c j.norm) symm
  refine ⟨-a,?_⟩
  have e := (z.right j.norm).neg
  rw [sub_mul,mul_assoc,j.square,mul_neg_one,smul_mul_assoc,one_mul,neg_sub] at e
  rw [neg_smul,sub_neg_eq_add,add_comm]
  simpa only [sub_neg_eq_add] using e

theorem ScalarTest.last (h : ScalarTest s A r τ ε g δ) (y : SkewPart s A Y ε) :
    RankError Y (2*r) δ ∨
      ∃ P Z, Extension s A r g ε P Z ∧
        ∀ J : E →L[ℝ] E, Y*J = -(J*Y) →
          P.starProjection*J = J*P.starProjection ∧ Z*J = -(J*Z) := by
  exact (h.hard.skew h.gp h.small h.fit y.skew y.bound y.fixed).imp_left
    fun t => t.relax (by omega) h.root

end BGT.Gap.Power.Rotations
