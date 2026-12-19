/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WalshGram
public import PowerGap.ProbeRows

/-! Split a repeated row into its sampled part and a combination of the exceptional directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
open TensorProduct

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : Finset D} {f : D → L → Bool} {V : Rot E} {δ : ℝ}

omit [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L] in
theorem common_tag (h : GoodTag q f) : ∃ z, ∀ x ∈ q, f x = z := by
  rcases q.eq_empty_or_nonempty with e|⟨y,g⟩
  · exact ⟨fun _ => false,by simp [e]⟩
  exact ⟨f y,fun x s => (h x y).mpr (.inr ⟨s,g⟩)⟩

def goodProbe (b : OrthonormalBasis D ℝ E) (q : Finset D) (u : Table M D) (m : M) :=
  (Fintype.card D : ℝ)⁻¹ • ∑ x ∈ q, signAt u (m,x) • b x

omit [FiniteDimensional ℝ E] [Fintype M] [DecidableEq D] in
theorem good_probe_norm [Nonempty D] (b : OrthonormalBasis D ℝ E) (q : Finset D)
    (u : Table M D) (m : M) : ‖goodProbe b q u m‖ ≤ 1 := by
  rw [goodProbe,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_one]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_smul,sign_norm,b.orthonormal.norm_eq_one,one_mul,sum_const,nsmul_eq_mul,mul_one]
    using (Nat.cast_le.mpr (card_le_univ q) : (q.card:ℝ) ≤ Fintype.card D)

omit [FiniteDimensional ℝ E] [Fintype M] [DecidableEq L] in
theorem probe_split (b : OrthonormalBasis D ℝ E) (u : Table M D)
    {z : L → Bool} (h : ∀ x ∈ q, f x = z) (m : M) (w : L → Bool) :
    probe b (tagged f u) (m,w) = walsh z w • goodProbe b q u m +
      (Fintype.card D : ℝ)⁻¹ • ∑ x ∈ qᶜ, signAt (tagged f u) ((m,w),x) • b x := by
  unfold probe signedRow
  rw [← sum_add_sum_compl q,smul_add,goodProbe,smul_comm (walsh z w)]
  congr 2
  rw [smul_sum]
  apply sum_congr rfl
  intro x hx
  rw [tagged_sign,h x hx,smul_comm,smul_smul]

end Sketch
end BGT.Gap.Power.Rotations
