/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarBasis

/-! Real, complex and quaternionic lines, treated uniformly using four real spans. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

def fieldLine (J K : E →L[ℝ] E) (x : E) : Submodule ℝ E :=
  (ℝ ∙ x ⊔ ℝ ∙ J x) ⊔ (ℝ ∙ K x ⊔ ℝ ∙ J (K x))

theorem fieldLine_le :
    fieldLine J K x ≤ P ↔ x ∈ P ∧ J x ∈ P ∧ K x ∈ P ∧ J (K x) ∈ P := by
  simp only [fieldLine,sup_le_iff,span_singleton_le_iff_mem,and_assoc]

theorem fieldLine_self (J K : E →L[ℝ] E) (x : E) : x ∈ fieldLine J K x :=
  (fieldLine_le.mp le_rfl).1

theorem fieldLine_map (a : J*op V = op V*J) (b : K*op V = op V*K) (x : E) :
    ∀ y ∈ fieldLine J K x, V y ∈ fieldLine J K (V x) := by
  have j (w : E) : V (J w) = J (V w) := DFunLike.congr_fun a.symm w
  have k (w : E) : V (K w) = K (V w) := DFunLike.congr_fun b.symm w
  change fieldLine J K x ≤ (fieldLine J K (V x)).comap V.toLinearEquiv.toLinearMap
  rw [fieldLine_le]
  change V x ∈ fieldLine J K (V x) ∧ V (J x) ∈ fieldLine J K (V x) ∧ V (K x) ∈ fieldLine J K (V x) ∧ V (J (K x)) ∈ fieldLine J K (V x)
  simp only [j,k]
  exact fieldLine_le.mp le_rfl

variable [FiniteDimensional ℝ E]

theorem add_rank_bound (P Q : Submodule ℝ E) :
    finrank ℝ (P ⊔ Q : Submodule ℝ E) ≤ finrank ℝ P + finrank ℝ Q := by
  have := finrank_sup_add_finrank_inf_eq P Q
  omega

theorem line_rank_le (J K : E →L[ℝ] E) (x : E) :
    finrank ℝ (fieldLine J K x) ≤ 4 := by
  have one (v : E) : finrank ℝ (ℝ ∙ v : Submodule ℝ E) ≤ 1 := by
    by_cases z : v = 0
    · subst v; rw [span_singleton_eq_bot.mpr rfl,finrank_bot]; decide
    exact (finrank_span_singleton z).le
  have two (a b : E) : finrank ℝ (ℝ ∙ a ⊔ ℝ ∙ b : Submodule ℝ E) ≤ 2 :=
    (add_rank_bound _ _).trans (Nat.add_le_add (one a) (one b))
  exact (add_rank_bound _ _).trans (Nat.add_le_add (two _ _) (two _ _))

theorem field_skew (s : ScalarList J K) : adjoint J = -J ∧ adjoint K = -K ∧
    adjoint (J*K) = -(J*K) ∧ K*J = -(J*K) := by
  rcases s with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,a⟩
  · simp
  · simp [j.skew]
  exact ⟨j.skew,k.skew,(j.pair k (by rw [a,neg_neg])).skew,a⟩

theorem field_square (s : ScalarList J K) :
    (∀ w ∈ P, J (J w) ∈ P) ∧ (∀ w ∈ P, K (K w) ∈ P) := by
  have h {L : E →L[ℝ] E} (l : Imaginary L) (w : E) (v : w ∈ P) :
      L (L w) ∈ P := by
    change (L*L) w ∈ P
    rw [l.square]; exact P.neg_mem v
  rcases s with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,_⟩
  · simp
  · exact ⟨h j,fun _ _ => P.zero_mem⟩
  exact ⟨h j,h k⟩

theorem field_stable (s : ScalarList J K) (x : E) :
    (∀ v ∈ fieldLine J K x, J v ∈ fieldLine J K x) ∧
      (∀ v ∈ fieldLine J K x, K v ∈ fieldLine J K x) := by
  let L := fieldLine J K x
  obtain ⟨b,h,j,k⟩ := (fieldLine_le (J := J) (K := K) (x := x) (P := L)).mp le_rfl
  obtain ⟨c,d⟩ := field_square (P := L) s
  have u : L ≤ L.comap J.toLinearMap := fieldLine_le.mpr ⟨h,c x b,k,c (K x) j⟩
  have flip (y : E) : K (J y) = -J (K y) :=
    DFunLike.congr_fun (field_skew s).2.2.2 y
  have v : L ≤ L.comap K.toLinearMap := by
    refine fieldLine_le.mpr ⟨j,?_,d x b,?_⟩
    · change K (J x) ∈ L
      rw [flip]
      exact L.neg_mem k
    change K (J (K x)) ∈ L
    rw [flip]
    exact L.neg_mem (u (d x b))
  exact ⟨fun _ a => u a,fun _ a => v a⟩

end Sketch
end BGT.Gap.Power.Rotations
