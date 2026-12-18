/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FineMovement

/-! Accumulate the projection product in the same order as the energy drop. The errors add because the old product is a contraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

omit [FiniteDimensional ℝ E] in
theorem turn_triangle {D : E →L[ℝ] E} (c : ‖X‖ ≤ 1)
    (a : ‖D-D*X‖ ≤ ρ) (b : ‖D-D*Y‖ ≤ δ) :
    ‖D-D*(Y*X)‖ ≤ ρ+δ := by
  have e : D-D*(Y*X) = (D-D*X)+(D-D*Y)*X := by
    rw [sub_mul,mul_assoc]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add a ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) c).trans b)))

variable {L : Type} [Finite L] {s : Finset L} {U : L → Rot E} {m j l : ℕ} {z : ℝ}

theorem repeat_cells (ne : s.Nonempty)
    (drop : Drops P A z m)
    (take : ∀ V ∈ A, ∀ u ⊆ s, u.Nonempty →
      ∃ r ⊆ u, r.Nonempty ∧ price u U ρ ≤ 2^l*price r U ρ ∧
        ∀ x ∈ r, ∀ y ∈ r, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*tilted P V‖ ≤ δ)
    (low : j ≤ m) :
    ∃ r ⊆ s, r.Nonempty ∧ price s U ρ ≤ 2^(j*l)*price r U ρ ∧
      ∃ X : E →L[ℝ] E, ‖X‖ ≤ 1 ∧ ‖vec X‖^2*z^j ≤ (finrank ℝ E:ℝ) ∧
        ∀ x ∈ r, ∀ y ∈ r, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*X‖ ≤ j*δ := by
  induction j with
  | zero =>
    refine ⟨s,Subset.rfl,ne,by simp,1,opNorm_le_bound _ zero_le_one (fun x => by simp),
      by rw [vec_id_sq,pow_zero,mul_one],?_⟩
    intros
    simp
  | succ j ih =>
    obtain ⟨u,us,un,uc,X,xp,xm,xe⟩ := ih (by omega)
    obtain ⟨V,hV,y⟩ := drop j low X xp xm
    obtain ⟨r,ru,rn,rc,re⟩ := take V hV u us un
    refine ⟨r,ru.trans us,rn,?_,tilted P V*X,?_,y,?_⟩
    · rw [Nat.succ_mul,pow_add,mul_assoc]
      exact uc.trans (Nat.mul_le_mul_left _ rc)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) xp).trans
        (tilted_bound _ _))
    intro x hx w hw
    rw [Nat.cast_succ,add_mul,one_mul]
    exact turn_triangle xp (xe x (ru hx) w (ru hw)) (re x hx w hw)

end Sketch
end BGT.Gap.Power.Rotations
