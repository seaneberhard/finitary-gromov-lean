/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotTest

/-! Average over the value of a slot by swapping it with an independent coordinate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

omit [Fintype I] [Fintype D] in
def exchangeEntry (j : I) (D : Type) : (I → D) × D ≃ (I → D) × D where
  toFun p := (Function.update p.1 j p.2,p.1 j)
  invFun p := (Function.update p.1 j p.2,p.1 j)
  left_inv p := by simp
  right_inv p := by simp

theorem updating_sum (j : I) (f : (I → D) → ℝ) :
    ∑ x, ∑ a, f (Function.update x j a) = (Fintype.card D:ℝ) * ∑ x, f x := by
  have h := (exchangeEntry j D).sum_comp (fun p => f p.1)
  simpa only [Fintype.sum_prod_type,exchangeEntry,Equiv.coe_fn_mk,sum_const,
    card_univ,nsmul_eq_mul,← mul_sum] using h

def tailEntry (j : I) (X : Tail j D) (x : I → D) :=
  ⟪X,tails j D (splitAt j D x).2⟫

theorem tail_update (j : I) (X : Tail j D) (x : I → D) (a : D) :
    tailEntry j X (Function.update x j a) = tailEntry j X x := by
  have h : (splitAt j D (Function.update x j a)).2 = (splitAt j D x).2 := by
    funext l
    exact Function.update_of_ne l.prop a x
  rw [tailEntry,tailEntry,h]

def tailColumn (k : I) (X : Tail j D) (x : I → D) :=
  ∑ a, tailEntry j X (Function.update x k a) • b a

omit [FiniteDimensional ℝ E] in
theorem fiber_tail_energy (k : I) (X : Tail j D) :
    ∑ x, ‖tailColumn b k X x‖^2 = (Fintype.card D:ℝ)^2 * ‖X‖^2 := by
  have e (x : I → D) (u : D) :
      ⟪tailColumn b k X x,b u⟫ = tailEntry j X (Function.update x k u) := by
    simp only [tailColumn,sum_inner,real_inner_smul_left]
    rw [sum_eq_single_of_mem u (mem_univ u)]
    · rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,mul_one]
    intro v _ h
    rw [b.orthonormal.2 h,mul_zero]
  simp_rw [← parse_sq b (tailColumn b k X _),e]
  rw [updating_sum k (fun x => tailEntry j X x ^ 2)]
  unfold tailEntry
  rw [tail_duplication j X,sq (Fintype.card D:ℝ),mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations
