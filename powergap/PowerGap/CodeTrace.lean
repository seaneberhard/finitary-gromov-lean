/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpanPrice
public import PowerGap.RowTrace

/-! A rank argument for labelled unit vectors with an auxiliary, possibly asymmetric kernel. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I}

variable [Fintype I] {W : Submodule ℝ (I → ℝ)} {n : ℕ} {a : ℝ}

theorem row_code (p : HasList W n) (K : I → I → ℝ)
    (mem : ∀ i, K i ∈ W) (diag : ∀ i, K i i = 1)
    (pair : ∀ i j, i ≠ j → (K i j)^2 ≤ a) (ha : 0 ≤ a)
    (small : 2*(n:ℝ)*a ≤ 1) : Fintype.card I ≤ 2*n := by
  have row (i : I) : ∑ j, (K i j)^2 ≤ 1 + (Fintype.card I:ℝ)*a := by
    calc
      _ ≤ ∑ j, ((if j = i then 1 else 0) + a) := by
        apply sum_le_sum
        intro j _
        by_cases h : j = i
        · simpa [h,diag] using ha
        · simpa [h] using pair i j (Ne.symm h)
      _ = _ := by simp [sum_add_distrib]
  have h := row_trace W K mem
  simp only [diag,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have e : (Fintype.card I:ℝ)^2 ≤
      n*((Fintype.card I:ℝ)*(1+(Fintype.card I:ℝ)*a)) := by
    refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact_mod_cast p.bound
    · simpa only [sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (s := (univ : Finset I)) (fun i _ => row i)
  have y := mul_le_mul_of_nonneg_left small (sq_nonneg (Fintype.card I:ℝ))
  have z : (Fintype.card I:ℝ) ≤ 2*(n:ℝ) := by
    by_contra! l
    have hpos : 0 < (Fintype.card I:ℝ) := lt_of_le_of_lt (by positivity) l
    nlinarith only [e,y,mul_lt_mul_of_pos_left l hpos]
  exact_mod_cast z

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem sym_row {A : Type} [Fintype A] (b : OrthonormalBasis A ℝ E)
    (v : I → E) (k : ℕ) :
    ∃ V : Submodule ℝ (I → ℝ), HasList V (Fintype.card (Sym A k)) ∧
         ∀ i, (fun j => ⟪v i,v j⟫^k) ∈ V := by
  let f (a : Sym A k) (i : I) := powers b (v i) a
  refine ⟨Submodule.span ℝ (Set.range f),⟨_,inferInstance,f,rfl,le_rfl⟩,fun i => ?_⟩
  have e : (fun j => ⟪v i,v j⟫^k) = ∑ a, f a i • f a := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,powers_dot]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a,rfl⟩)

omit [FiniteDimensional ℝ E] in
theorem polynomial_code {A : Type} [Fintype A] (b : OrthonormalBasis A ℝ E)
    (v : I → E) (unit : ∀ i, ‖v i‖ = 1) (p : HasList W n) (m k : ℕ)
    (K : I → I → ℝ) (mem : ∀ i, K i ∈ W^m) (diag : ∀ i, K i i = 1)
    (pair : ∀ i j, i ≠ j → |⟪v i, v j⟫^k*K i j| ≤ a^k)
    (small : 2*((Fintype.card (Sym A k):ℝ)*(n:ℝ)^m)*(a^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*(Fintype.card (Sym A k)*n^m) := by
  obtain ⟨T,t,ht⟩ := sym_row b v k
  refine row_code (t.mul (p.pow m)) (fun i j => ⟪v i, v j⟫^k*K i j)
    (fun i => Submodule.mul_mem_mul (ht i) (mem i)) ?_ ?_
    (sq_nonneg (a^k)) (by push_cast; exact small)
  · intro i
    rw [diag,real_inner_self_eq_norm_sq,unit,one_pow,one_pow,mul_one]
  · intro i j h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (pair i j h) _

end Sketch
end BGT.Gap.Power.Rotations
