/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceExpand

/-! The two real residuals equal the real and imaginary parts of a convolution of scalar moments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

abbrev MomentGrid := ℕ → ℕ → ℂ

def momentsOf (J X Y : E →L[ℝ] E) : MomentGrid :=
  fun m k => ctau J (X^m * (X*Y)^k)

def convolutionTerm (A B : MomentGrid) (m i j : ℕ) : ℂ :=
  A 0 i * A m (j+1) - B 1 i * A (m+1) j

def loopDefect (A B : MomentGrid) (m k : ℕ) : ℂ :=
  ∑ i ∈ range (k+1), convolutionTerm A B m i (k-i)

def Meets (L : ℕ) (ε : ℝ) (A B : MomentGrid) : Prop :=
  ∀ m ≤ L, ∑ k ∈ range L, ‖loopDefect A B m k‖ ≤ ε*2^m

theorem loop_coordinate (s : ScalarList J K) (x : Commute J X) (y : Commute J Y)
    (m i j : ℕ) :
    (⟨∑ r, loopTerm (units4 J K r) (X^(m+1)) X Y i j,
      ∑ r, loopTerm (units4 J K r) (adjoint J*X^(m+1)) X Y i j⟩ : ℂ) =
      convolutionTerm (momentsOf J X Y) (momentsOf J Y X) m i j := by
  have a := pair_expand s ((y.mul_right x).pow_right i).eq (x.pow_right (m+1)).eq
    (altWord X Y j)
  have c : Commute J (altWord X Y i) := y.mul_right ((x.mul_right y).pow_right i)
  have v := pair_expand s c.eq (x.pow_right (m+1)).eq ((X*Y)^j)
  have e : X^(m+1)*altWord X Y j = X^m*(X*Y)^(j+1) := by
    rw [pow_succ X,mul_assoc,alt_power]
  rw [e,ctau_swap s x] at a
  rw [ctau_alt s y] at v
  simp only [convolutionTerm,momentsOf,pow_zero,one_mul,pow_one,← a,← v]
  apply Complex.ext <;> simp only [loopTerm,tracePair,sum_sub_distrib,Complex.sub_re,
    Complex.sub_im]

theorem loop_equation (s : ScalarList J K) (x : Commute J X) (y : Commute J Y) (m k : ℕ) :
    (⟨loopSum (units4 J K) (X^(m+1)) X Y k,
      loopSum (units4 J K) (adjoint J*X^(m+1)) X Y k⟩ : ℂ) =
      loopDefect (momentsOf J X Y) (momentsOf J Y X) m k := by
  unfold loopDefect
  simp_rw [← loop_coordinate s x y]
  apply Complex.ext <;> simp only [Complex.re_sum,Complex.im_sum,loopSum]

theorem GoodTrace.meets {ε : ℝ} (v : GoodTrace L ε (units4 J K) X Z U)
    (h : ScalarList J K) (x : Commute J X) (y : Commute J (spun Z U)) :
    Meets L (2*ε) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) := by
  intro m a
  rw [two_mul,add_mul]
  refine le_trans ?_ (add_le_add (v m a 0) (v m a 1))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [← loop_equation h x y]
  simp only [coordinateError,units4,Matrix.cons_val_zero,Matrix.cons_val_one,adj_id,one_mul]
  exact Complex.norm_le_abs_re_add_abs_im _

end Sketch
end BGT.Gap.Power.Rotations
