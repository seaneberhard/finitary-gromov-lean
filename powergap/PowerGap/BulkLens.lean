/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandDouble
public import PowerGap.BulkSignal
public import PowerGap.BulkEnergy

/-! Sum the nonnegative kernels using traces of powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum

def tracePart (m : ℕ) (V : Rot E) (z : ℂ) : ℝ :=
  ∑ j ∈ range m, realTr (op (V^(j+1))) * (z^(j+1)).re

theorem lens_total (m : ℕ) (V : Rot E) (z : ℂ) :
    ∑ p, Bulk.lens m (doubled V p * z) = 2*dR E + 2*tracePart m V z := by
  unfold Bulk.lens tracePart
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,labels_card,Nat.cast_mul,
    Nat.cast_ofNat,mul_comm (↑(finrank ℝ E):ℝ),← Complex.re_sum,sum_comm,Complex.re_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_pow]
  rw [← sum_mul,doubled_power,← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]

theorem tracePart_real [Nontrivial E] (m : ℕ) (V : Rot E) (z : ℂ) :
    tracePart m V z = dR E * (Disc.signal m V z).re := (Disc.real_signal V z m).symm

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
