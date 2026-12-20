/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AngleFilter
public import PowerGap.RealPhases
public import PowerGap.AdMoment

/-! In the cosine eigenbasis, double each eigenvalue to the conjugate pair of phases and compute the column overlaps. -/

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

def doubled (V : Rot E) (p : Labels E) : ℂ :=
  let z := phase (angleValues V p.1)
  if p.2 then z else conj z

theorem doubled_unit (V : Rot E) (p : Labels E) : ‖doubled V p‖ = 1 := by
  simp only [doubled]
  split_ifs <;> simp [phase_unit (angleValues_unit _ _)]

theorem doubled_power (V : Rot E) (k : ℕ) :
    ∑ p, (doubled V p)^k = (2:ℂ)*(realTr (op (V^k)):ℂ) := by
  rw [Fintype.sum_prod_type,realTr_basis (angleBasis V),Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have v := phase_unit (angleValues_unit V i)
  rw [← cos_inner,cosOp_eval (angle_diag V),real_inner_smul_left,real_inner_self_eq_norm_sq,
    (angleBasis V).orthonormal.1 i,one_pow,mul_one]
  simp only [doubled,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,← map_pow,add_bar,
    power_re v]
  rfl

theorem doubled_overlap (V : Rot E) (j k : ℕ) :
    ‖∑ p, (doubled V p)^j * conj ((doubled V p)^k)‖^2 = 4 * adCorrelation V j k := by
  have up (a b : ℕ) (h : a ≤ b) :
      ‖∑ p, (doubled V p)^a * conj ((doubled V p)^b)‖^2 = 4 * adCorrelation V a b := by
    have e (p) : (doubled V p)^a * conj ((doubled V p)^b) = conj ((doubled V p)^(b-a)) := by
      conv_lhs => rhs; rw [← Nat.add_sub_of_le h,pow_add]
      rw [map_mul,← mul_assoc,self (by rw [norm_pow,doubled_unit,one_pow]),one_mul]
    have q : (V^a)⁻¹*V^b = V^(b-a) := by
      rw [inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le h]
    simp_rw [e]
    rw [← map_sum,doubled_power,Complex.norm_conj,norm_mul,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,adCorrelation,q]
    norm_num
  rcases le_total j k with h|h
  · exact up _ _ h
  rw [← Complex.norm_conj,map_sum,ad_flip]
  simp only [map_mul,starRingEnd_self_apply]
  simpa only [mul_comm] using up k j h

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
