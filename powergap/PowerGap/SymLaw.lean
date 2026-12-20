/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MomentLaw

/-! Symmetrization by taking independent samples and multiplying one by the inverse of the other. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : Law E}
  {S : Finset (Rot E)} {q : ℕ}

def diffMark (p : Mark E × Mark E) : Mark E :=
  (p.1.1+p.2.1,p.1.2*p.2.2⁻¹)

variable [DecidableEq (Rot E)]

def diffs (ν : Law E) := (ν.atoms ×ˢ ν.atoms).image diffMark

def diffMass (ν : Law E) (i : Mark E) :=
  ∑ p ∈ ν.atoms ×ˢ ν.atoms, if diffMark p = i then ν.mass p.1 * ν.mass p.2 else 0

theorem diffs_eval (ν : Law E) (f : Rot E → ℝ) :
    ∑ i ∈ diffs ν, diffMass ν i * f i.2 = ν.mean (fun Y => ν.mean (fun X => f (X*Y⁻¹))) := by
  unfold diffMass
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ ν.atoms ×ˢ ν.atoms, ν.mass p.1 * ν.mass p.2 * f (diffMark p).2 := by
      refine sum_congr rfl fun p hp => ?_
      simp only [ite_mul,zero_mul,sum_ite_eq,ite_eq_left (show diffMark p ∈ diffs ν from mem_image_of_mem _ hp)]
    _ = _ := by
      rw [sum_product,sum_comm]
      simp only [Law.mean,smul_eq_mul,mul_sum,diffMark]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def symLaw (ν : Law E) : Law E where
  atoms := diffs ν
  mass := diffMass ν
  pos := fun _ _ => sum_nonneg fun p hp => by
    split
    · exact mul_nonneg (ν.pos _ (mem_product.mp hp).1) (ν.pos _ (mem_product.mp hp).2)
    exact le_rfl
  total := by simpa only [mul_one,Law.mean_const] using diffs_eval ν (fun _ => 1)

theorem sym_eval (ν : Law E) (f : Rot E → ℝ) :
    (symLaw ν).mean f = ν.mean (fun Y => ν.mean (fun X => f (X*Y⁻¹))) :=
  diffs_eval ν f

def Reversible (ν : Law E) := ∀ f : Rot E → ℝ, ν.mean (fun U => f U⁻¹) = ν.mean f

theorem reversible_sym (ν : Law E) : Reversible (symLaw ν) := by
  intro f
  rw [sym_eval,sym_eval]
  simp only [mul_inv_rev,inv_inv,Law.mean,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sym_short (inv : S⁻¹ = S) (short : ν.Short S q) :
    (symLaw ν).Short S (2*q) := by
  intro i hi
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp (show i ∈ diffs ν from hi)
  obtain ⟨a,b⟩ := mem_marks.mp (short (mem_product.mp h).1)
  obtain ⟨c,d⟩ := mem_marks.mp (short (mem_product.mp h).2)
  rw [mem_marks]
  change x.1+y.1 ≤ 2*q ∧ x.2*y.2⁻¹ ∈ S^(x.1+y.1)
  rw [pow_add]
  refine ⟨by rw [two_mul]; exact Nat.add_le_add a c,Finset.mul_mem_mul b ?_⟩
  have w : y.2⁻¹ ∈ (S^y.1)⁻¹ := mem_inv.mpr ⟨y.2,d,rfl⟩
  rwa [← inv_pow,inv] at w

omit [DecidableEq (Rot E)] in
theorem mean_difference (ν : Law E) (f g : Rot E → ℝ) {δ : ℝ}
    (h : ∀ V, |f V-g V| ≤ δ) : |ν.mean f-ν.mean g| ≤ δ := by
  simp only [Law.mean,smul_eq_mul,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun i => ν.mass i*δ) ?_).trans_eq ?_
  · intro i hi
    rw [abs_mul,abs_of_nonneg (ν.pos i hi)]
    exact mul_le_mul_of_nonneg_left (h _) (ν.pos _ hi)
  rw [← sum_mul,ν.total,one_mul]

set_option exponentiation.threshold 25000000

theorem MomentLaw.sym {t : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
    (a : MomentLaw ν t Q J K) : MomentLaw (symLaw ν) t Q J K := by
  intro V v I _ ord z w n m
  rw [sym_eval,sym_eval]
  refine mean_difference _ _ _ fun Y => ?_
  simp only [← mul_assoc]
  exact a V v ord (fun i => (Y⁻¹ : Rot E) (z i)) w
    (fun i => by rw [LinearIsometryEquiv.norm_map]; exact n i) m

theorem relatives_inv {A : Type} (s : Finset A) (U : A → Rot E) :
    (relatives s U)⁻¹ = relatives s U := by
  have good (V) (h : V ∈ relatives s U) : V⁻¹ ∈ relatives s U := by
    obtain ⟨x,hx,y,hy,rfl⟩ := unpack h
    rw [mul_inv_rev,inv_inv]
    exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩
  refine Subset.antisymm ?_ ?_
  · intro V h
    obtain ⟨W,hW,rfl⟩ := mem_inv.mp h
    exact good _ hW
  exact fun V h => mem_inv.mpr ⟨V⁻¹,good _ h,inv_inv _⟩

end Sketch
end BGT.Gap.Power.Rotations
