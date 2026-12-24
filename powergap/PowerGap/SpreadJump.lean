/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadRecord
public import PowerGap.SpreadRise
public import PowerGap.StairAmplify

/-! Amplifying separation again after marking the compression. The new law is independent of the pair and the separation scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000


variable [FiniteDimensional ℝ E] {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
  {i h : ℕ} {big : 6000001 ≤ t}

theorem spread_jump {x y : ℕ} (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (one : 1 ∈ H) (sym : H⁻¹ = H) (inside : ∀ j ∈ law.atoms, j.2 ∈ H)
    (inc : S ⊆ H) (diff : relatives S id ⊆ H)
    (sep : Apart S (invPower t x)) (many : 2^(finrank ℝ E*t^1512389) < S.card)
    (small : 800 ≤ x) (large : x ≤ 570000) (eq : y = max 800 (x-(x-12)/3)) :
    ∃ A ⊆ H^(coarseBlock t (2^(t^4))), Apart A (invPower t y) ∧
      2^(finrank ℝ E*t^1512374) < A.card := by
  let := Ready.nontrivial p
  have inv (j) (hj : j ∈ law.atoms) : j.2⁻¹ ∈ H := by
    have e : j.2⁻¹ ∈ H⁻¹ := mem_inv.mpr ⟨_,inside j hj,rfl⟩
    rwa [sym] at e
  let l := 2^(t^4)
  obtain ⟨ν,z,u⟩ := ready_spreading p d one inv
  have short (j) (hj : j ∈ ν.atoms) : j.2 ∈ H^(2*l) := by
    obtain ⟨w,v⟩ := mem_marks.mp (z hj)
    apply pow_subset_pow_right one _ v
    unfold l
    omega
  obtain ⟨A,sub,bound,c⟩ := spread_fibre p d many
  have m : relatives A id ⊆ H := by
    intro U hU
    obtain ⟨⟨v,w⟩,h,rfl⟩ := mem_image.mp hU
    obtain ⟨a,b⟩ := mem_product.mp h
    exact diff (mem_image.mpr ⟨(v,w),mem_product.mpr ⟨sub a,sub b⟩,rfl⟩)
  have rise : ∀ X ∈ relatives A id, ∀ r, ‖vector X‖^2+4*(tower t 3)⁻¹ ≤ r → StepMix ν r X := by
    intro U hU
    obtain ⟨⟨v,w⟩,h,rfl⟩ := mem_image.mp hU
    obtain ⟨a,b⟩ := mem_product.mp h
    exact u _ (inc (sub a)) _ (inc (sub b)) (c _ a _ b)
  have far : Separated id A (invPower t x) :=
    fun _ a _ b => sep _ (sub a) _ (sub b)
  exact amplify_on (invPower_pos big y) (invPower_pos big x)
    (scale_span big (by omega) (by omega)) one sym ((by omega : 1 ≤ 2*l+1).trans (block_short big l))
    m short (fun _ lo hi => spread_rise (d := x-y) big (by omega) (by omega) rfl (by omega)
      lo hi rise (by omega)) Subset.rfl far
    ((pack_cost big finrank_pos (by decide : 1512374+5 ≤ 1512388)).trans_lt bound)

theorem spread_finish {x y : ℕ} (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (one : 1 ∈ H) (sym : H⁻¹ = H) (inside : ∀ j ∈ law.atoms, j.2 ∈ H)
    (inc : S ⊆ H) (diff : relatives S id ⊆ H)
    (sep : Apart S (invPower t x)) (many : 2^(finrank ℝ E*t^1512389) < S.card)
    (small : 800 ≤ x) (large : x ≤ 570000) (eq : y = max 800 (x-(x-12)/3))
    (mix : Mixes law (invPower t (y+y/37+10))) :
    ∃ f ⊆ H^(stairLength t (2^(t^4)) 33), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^1512209) < f.card := by
  let := Ready.nontrivial p
  obtain ⟨a,sa,fa,ca⟩ := spread_jump p d one sym inside inc diff sep many small large eq
  let m := coarseBlock t (2^(t^4))
  have lm : 1 ≤ m := (by omega : 1 ≤ 2*2^(t^4)+1).trans (block_short big _)
  let A := H^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    have g : z.2 ∈ H^1 := by simpa using inside z hz
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one (by omega : 1 ≤ m+m) g) ha
  have sep₂ : Separated id a (invPower t y) := fa
  obtain ⟨f,sf,af,cf⟩ := stair_amplify (d := y/37) (j := 32) (k := 1512209) big
    (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
    finrank_pos ha ia (relatives_block sym sa) v mix Subset.rfl sep₂ ca
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (stair_length big _ 32)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
