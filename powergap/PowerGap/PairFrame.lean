/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiveWeighted

/-! Move a fixed common slot into the distinguished factor before acting in another slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

omit [Fintype I] [Fintype D] in
theorem exchange_pair (i : I) (j : {a // a ≠ i}) (a b : D)
    (x y : {a // a ≠ i} → D) :
    exchange {i,j.val} ((splitAt i D).symm (a,x)) ((splitAt i D).symm (b,y)) =
      (splitAt i D).symm (b,exchange {j} x y) := by
  have right (c : D) (z : {a // a ≠ i} → D) (l : {a // a ≠ i}) :
      (splitAt i D).symm (c,z) l.val = z l :=
    congrFun (congrArg Prod.snd ((splitAt i D).apply_symm_apply (c,z))) l
  have left (c : D) (z : {a // a ≠ i} → D) :
      (splitAt i D).symm (c,z) i = c :=
    congrArg Prod.fst ((splitAt i D).apply_symm_apply (c,z))
  apply (splitAt i D).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · change exchange _ _ _ i = b
    rw [exchange,ite_eq_left (mem_insert_self _ _),left]
  funext l
  change exchange _ _ _ l.val = exchange {j} x y l
  have q : l.val = j.val ↔ l = j := Subtype.val_inj
  simp only [exchange,mem_insert,mem_singleton,l.property,false_or,q,right]

set_option maxHeartbeats 800000 in
theorem pair_frame (i : I) (b : OrthonormalBasis D ℝ E) (j : {a // a ≠ i})
    (v : (I → D) → E) (f : Rows (I → D) E) (y : {a // a ≠ i} → D) :
    reframe (splitAt i D) b (block v {i,j.val} f).ofLp y =
      block (reframe (splitAt i D) b v) {j} (WithLp.toLp 2
        (reframe (splitAt i D) b f.ofLp)) y := by
  rw [block_apply]
  simp only [reframe,pack_inner]
  unfold pack
  have u (a : D) : block v {i,j.val} f ((splitAt i D).symm (a,y)) =
        ∑ z : {a // a ≠ i} → D, ∑ b : D,
          ⟪v ((splitAt i D).symm (b,z)),f ((splitAt i D).symm (b,exchange {j} y z))⟫ •
            v ((splitAt i D).symm (a,exchange {j} z y)) := by
    rw [block_apply,← (splitAt i D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
    simp only [exchange_pair]
  simp only [u,sum_tmul,smul_tmul',smul_sum,Finset.sum_smul]
  rw [sum_comm]

end Sketch
end BGT.Gap.Power.Rotations
