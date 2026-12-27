/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DimensionTransfer
public import PowerGap.OrbitExclusion

/-! The preceding packing bound supplies the first product estimate used on the smaller subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Rotations Rotations.Sketch

theorem exclude_ready (t : ℕ) : ¬ ReadyBlock t := fun b =>
  no_design t (design_block b)

set_option exponentiation.threshold 25000000

theorem adjusted_pack : PackingRange divisorBase :=
  pack_ready le_rfl (fun u _ => exclude_ready u)

/-- Lower starting parameter for the preceding dimension reduction. -/
def priorParam : ℕ := divisorBase

theorem priorParam_large : 6000001 ≤ priorParam :=
  divisorBase_start

theorem prior_packing (t : ℕ) (ht : priorParam ≤ t) :
    RotationPacking (2^(t^1506600)) (t^3000000) (2^(t^(3000000+1506600))) :=
  adjusted_pack.rotation divisorBase_three ht

/-- The adjusted estimate admits arbitrary centers and a larger cardinality scale. -/
theorem covered_products_exact {t u : ℕ} (ht : priorParam ≤ t) (tu : t ≤ u) :
    CoveredProducts (2^(t^1506598)) (t^3000000) (2^(u^4506600)) (u^4506604) :=
  fun {_} _ _ _ _ W B => adjusted_pack t ht u tu W B


end BGT.Gap.Power
