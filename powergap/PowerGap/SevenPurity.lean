/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SevenProduct
public import PowerGap.DisjointProduct
public import PowerGap.PaintPurity

/-! Use seven disjoint partial sums to improve the bound on the first sum of purities. -/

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

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

omit [DecidableEq I] in
theorem sector_disjoint (f : I → Fin 7) (a b : Fin 7) (n : a ≠ b) :
    Disjoint (sector f a) (sector f b) := by
  exact disjoint_left.mpr fun _ h g => n
    (((mem_filter.mp h).2).symm.trans (mem_filter.mp g).2)

theorem seven_room {j d n c : ℝ} (q : 0 < d) (r : 0 ≤ n) (jp : 0 ≤ j)
    (flat : d*n ≤ 10) (fit : 10^7*j^7 ≤ d^6*c^7) :
    (j*n)^7*d ≤ c^7 := by
  apply le_of_mul_le_mul_left _ (pow_pos q 6)
  calc
    d^6*((j*n)^7*d) = (d*n)^7*j^7 := by ring
    _ ≤ 10^7*j^7 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 7) (by positivity)
    _ ≤ _ := fit

set_option maxHeartbeats 1000000 in
theorem purity_seven (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (tt : 0 ≤ θ) (extra : 0 ≤ δ)
    (fit : stepSize v^7*(finrank ℝ E:ℝ) ≤ δ^7) :
    ∑ i, purity (splitAt i D) v ≤ 10^20*θ+100*δ := by
  simp_rw [block_purity (single_cooperates _)]
  refine (tested_sum (fun i => block v {i}) _ (rows_small norm)).trans ?_
  let c := ‖∑ i, block v {i}‖
  have p := one_family b cap
  by_contra! hi
  obtain ⟨x,n,e⟩ := p.attain hi (by positivity)
  change 10^20*θ+100*δ < c at hi
  have cp : 0 ≤ c := norm_nonneg (∑ i, block v {i})
  obtain ⟨f,a⟩ := sector_balance p n cp e (by linarith only [hi,extra])
  let l : List (Fin 7) := [1,2,3,4,5,6]
  have up : ‖singlePart v (sector f 0) * (l.map (fun i => singlePart v (sector f i))).prod‖ ≤ δ^7 :=
    (disjoint_product v (sector_disjoint f) 0 l (by decide)).trans fit
  have z := seven_operator (A := fun i => singlePart v (sector f i)) cp n
    (fun i => p.portion (sector f i)) a (0::l) rfl
  rw [List.map_cons,List.prod_cons] at z
  have large : 100*δ < c := by linarith only [hi,tt]
  linarith only [z,up,pow_lt_pow_left₀ large (by positivity) (by decide : (7:ℕ) ≠ 0),
    pow_nonneg extra 7]

end Sketch
end BGT.Gap.Power.Rotations
