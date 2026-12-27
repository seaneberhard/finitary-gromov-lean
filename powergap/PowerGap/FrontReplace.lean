/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRebased

/-! The cost of discarding an almost invariant summand can be paid by a smaller packing theorem instead of a square. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ F] [Finite I] [DecidableEq (Rot F)]
  {G : Finset (Rot F)} {C : Finset (F →L[ℝ] F)}

theorem corner_price (pilot : CoveredProducts p n H c)
    (cover : LongCover G C l η) (num : C.card ≤ 2^c)
    (mem : ∀ i ∈ s, A i ∈ (symmetric G)^k) (ne : s.Nonempty)
    (a : Tracks s A B L R δ) (dim : finrank ℝ F ≤ finrank ℝ E + n)
    (d : 0 ≤ δ) (tiny : 2*δ < 1)
    (len : 8^j*p*(2*k) ≤ l) (err : (8:ℝ)^j*p*(4*δ) + η ≤ ((p:ℝ)^100)⁻¹)
    (sp : 0 ≤ σ) (fit : σ + 10*δ + 2/2^j ≤ ρ) :
    price s A ρ ≤ H^j * price s B σ := by
  classical
  obtain ⟨b,hb⟩ := ne
  obtain ⟨T,w⟩ := complement a d tiny hb
  have sm : finrank ℝ L.toLinearMap.rangeᗮ ≤ n := by
    have rank := LinearMap.finrank_range_of_inj (f:=L.toLinearMap) L.injective
    have := L.toLinearMap.range.finrank_add_finrank_orthogonal
    omega
  have cheap := projected_price (B:=T) (s:=s) pilot cover num sm
    (rebased hb mem w) (by positivity) len err (fun i hi => mem_image_of_mem T hi)
  obtain ⟨u,sub,_,keep,bound⟩ := select_data ⟨b,hb⟩ (by positivity) cheap (fun i => op (A i)) ρ
  refine keep.trans (Nat.mul_le_mul_left _ ?_)
  obtain ⟨g,m,c⟩ := realization s (fun i => op (B i)) σ
  refine cells.bound ⟨g,(card_le_card (image_subset_image sub)).trans m,?_⟩
  intro i hi z hz ne eq
  exact a.with_columns (sub hi) (sub hz) sp d (by positivity : 0 ≤ 2/2^j+2*(4*δ))
    (by linarith only [fit]) (c _ (sub hi) _ (sub hz) ne eq)
    (follow_columns w (by positivity) (sub hi) (sub hz) (by positivity) (bound _ hi _ hz))

end Front
end BGT.Gap.Power.Rotations
