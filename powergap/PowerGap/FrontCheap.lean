/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCompress

/-! An arbitrary family of sufficiently accurate short lifts has a cheap fine cover in small dimension. -/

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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [DecidableEq (Rot E)] [DecidableEq (Rot F)]
  {W : Finset (Rot E)} {G : Finset (Rot F)} {C : Finset (F →L[ℝ] F)}

theorem projected_packing (pilot : CoveredProducts p n H c)
    (cover : LongCover G C l η) (num : C.card ≤ 2^c) (dim : finrank ℝ E ≤ n)
    (a : Admits L W G k δ) (d : 0 ≤ δ) (len : q*p*k ≤ l)
    (err : (q:ℝ)*p*δ + η ≤ ((p:ℝ)^100)⁻¹) : Bounded W q H := by
  classical
  intro D sub packed
  apply le_of_lt
  apply pilot D (C.image (compress L)) dim (card_image_le.trans num) packed
  intro X hx
  obtain ⟨M,m,e⟩ := projected cover a d len X (sym_words sub le_rfl hx)
  rw [Nat.cast_mul] at e
  exact ⟨_,mem_image_of_mem _ m,e.trans err⟩

theorem projected_price [Finite I] (pilot : CoveredProducts p n H c)
    (cover : LongCover G C l η) (num : C.card ≤ 2^c) (dim : finrank ℝ E ≤ n)
    (a : Admits L W G k δ) (d : 0 ≤ δ) (len : 8^j*p*k ≤ l)
    (err : (8:ℝ)^j*p*δ + η ≤ ((p:ℝ)^100)⁻¹) (inside : ∀ i ∈ s, B i ∈ W) :
    price s B (2/2^j) ≤ H^j := by
  have b := projected_packing pilot cover num dim a d len (by simpa only [Nat.cast_pow,
    Nat.cast_ofNat] using err)
  apply b.fine (k:=1) (by rw [mul_one])
  intro i hi
  rw [pow_one]
  exact mem_insert_of_mem (mem_union_left _ (inside i hi))

end Front
end BGT.Gap.Power.Rotations
