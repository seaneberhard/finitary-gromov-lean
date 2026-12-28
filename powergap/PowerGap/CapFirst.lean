/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapAfter

/-! Rebasing the separated model and suppressing its fixed part. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

open scoped Classical
variable {P J y : ℕ} [FiniteDimensional ℝ E]
    {u : Model E} {d f : Finset u.idx}

variable {Base β γ : ℕ}

omit [FiniteDimensional ℝ E] in
theorem first_fixed [Finite I]
    (ne : s.Nonempty) (many : 2^(Base*t^4+β) ≤ s.card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 300 < ud (B i) (B j))
    (sub : ∀ i ∈ s, B i ∈ u.act.range)
    (stable : ∀ j ∈ f, FixedOn s (fun i => u.readAt j (B i)))
    (shift : MoveAt (relatives s B) u.readAt (P^4) t k (invPower n 300) β)
    (pp : 1 ≤ P) (tp : 0 < t) :
    ∃ T ⊆ nearby u.readAt f (relatives s B) (firstLength t) (((2:ℝ)^k)⁻¹),
      UDSeparated T (invPower n 300) ∧ 2^Base ≤ T.card := by
  classical
  obtain ⟨i,ih⟩ := ne
  let Z (j : I) := (B i)⁻¹*B j
  let S := s.image Z
  have id (j l : I) (jh : j ∈ s) (lh : l ∈ s) (diff : j ≠ l) :
      invPower n 300 < ud (Z j) (Z l) := by
    unfold Z
    rw [ud.left]
    exact sep j jh l lh diff
  have dist : UDSeparated S (invPower n 300) := by
    intro X x Y y diff
    obtain ⟨j,hj,rfl⟩ := mem_image.mp x
    obtain ⟨l,hl,rfl⟩ := mem_image.mp y
    exact id j l hj hl (fun e => diff (congrArg Z e))
  have num : S.card = s.card := by
    apply card_image_iff.mpr
    intro j hj l hl e
    by_contra diff
    have w := id j l hj hl diff
    rw [e] at w
    unfold ud at w
    rw [sub_self,norm_zero] at w
    have p : 0 ≤ invPower n 300 := by unfold invPower power; positivity
    exact (not_lt_of_ge p) w
  have inside : S ⊆ (relatives s B)^1 := by
    rw [pow_one]
    intro X x
    obtain ⟨j,hj,rfl⟩ := mem_image.mp x
    exact rel_pair ih hj
  have fits : Cluster u.readAt f S (1/2000+1/2000) := by
    intro i' hi X x Y y
    obtain ⟨j,hj,rfl⟩ := mem_image.mp x
    obtain ⟨l,hl,rfl⟩ := mem_image.mp y
    unfold Z
    rw [u.actions.mul i' (u.act.range.inv_mem (sub _ ih)) (sub _ hj),
      u.actions.mul i' (u.act.range.inv_mem (sub _ ih)) (sub _ hl),ud.left]
    exact (stable _ hi _ hj _ hl).trans (by norm_num)
  obtain ⟨T,d,dt,cost⟩ := shift (Nat.one_le_pow 4 P pp)
    (show S.Nonempty from (show s.Nonempty from ⟨i,ih⟩).image Z) inside dist fits
  rw [num] at cost
  have bnd := many.trans cost
  rw [pow_add,pow_mul (2:ℕ) Base] at bnd
  exact ⟨T,d,dt,(Nat.pow_le_pow_iff_left (by positivity : t^4 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right bnd (by positivity))⟩

end Front
end BGT.Gap.Power.Rotations
