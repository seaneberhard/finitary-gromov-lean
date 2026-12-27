/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontStart

/-! Applying the first displacement reduction on the original surviving labels. -/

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

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

variable {P J : ℕ} [FiniteDimensional ℝ E] [Nontrivial E]
    {u : Model E} {d f : Finset u.idx}

theorem Grid.forbid [Finite I] (a : Grid t n k b P J q p v D R z w r η ε)
    (dim : finrank ℝ E ≤ n) (dur : 2^(t^8) ≤ P)
    (ne : s.Nonempty) (many : 2^(b*t^4+t^16*n) ≤ s.card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 5 < ud (B i) (B j))
    (sub : ∀ i ∈ s, B i ∈ u.act.range)
    (gap : Narrow (relatives s B) (P^4) η)
    (two : ∀ j, j ∈ d ∨ j ∈ f)
    (dims : ∀ i ∈ d, finrank ℝ (u.block i).pts ≤ q) (size : d.card ≤ J)
    (stable : ∀ j ∈ f, FixedOn s (fun i => u.readAt j (B i))) : False := by
  classical
  have g := a.params
  have one := rel_one (R:=B) ne
  have src : ∀ X ∈ relatives s B, X ∈ u.act.range := by
    intro X x
    obtain ⟨i,hi,j,hj,rfl⟩ := unpack x
    exact u.act.range.mul_mem (u.act.range.inv_mem (sub _ hi)) (sub _ hj)
  have short : 2^(t^8)+2^(t^8) ≤ P^4 := by
    have e := a.pwr
    have v : 2 ≤ P := (Nat.le_self_pow (by have := g.large; positivity : t^8 ≠ 0) 2).trans dur
    exact (Nat.add_le_add dur dur).trans ((by omega : P+P ≤ 2*P).trans
      ((Nat.mul_le_mul_right _ v).trans ((sq P).symm.le.trans
        (Nat.pow_le_pow_right e (by decide)))))
  have near := gap.sub (pow_subset_pow_right one short)
  have cg := near.gap one (a.bounds size).1 le_rfl
  have fixed : ∀ X ∈ relatives s B, Motion u.readAt f X (1/4) := by
    intro X x j hj
    obtain ⟨i,hi,k,hk,rfl⟩ := unpack x
    rw [u.actions.mul j (u.act.range.inv_mem (sub _ hi)) (sub _ hk),u.actions.inv j (sub _ hi),
      ud.unit_rel]
    exact (stable _ hj _ hi _ hk).trans (by norm_num)
  obtain ⟨T,hT,vT,uT⟩ := u.actions.transfer src g.large g.lower g.upper dim g.tiny g.fine
    cg fixed ne (R:=B) rfl sep
  exact a.damped dim src (relative_symmetric ne) gap dur two dims size hT vT
    (after_damping many dim (by have := g.large; omega) uT)

end Front
end BGT.Gap.Power.Rotations
