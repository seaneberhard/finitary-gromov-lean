/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontObstacle

/-! Transferring a lower bound on the price of a word family to a separated subset of nearby actual rotations. -/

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

variable [DecidableEq (Rot E)] {D : Finset (Rot E)}

theorem net_price [Finite I] (covered : ∀ i ∈ s, ∃ U ∈ D, ud (B i) U ≤ 1/80000)
    (budget : ∀ T ⊆ D, UDSeparated T (1/10000) → T.card ≤ H) :
    price s B (1/4000) ≤ H := by
  classical
  obtain ⟨T,u,v,g⟩ := ud.net D (by norm_num : (0:ℝ) ≤ 1/10000)
  have pick (i) : ∃ U : Rot E, i ∈ s → U ∈ T ∧ ud (B i) U ≤ 1/80000+1/10000 := by
    by_cases h : i ∈ s
    · obtain ⟨X,x,e⟩ := covered i h
      obtain ⟨U,a,d⟩ := g _ x
      exact ⟨U,fun _ => ⟨a,(ud.tri _ _ _).trans (add_le_add e d)⟩⟩
    exact ⟨1,fun x => (h x).elim⟩
  choose f near using pick
  refine le_trans (merged f B (fun i hi => (near i hi).1) ?_)
    ((Nat.mul_le_mul (budget T u v) (crude s B)).trans_eq (mul_one _))
  intro i hi j hj eq _
  change ud (B i) (B j) ≤ _
  have e := (near i hi).2
  rw [eq] at e
  refine (ud.tri _ (f j) _).trans ?_
  rw [ud.symm (f j)]
  exact (add_le_add e (near j hj).2).trans (by norm_num)

variable {m : Model E} {f : I → m.Letters} {b : ℕ}

theorem uncapped (miss : ¬ Capped s m f q p b)
    (lift : ∀ Y, Written s f (p^4) Y →
      (∀ j, Flag s m f q j → ud (Y j) 1 ≤ ((p:ℝ)^8)⁻¹) →
      ∃ U ∈ D, ud (m.act Y) U ≤ 1/80000) :
    ∃ T ⊆ D, UDSeparated T (1/10000) ∧ 2^b < T.card := by
  by_contra! h
  apply miss
  intro K _ u Y w e
  exact net_price (fun i hi => lift _ (w i hi) (fun j hj => e j hj i hi)) h


end Front
end BGT.Gap.Power.Rotations
