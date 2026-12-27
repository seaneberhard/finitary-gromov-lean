/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTax

/-! Deriving the proportional packing grid from the published arbitrary-center estimate by rescaling. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q : ℕ}

theorem Window.price_steps (g : Window d h w z) (b : Base t x) :
    0 < z-3000000+1 ∧ 3000000 < z-3000000+1+1500000 ∧
    2*(z-3000000+1)+1 ≤ t^17 ∧ 16 ≤ t^17 ∧ 2*z+1 ≤ t^17 := by
  have u := b.big
  have i := g.hi
  have j := g.density
  have a := g.count
  have v := Nat.le_self_pow (by decide : (17:ℕ) ≠ 0) t
  omega

theorem Prior.proportional (prior : Prior Q w z) (g : Window d h w z)
    (b : Base t x) (floor : Q ≤ t) :
    ∀ u ≥ t^17, CoveredProducts (2^(t^(17*w))) (t^51000000)
      (2^(t^51000000*u^(z-3000000+1))) (fineBits (t^51000000) (t^17) (z-3000000+1) u) := by
  obtain ⟨_,_,_,large,start⟩ := g.price_steps b
  have edge : 3000000+(z-3000000) = z := by have := g.density; omega
  have eq : (t^17)^3000000=t^51000000 := by rw [← pow_mul]
  refine fineBits_cover (D:=3000000) (G:=z-3000000) (by omega)
    (by rw [edge]; exact start) (by omega) (by rw [eq]; omega) ?_ eq.ge
  intro y hy E _ _ _ _ W C
  rw [edge,eq]
  have u := prior (t^17) (floor.trans (Nat.le_self_pow (by decide) _)) y hy W C
  rw [eq,← pow_mul] at u
  exact u

end Front
end BGT.Gap.Power.Rotations
