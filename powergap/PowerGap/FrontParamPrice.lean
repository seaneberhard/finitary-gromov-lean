/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontParamCost

/-! Rescaling the earlier packing theorem at an adjustable power. -/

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

variable {Q i : ℕ}

theorem Profile.price_steps_p (g : Profile d h w z j r a) (b : Base t x) :
    0 < z-3000000+1 ∧ 3000000 < z-3000000+1+1500000 ∧
    2*(z-3000000+1)+1 ≤ t^j ∧ 16 ≤ t^j ∧ 2*z+1 ≤ t^j := by
  have u := b.big
  have i := g.upper
  have j := g.density
  have a := g.count
  have v := Nat.le_self_pow g.sizes.2.2.1.ne' t
  omega

theorem Prior.proportional_p (prior : Prior Q w z) (g : Profile d h w z j r a)
    (b : Base t x) (floor : Q ≤ t) :
    ∀ u ≥ t^j, CoveredProducts (2^(t^(j*w))) (t^(j*3000000))
      (2^(t^(j*3000000)*u^(z-3000000+1))) (fineBits (t^(j*3000000)) (t^j) (z-3000000+1) u) := by
  obtain ⟨_,_,_,large,start⟩ := g.price_steps_p b
  have edge : 3000000+(z-3000000) = z := by have := g.density; omega
  have eq : (t^j)^3000000=t^(j*3000000) := by rw [← pow_mul]
  refine fineBits_cover (D:=3000000) (G:=z-3000000) (by omega)
    (by rw [edge]; exact start) (by omega) (by rw [eq]; omega) ?_ eq.ge
  intro y hy E _ _ _ _ W C
  rw [edge,eq]
  have u := prior (t^j) (floor.trans (Nat.le_self_pow g.sizes.2.2.1.ne' _)) y hy W C
  rw [eq,← pow_mul] at u
  exact u

theorem Base.span_p (b : Base t x) (g : Profile d h w z j r a) :
    Span x (t^d) (t^(j*w+1)) (2^(t^(j*w))) (2^(t^(j*w+1))) := by
  obtain ⟨l,u,a⟩ := b.bounds_p g
  obtain ⟨i,j,k⟩ := b.limits_p g
  refine ⟨l,u,b.large,a,i,j,k,?_,rfl,b.fine_p g⟩
  have h := b.big
  rw [← pow_mul,pow_succ t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))


end Front
end BGT.Gap.Power.Rotations
