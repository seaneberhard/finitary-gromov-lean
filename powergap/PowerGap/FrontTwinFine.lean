/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCap

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! The independent bound on the final count at the larger ambient dimension. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

private theorem rescale_twin {x y r p i j : ℕ} (xp : 0 < x) (rp : r ≠ 0)
    (high : y^r ≤ x^p) (line : p*i ≤ r*j) : y^i ≤ x^j := by
  apply (Nat.pow_le_pow_iff_left rp).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul y]
  exact (Nat.pow_le_pow_left high i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right xp line))

theorem Earlier.twin_cap (old : Earlier Q) (big : 120000000 ≤ t) (floor : Q ≤ t)
    (base : t ≤ u) (high : (t^20)^5014624 ≤ u^87001604) :
    CoveredProducts (2^(t^20266000)) (t^59998820) (2^(u^87001600)) (u^87001604) := by
  have tp : 0 < t := by omega
  have up : 0 < u := by omega
  have sz : t ≤ t^20 := Nat.le_self_pow (by decide) _
  obtain ⟨x,xq,xf,xc⟩ := Fractional.round (by decide)
    (by omega : 2*5014624+1 ≤ t^20) high
  have upper : x^5014624 ≤ u^87001605 := by
    rw [show 87001605=87001604+1 by decide,pow_succ' u 87001604]
    exact xc.trans (Nat.mul_le_mul_right _ (by omega))
  have cheap : x^5014584 ≤ u^87001600 := rescale_twin up (by decide) upper (by decide)
  have pack : CoveredProducts (2^((t^20)^1013300)) ((t^20)^2999941) (2^(x^5014584)) (x^5014624) :=
    old _ (floor.trans sz) x xq
  rw [← pow_mul,← pow_mul] at pack
  intro E _ _ _ _ G C dim num sep cover
  exact (pack G C dim (num.trans (Nat.pow_le_pow_right (by decide) xf)) sep cover).trans_le
    (Nat.pow_le_pow_right (by decide) cheap)

variable [FiniteDimensional ℝ F] [DecidableEq (Rot F)] {G : Finset (Rot F)}
  {W : Finset (F →L[ℝ] F)}

theorem Case.twin_cap (old : Earlier Q) (big : 120000000 ≤ t) (floor : Q ≤ t) (base : t ≤ u)
    (v : Case G W (2^(t^27187999)) (t^59813600) (u^87001600) (u^87001604)) :
    u^87001604 < t^100292480 := by
  have tp : 0 < t := by omega
  by_contra! high
  have use : CoveredProducts (2^(t^20266000)) (t^59998820) (2^(u^87001600)) (u^87001604) :=
    old.twin_cap big floor base (by rw [← pow_mul]; exact high)
  have len : 2^(t^20266000) ≤ (2:ℕ)^(t^27187999) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide))
  exact (v.large use le_rfl le_rfl (by positivity) len).not_ge
    (v.dim.trans (Nat.pow_le_pow_right tp (by decide)))

end

end Front
end BGT.Gap.Power.Rotations
