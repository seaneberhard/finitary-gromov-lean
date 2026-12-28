/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwinFine

/-! Enlarge the alphabet and apply the earlier estimate to the new ambient dimension. -/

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

private theorem rescale_third {x y r p i j : ℕ} (xp : 0 < x) (rp : r ≠ 0)
    (high : y^r ≤ x^p) (line : p*i ≤ r*j) : y^i ≤ x^j := by
  apply (Nat.pow_le_pow_iff_left rp).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul y]
  exact (Nat.pow_le_pow_left high i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right xp line))

theorem Earlier.third_cap (old : Earlier Q) (big : 120000000 ≤ t) (floor : Q ≤ t)
    (base : t ≤ u) (high : (t^21)^5014624 ≤ u^88361004) :
    CoveredProducts (2^(t^21279300)) (t^62998761) (2^(u^88361000)) (u^88361004) := by
  have tp : 0 < t := by omega
  have up : 0 < u := by omega
  have sz : t ≤ t^21 := Nat.le_self_pow (by decide) _
  obtain ⟨x,xq,xf,xc⟩ := Fractional.round (by decide)
    (by omega : 2*5014624+1 ≤ t^21) high
  have upper : x^5014624 ≤ u^88361005 := by
    rw [show 88361005=88361004+1 by decide,pow_succ' u 88361004]
    exact xc.trans (Nat.mul_le_mul_right _ (by omega))
  have cheap : x^5014584 ≤ u^88361000 := rescale_third up (by decide) upper (by decide)
  have pack : CoveredProducts (2^((t^21)^1013300)) ((t^21)^2999941) (2^(x^5014584)) (x^5014624) :=
    old _ (floor.trans sz) x xq
  rw [← pow_mul,← pow_mul] at pack
  intro E _ _ _ _ G C dim num sep cover
  exact (pack G C dim (num.trans (Nat.pow_le_pow_right (by decide) xf)) sep cover).trans_le
    (Nat.pow_le_pow_right (by decide) cheap)

variable [FiniteDimensional ℝ F] [DecidableEq (Rot F)] {G : Finset (Rot F)}
  {W : Finset (F →L[ℝ] F)}

theorem Case.third_cap (old : Earlier Q) (big : 120000000 ≤ t) (floor : Q ≤ t) (base : t ≤ u)
    (v : Case G W (2^(t^27187999)) (t^61173000) (u^88361000) (u^88361004)) :
    u^88361004 < t^105307104 := by
  have tp : 0 < t := by omega
  by_contra! high
  have use : CoveredProducts (2^(t^21279300)) (t^62998761) (2^(u^88361000)) (u^88361004) :=
    old.third_cap big floor base (by rw [← pow_mul]; exact high)
  have len : 2^(t^21279300) ≤ (2:ℕ)^(t^27187999) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide))
  exact (v.large use le_rfl le_rfl (by positivity) len).not_ge
    (v.dim.trans (Nat.pow_le_pow_right tp (by decide)))

def Goal4 (t : ℕ) := RotationPacking (2^(t^27188000)) (t^61173000) (2^(t^88361000))

theorem trouble_4 (big : 120000000 ≤ t) (bad : ¬ Goal4 t) :
    Trouble t 44180500 16992501 27187999 61173000 :=
    trouble (a:=10195497) (r:=44180500) (j:=16992501) (d:=61173000) (h:=27188000)
      (by omega) (by decide) (by omega) (by omega) (by decide) (by decide) bad

end Front
end BGT.Gap.Power.Rotations
