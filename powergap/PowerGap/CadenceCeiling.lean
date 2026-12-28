/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwinFine

/-! A fractional choice of the earlier base to control the number of covering balls. -/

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

private theorem rescale_cadence {x y r p i j : ℕ} (xp : 0 < x) (rp : r ≠ 0)
    (high : y^r ≤ x^p) (line : p*i ≤ r*j) : y^i ≤ x^j := by
  apply (Nat.pow_le_pow_iff_left rp).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul y]
  exact (Nat.pow_le_pow_left high i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right xp line))

variable [FiniteDimensional ℝ F] [DecidableEq (Rot F)] {G : Finset (Rot F)}
  {W : Finset (F →L[ℝ] F)}

theorem cadence_centres (old : Earlier Q) (big : 120000000 ≤ t) (floor : Q ≤ t)
    (base : t ≤ u)
    (dim₀ : finrank ℝ F ≤ t^74767000) (high₀ : 2^(u^101955000) ≤ G.card)
    (num₀ : W.card ≤ 2^(u^101955512)) (packed : Packed G)
    (cover : ∀ U ∈ (symmetric G)^(2^(t^27187999)), ∃ Z ∈ W,
        ‖op U-Z‖ ≤ (((2^(t^27187999):ℕ):ℝ)^100)⁻¹) :
    u^101955512 < t^125500000 := by
  have tp : 0 < t := by omega
  have up : 0 < u := by omega
  by_contra! high
  obtain ⟨x,xq,xf,xc⟩ := Fractional.round (by decide) (by omega : 2*100+1 ≤ t)
    (Nat.pow_le_pow_right tp (by decide : 100 ≤ 2493))
  have xs : x^100 ≤ t^2494 := by
    rw [show 2494=2493+1 by decide,pow_succ' t 2493]
    exact xc.trans (Nat.mul_le_mul_right _ (by omega))
  have dim : t^74767000 ≤ x^2999941 :=
    rescale_cadence (by omega) (by decide) xf (by decide)
  have tr : x^1013300 ≤ t^27187999 := rescale_cadence tp (by decide) xs (by decide)
  have cnt : x^5014624 ≤ t^125500000 := rescale_cadence tp (by decide) xs (by decide)
  obtain ⟨y,yq,yf,yc⟩ := Fractional.round (by decide)
    (by omega : 2*5014624+1 ≤ x) (cnt.trans high)
  have upper : y^5014624 ≤ u^101955513 := by
    rw [show 101955513=101955512+1 by decide,pow_succ' u 101955512]
    exact yc.trans (Nat.mul_le_mul_right _ (by omega))
  have cheap : y^5014584 ≤ u^101955000 := rescale_cadence up (by decide) upper (by decide)
  have pack : CoveredProducts (2^(x^1013300)) (x^2999941) (2^(y^5014584)) (y^5014624) :=
    old _ (floor.trans xq) y yq
  have le : 2^(x^1013300) ≤ (2:ℕ)^(t^27187999) :=
    Nat.pow_le_pow_right (by decide) tr
  apply ((Nat.pow_le_pow_right (by decide : 0 < 2) cheap).trans high₀).not_gt
  apply pack G W (dim₀.trans dim) (num₀.trans (Nat.pow_le_pow_right (by decide) yf)) packed
  intro X hx
  obtain ⟨Y,hy,z⟩ := cover _ (pow_subset_pow_right (mem_insert_self _ _) le hx)
  exact ⟨Y,hy,z.trans (precision_shrink (by positivity) le)⟩

end Front
end BGT.Gap.Power.Rotations
