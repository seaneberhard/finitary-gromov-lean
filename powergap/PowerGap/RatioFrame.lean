/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioCut
public import PowerGap.RatioModel
public import PowerGap.Reentry

/-! The source and projected action share the same finite permutation window. A separate bound on single displacements is used in the restart. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

variable {d j q z J e : ℕ}
open Wave
set_option exponentiation.threshold 25000000

structure Frame (W : Window P ι N) (L d : ℕ) (C δ : ℝ) where
  F : Source W L δ
  Z : Slice (F.orbit W.pos le_rfl) d (((L:ℝ)^1600)⁻¹)
  rank : Z.Q.rank ≤ d
  keep : ∀ s ∈ P.dom, len ((1-Z.Q) *ᵥ W.jump F.v s) ≤ ((L:ℝ)^24)⁻¹
  short : ∀ s ∈ P.dom, len (W.jump F.v s) ≤ C
  big : 64 ≤ L
  room : 6*L ≤ N

namespace Frame
variable (M₀ : Frame W L d C δ)

abbrev O := M₀.F.orbit W.pos le_rfl
include M₀ in
theorem alpha : Alphabet P.dom := ⟨M₀.O.unit,M₀.O.inv⟩

theorem from_tests (F : Averaged W C δ) (h : Overlap S r P) (p : 0 ≤ t)
    (dle : δ ≤ C) (cap : C ≤ L) (big : 64 ≤ L) (small : (r:ℝ)^2*128 ≤ C)
    (room : 2*(L^8)^512+2 ≤ N) (rank : 2*k+4 ≤ L)
    (cost : 8*(2*(16*(t+1)*L)*((2*(L^8)^512+1:ℕ):ℝ)*(8*(t+1)*δ)) ≤
      (((((L^8)^18:ℕ):ℝ))⁻¹)*a)
    (size : 2 + (6*(t+1))^2 ≤ M) (ha : 0 < a) (fit : M*a ≤ 1) (kp : 1 ≤ k)
    (dim : Fintype.card ι ≤ (Space P N).card)
    {Z : ℝ} (ratio : ((Space P N).card:ℝ) ≤ P.dom.card*Z)
    (up : Z^2*(62+k*M^(k+1)) ≤ exp t)
    (low : 2*Z*(62+k*M^(k+1)) < ((2*a)^(k+1))⁻¹) :
    Nonempty (Frame W L (2*k+4) C δ) := by
  have lp : 0 < L := by omega
  have lv := Nat.le_self_pow (by decide : 8 ≠ 0) L
  let G' : Averaged W L δ :=
    { F with short := fun s hs => (F.short s hs).trans cap }
  have tr := G'.relative_trace h p (dle.trans cap) (by positivity : 0 < 2*(L^8)^512)
    (by omega) (by positivity) cost size ha fit kp dim ratio up low
  have b : (2:ℝ)*k+4 = ((2*k+4:ℕ):ℝ) := by push_cast; rfl
  rw [b] at tr
  have le : (L:ℝ) ≤ ((L^8:ℕ):ℝ) := Nat.cast_le.mpr lv
  have cut := relative_cut (G'.toSource.orbit W.pos le_rfl) h
    (small.trans (cap.trans le)) le (by omega : 4 ≤ L^8) (by omega) (by omega)
    (by omega) tr.le
  have t' : (((L^8:ℕ):ℝ)^200)⁻¹ = ((L:ℝ)^1600)⁻¹ := by rw [Nat.cast_pow,← pow_mul]
  have s' : (((L^8:ℕ):ℝ)^3)⁻¹ = ((L:ℝ)^24)⁻¹ := by rw [Nat.cast_pow,← pow_mul]
  rw [t',s'] at cut
  obtain ⟨Z',rk,keep⟩ := cut
  have r' : 6*L ≤ N := by
    have a : 6*L ≤ L^2 := by nlinarith only [big]
    have c := a.trans (Nat.pow_le_pow_right lp (by decide : 2 ≤ 8))
    have u := Nat.le_self_pow (by decide : 512 ≠ 0) (L^8)
    omega
  exact ⟨⟨G'.toSource,Z',rk,keep,
    F.short,big,r'⟩⟩

end Frame

end BGT.Gap.Power.Ratio
