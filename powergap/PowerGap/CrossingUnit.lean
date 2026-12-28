/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingClock

/-! A unit for the word budget depending on the actual size of the ambient alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
structure Allowance (t u l c : ℕ) : Prop where
  low : t^100555600 ≤ u
  count : c ≤ u*t^41030
  high : u*t^40000 ≤ l

theorem Scale.unit (s : Scale t x) (ty : t ≤ y) (yt : y ≤ t^2) :
    ∃ u, Allowance t u (y^100595600) (y^100596112) := by
  let u := y^100595600 / t^40000
  have p : 0 < t^40000 := pow_pos s.pos _
  have b : t^100555600 ≤ u := by
    apply (Nat.le_div_iff_mul_le p).mpr
    rw [← pow_add]
    exact Nat.pow_le_pow_left ty _
  have hu : 1 ≤ u := (Nat.one_le_pow _ _ s.pos).trans b
  refine ⟨u,b,?_,Nat.div_mul_le_self _ _⟩
  have w : y^100595600 ≤ u*t^40001 := by
    have r : u+1 ≤ u*t := (by omega : u+1 ≤ u+u).trans
      ((mul_two _).symm.trans_le (Nat.mul_le_mul_left _ s.two))
    have a : y^100595600 < (u+1)*t^40000 := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
    rw [show (40001:ℕ)=40000+1 by decide,pow_succ' t 40000,← mul_assoc]
    exact a.le.trans (Nat.mul_le_mul_right _ r)
  rw [show (100596112:ℕ)=100595600+512 by decide,pow_add y]
  have f : y^512 ≤ t^1024 := (Nat.pow_le_pow_left yt _).trans_eq (pow_mul t 2 512).symm
  exact s.absorb (fee_mul w f) (by decide)

theorem Allowance.pos (u₀ : Allowance t u l c) (s : Scale t x) : 0 < u :=
  (pow_pos s.pos _).trans_le u₀.low

theorem Allowance.dim (u₀ : Allowance t u l c) (s : Scale t x) : t^73407600 ≤ u :=
  (s.up (by decide : 73407600 ≤ 100555600)).trans u₀.low

theorem Allowance.split (u₀ : Allowance t u l c) (s : Scale t x)
    (hp : 2^h ≤ t^27118766) :
    ∃ y, y*2^h ≤ u ∧ c ≤ y*(2^h*t^60000) := by
  have p : 0 < (2:ℕ)^h := by positivity
  have hu : 2^h ≤ u := (s.raise hp (by decide : 27118766 ≤ 100555600)).trans u₀.low
  let y := u / 2^h
  have e : 1 ≤ y := (Nat.le_div_iff_mul_le p).mpr (by rwa [one_mul])
  refine ⟨y,Nat.div_mul_le_self _ _,?_⟩
  have a : u < (y+1)*2^h := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have b : u ≤ y*2^h*t := by
    have e' := (by omega : y+1 ≤ y+y).trans
      ((mul_two _).symm.trans_le (Nat.mul_le_mul_left _ s.two))
    rw [mul_right_comm]
    exact a.le.trans (Nat.mul_le_mul_right _ e')
  refine u₀.count.trans ((Nat.mul_le_mul_right _ b).trans ?_)
  rw [mul_assoc (y*2^h),← pow_succ',← mul_assoc]
  exact Nat.mul_le_mul_left _ (s.up (by decide))

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
