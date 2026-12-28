/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingPrec

/-! All numerical conditions for the two record estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
theorem Scale.fit₀ (s : Scale t x) :
    (envelope (period t) x (t^60000):ℝ)*(2*(2*((period t:ℝ)^24)⁻¹))+
    ((long t:ℝ)^100)⁻¹ ≤ ((2:ℝ)^(x^16*t^60000))⁻¹ := by
  exact model_margin s.real_p (by exact_mod_cast s.env) (by exact_mod_cast s.p_long)
    (by positivity) (by exact_mod_cast s.p₀)

theorem Scale.fit (s : Scale t x) (hp : 2^h ≤ t^27118766) :
    ((long t:ℝ)^100)⁻¹ ≤ ((2:ℝ)^(x^16*(2^h*t^60000)))⁻¹ := by
  have p : 0 < long t := by unfold long; positivity
  have z := (s.net hp).trans (Nat.le_self_pow (by decide : (100:ℕ) ≠ 0) _)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast z

theorem Scale.loglen (s : Scale t x) : 8*t^27118765+x^7 ≤ 2^(x^2) := by
  have u := s.raise (power_mul
    (show 8 ≤ t^1 by rw [pow_one];have := s.big;omega) (le_refl (t^27118765)))
      (by decide : 1+27118765 ≤ 27118766)
  have v : x^7 ≤ t^27118766 := (s.small (by decide)).trans (Nat.le_self_pow (by decide) _)
  exact (s.raise (s.add u v) (by decide : 27118766+1 ≤ 73407600)).trans
    (s.high.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)))

set_option maxHeartbeats 900000 in
theorem Allowance.fees (u₀ : Allowance t u l c) (s : Scale t x) :
    Nonempty (Fees (t^73407600) x (period t) (8*t^27118765) (long t) c
      (u*t^39980) (u*t^32000) (((period t:ℝ)^4)⁻¹) (2*((period t:ℝ)^24)⁻¹)) := by
  obtain ⟨h₀,clock,h₀t⟩ := s.clock
  obtain ⟨h,lower,hp⟩ := s.round (i:=27118765)
  obtain ⟨y,b,charge⟩ := u₀.split s hp
  have tn : t ≤ t^73407600 := Nat.le_self_pow (by decide) _
  have xh := s.large
  have tp := s.pos
  exact ⟨⟨x^2,t^8002,22000,t^8000,h,h₀,t^60000,t^60000,y,u,
    s.large,(s.small (by decide)).trans tn,s.high,s.loglen,
    Nat.one_le_pow _ _ (by omega),s.branch,s.up (by decide),s.log_gain,
    (s.small (by decide)).trans tn,s.capacity,s.reserve
      ((s.small (by decide)).trans (Nat.le_self_pow (by decide) _)),
    (s.cap hp).2,s.steps,clock,Nat.one_le_pow _ _ tp,s.up (by decide),
    Nat.one_le_pow _ _ tp,(s.cap hp).1,by positivity,s.len₀,s.fit₀,s.len hp,s.fit hp,
    s.short,s.radius lower,s.absorb u₀.count (by decide),charge,u₀.move s h₀t,u₀.cell s hp b⟩⟩

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
