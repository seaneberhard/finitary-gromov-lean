/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFineTime
public import PowerGap.FrontReserves

/-! Certification of the spans used for the marking, cover and displacement steps. -/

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

structure Span (x n K p P : ℕ) : Prop where
  lower : x^4 ≤ n
  upper : n ≤ (2^x)^14900000
  large : 6000001 ≤ x
  wide : 80000 ≤ n
  time : 2^(x^8) ≤ p
  space : n ≤ p
  factor : 2*p ≤ P
  spare : p^100 ≤ P
  value : P = 2^K
  fee : 8*K + x^7 ≤ 2^(x^2)

theorem Base.span (b : Base t x) (g : Window d h w z) :
    Span x (t^d) (t^(17*w+1)) (2^(t^(17*w))) (2^(t^(17*w+1))) := by
  obtain ⟨l,u,a⟩ := b.bounds g
  obtain ⟨i,j,k⟩ := b.limits g
  refine ⟨l,u,b.large,a,i,j,k,?_,rfl,b.fine g⟩
  have h := b.big
  rw [← pow_mul,pow_succ t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem Span.casts (s : Span x n K p P) :
    80000 ≤ (n:ℝ) ∧ (n:ℝ) ≤ P ∧ (p:ℝ) ≤ P ∧ 80000 ≤ (P:ℝ) ∧
      (2:ℝ)^(8*K)=(P:ℝ)^8 := by
  have a := s.wide
  have b := s.space
  have c := s.factor
  have u : 80000 ≤ (n:ℝ) := by exact_mod_cast a
  have v : (n:ℝ) ≤ P := by exact_mod_cast (show n ≤ P by omega)
  refine ⟨u,v,by exact_mod_cast (show p ≤ P by omega),u.trans v,?_⟩
  rw [s.value,Nat.cast_pow,Nat.cast_ofNat,mul_comm,pow_mul]

theorem Span.params (s : Span x n K p P) :
    LogParams x n (8*K) (2*((P:ℝ)^12)⁻¹) := by
  obtain ⟨u,v,m,h,e⟩ := s.casts
  refine ⟨s.large,s.lower,s.upper,?_,s.fee,?_⟩
  · exact gap_time h (by positivity)
      ((by exact_mod_cast s.time : (2:ℝ)^(x^8) ≤ p).trans m)
  rw [inv_five,e]
  exact gap_sep h (by linarith) v

end Front
end BGT.Gap.Power.Rotations
