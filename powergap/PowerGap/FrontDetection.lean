/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNear
public import PowerGap.FrontRelative

/-! A cluster simultaneously close on a complete list of summands has few separated elements. -/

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

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

structure LogParams (t n k : ℕ) (η : ℝ) : Prop where
  large : 6000001 ≤ t
  lower : t^4 ≤ n
  upper : n ≤ (2^t)^14900000
  tiny : η ≤ ((2:ℝ)^(t^8))⁻¹
  fine : k+t^7 ≤ 2^(t^2)
  sep : ((2:ℝ)^k)⁻¹ + ((2:ℝ)^k)⁻¹ ≤ invPower n 5

namespace Model
variable (u : Model E)

theorem single_near (sub : ∀ X ∈ C, X ∈ u.act.range)
    (inside : T ⊆ nearby u.readAt univ C l (((2:ℝ)^k)⁻¹))
    (sep : UDSeparated T (invPower n 5))
    (bound : ((2:ℝ)^k)⁻¹ + ((2:ℝ)^k)⁻¹ ≤ invPower n 5) : T.card ≤ 1 := by
  classical
  have near : ∀ X ∈ T, ud X 1 ≤ ((2:ℝ)^k)⁻¹ := by
    intro X x
    obtain ⟨w,v⟩ := mem_filter.mp (inside x)
    apply (u.detect (closed_word sub w) u.act.range.one_mem (by positivity)).mpr
    intro j
    rw [u.actions.unit]
    exact v j (mem_univ _)
  apply card_le_one.mpr
  intro X x Y y
  by_contra d
  apply (sep X x Y y d).not_ge
  refine (ud.tri X 1 Y).trans ?_
  rw [ud.symm 1 Y]
  exact (add_le_add (near X x) (near Y y)).trans bound

theorem cluster_limit [FiniteDimensional ℝ E] [Nontrivial E]
    (params : LogParams t n k η) (dim : finrank ℝ E ≤ n)
    (sub : ∀ X ∈ C, X ∈ u.act.range)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (gap : CentralGap C l (invPower n 5) η)
    (time : (m+m)*(2^(t^8)+2^(t^8)) ≤ l)
    (ne : S.Nonempty) (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (tight : Cluster u.readAt univ S (1/2000+1/2000)) :
    S.card ≤ 2^(t^16*n) := by
  obtain ⟨T,h,g,v⟩ := cluster_transfer u.actions sub one sym params.large params.lower
    params.upper dim params.tiny params.fine gap time ne inside sep tight
  have d := u.single_near sub h g params.sep
  refine v.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left d _)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (t^16) dim))).trans ?_)
  rw [one_pow,one_mul]

end Model

end Front
end BGT.Gap.Power.Rotations
