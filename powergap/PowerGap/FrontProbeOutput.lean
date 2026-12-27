/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProbeRecord

/-! From fixed padded probes to a common output covariance. -/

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


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


variable [Nonempty M₀] [DecidableEq M₀] [DecidableEq Ω]


omit [DecidableEq (Rot E)] in
theorem probe_output (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^58260000)
    (ord : Fintype.card Ω ≤ t^13350000) (sz : Fintype.card M₀ ≤ t^27187000)
    (tr : TracksTest b₀ x X ((tower (t^20) 758433)⁻¹))
    (fix : ∀ i j, ‖X (probe b₀ (tagged f (u₀ i)) j)-
          probe b₀ (tagged f (u₀ i)) j‖ ≤ 2*(tower (t^20) 9)⁻¹)
    (energy : padEnergy (taggedRows f u₀) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool))) :
    ‖op X * mat (sampled (taggedRows f u₀) x)-mat (sampled (taggedRows f u₀) x)‖ ≤
      (tower (t^20) 4)⁻¹ := by
  have tp : 0 < t := by omega
  have b := probe_large big
  have d : Fintype.card D₀ ≤ (t^20)^3000001 :=
    (Module.finrank_eq_card_basis b₀.toBasis).ge.trans (probe_power big dim)
  have o : Fintype.card Ω ≤ (t^20)^758421 := by
    rw [← pow_mul]
    exact ord.trans (Nat.pow_le_pow_right tp (by decide))
  have jo := o.trans (Nat.pow_le_pow_right (by omega : 0 < t^20) (by decide : 758421 ≤ (3000001:ℕ)))
  have m := probe_power big (sz.trans (Nat.pow_le_pow_right tp (by decide)))
  have all := walsh_card _ _ d m
  have ds : Fintype.card D₀ ≤ (t^20)^3000001 * (2*(t^20)^3000001) :=
    d.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have e := padded_motion (u:=taggedRows f u₀) b₀ (inv_nonneg.mpr (tower_pos _ _).le)
    tr fix (walsh_cost b ds d) (walsh_cost b all d)
    (inv_nonneg.mpr (tower_pos _ _).le) (pad_fit b jo) energy
  exact e.trans (pad_total b jo (pad_test b (by decide : 6 ≤ 758427)
    (by decide : 758427 < 758433) le_rfl (by positivity) (array_size b d o)))

end Front
end BGT.Gap.Power.Rotations
