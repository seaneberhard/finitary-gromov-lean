/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioEstimate
public import PowerGap.RatioRestartCost
public import PowerGap.RatioRank

/-! Completion of the relative split. Together with the rotation-to-growth transfer, this removes the dependence on the size of the alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

open BGT.Walks
variable {G : Type} [Group G] [DecidableEq G]
  {S : Finset G} {P : Law G} {N : ℕ}

namespace Parameters
variable (h : Parameters R m k e L j H)

include h in
theorem dichotomy (s : Alphabet S) (top : gen S = ⊤) (p : 51/25 ≤ α)
    (b : mass S R ≤ H) (esc : ∃ x ∈ S^(R/2+1), x ∉ S^(R/2)) :
    Through S R α H ∨ Realized (S^(2*(2^m)^5021)).card (2^m) (2000000000*k) := by
  obtain ⟨r,rp,P,o⟩ := h.overlap s b
  obtain ⟨W,⟨V⟩⟩ := h.estimate o rp b esc
  have pl : r ≤ L := by have := h.init_size; omega
  have lp := h.posL
  have dim : 4*(2*j+4) ≤ 2000000000*k := by have := h.dk; omega
  exact V.alternative o top h.tower (by have := h.big; omega) (h.cap_bit s b) b h.one
    h.fine h.fine_size (h.spin_room pl) (by positivity) (h.net 4003 4001 (by decide)) h.dense
    h.tiny h.tiny_last (h.base_room pl) (h.radius pl) h.volume (by norm_num [increase])
    (pay_return p) h.long h.return_cost h.jb (h.jl.trans h.scale) h.inner dim

end Parameters

theorem split : Split (10^10) := by
  intro G g d S R m k α H power s top pos esc init kp small lim cap hi bound
  obtain ⟨e,L,j,h⟩ := parameters pos init kp small lim hi bound
  exact h.dichotomy s top power cap esc

theorem relative_of_rotation {A B h T : ℕ}
    (bp : 0 < B) (le : B ≤ A) (lim : A ≤ 2*B) (len : h ≤ B)
    (start : 2*A+1 ≤ T)
    (packing : ∀ t, T ≤ t → RotationPacking (2^(t^h)) (t^A) (2^(t^(A+B))))
    (power : 51/25 ≤ 1+(A:ℝ)/B) :
    ∃ c > 0, ∀ᶠ R : ℝ in atTop, Uniform (1+(A:ℝ)/B) c R :=
  series_of_split bp le lim len start packing (by norm_num) power split

end BGT.Gap.Power.Ratio
