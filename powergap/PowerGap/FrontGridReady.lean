/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridSavings

/-! A fully specified block plan with no residual asymptotic assumptions beyond a scale cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem GridCovers.ready (grid : GridCovers t n A)
    (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^58260000)
    (floor : 53000000 ≤ A) (inc : d*t^4 ≤ t^A) :
    ∃ plan : BandPlan d n, plan.FitsCell t ∧ plan.η = gridTheta t ∧
      plan.c = 1/10^24 ∧ plan.q 0+plan.v*4 ≤ t^(A+3) := by
  obtain ⟨e,l,c⟩ := probe_degree s dim
  obtain ⟨k,b,a,g⟩ := grid_numbers dp
  have h : d ≤ 2^(2^e) := (Nat.le_self_pow (by decide) _).trans l
  have p : 0 ≤ gridTheta t := (inv_pos.mpr (tower_pos _ _)).le
  have j : 0 < probeBits (2^e) := by unfold probeBits; positivity
  have tp : 0 < t := by omega
  let plan : BandPlan d n :=
    { a := 1/10^52, b := 1/10^52, c := 1/10^24, η := gridTheta t
      t := 10^49, k := gridCount d, j := gridCount d, l := 2^e, e := e,
      J := probeBits (2^e), h := 2^e, z := 6, N := t, p := heightN t 22670000,
      u := t, w := gridCount d, v := t^22680000
      H := fun i => t^(A+4*i), K := fun i => t^(A+4*i), q := fun i => t^(A+4*i+2)
      hc := by norm_num
      ha := by norm_num
      hb := by norm_num
      small := by norm_num
      many := by norm_num
      budget := b, jk := k, scale := a, dyadic := rfl
      dim := by exact_mod_cast l
      enough := probe_enough _, eta := p, pos := j, blocks := h
      fit := probe_depth e c, precision := grid_precision big s
      depth := probe_pulse, hp := height_pos _ _, hw := k, grid := g
      last := grid_last big s dp dim A
      cost := fun i _ => grid_cost big s dp dim (by omega : 53000000 ≤ A+4*i)
        (inc.trans (Nat.pow_le_pow_right tp (by omega)))
      price := fun _ _ => le_rfl
      saving := fun i _ => grid_savings big e c A i
      fine := grid_fine big
      step := fun i _ => grid i }
  exact ⟨plan,⟨grid_span big,le_rfl,grid_fit big s⟩,rfl,rfl,grid_bits big floor⟩

end Front
end BGT.Gap.Power.Rotations
