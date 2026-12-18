/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioSignals

/-! A translated peak controls the quadratic probe averaged over an entire left translate of the walk support. -/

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

variable {D' J : ℝ} {z : G}
variable (O : Orbit P ι N A δ)

theorem step_bound (room : l+1 ≤ 2*N)
    (v : ι → ℝ) (b : Score P (fun u => -(v ⬝ᵥ O.b u)) (l+1) D' J)
    (j : ℕ) (hj : j < l) :
    (O.marked P (j+1)).avg (fun w => (v ⬝ᵥ w)^2) ≤ 2*J*((l+1:ℕ):ℝ)*D' := by
  rw [O.marked_avg]
  refine le_trans (le_of_eq ?_) (b.second (show j+1 < l+1 by omega))
  apply (P.walk (j+1)).congr
  intro x hx
  apply P.congr
  intro s hs
  rw [P.walk_dom] at hx
  rw [O.add (O.pad hx (by omega)) (O.base hs),dotProduct_add]
  ring

theorem shifted_avg (lp : 0 < l) (room : l+1 ≤ 2*N)
    (v : ι → ℝ) (b : Score P (fun u => -(v ⬝ᵥ O.b u)) (l+1) D' J) :
    P.avg (fun s => (O.triangle P l).avg (fun w => (v ⬝ᵥ O.U s *ᵥ w)^2)) ≤
      2*J*((l+1:ℕ):ℝ)*D' := by
  have q := b.dp
  have p := b.jp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(l:ℝ)^2)
  rw [← P.mul]
  simp_rw [fun s => O.triangle_avg P l
    (f := fun w => (v ⬝ᵥ O.U s *ᵥ w)^2) (by simp),P.sum]
  let H := 2*J*((l+1:ℕ):ℝ)*D'
  have hp : 0 ≤ H := by unfold H; positivity
  have row (i : ℕ) (hi : i ∈ range l) :
      (∑ j ∈ range (i+1), P.avg fun s =>
        (O.marked P j).avg (fun w => (v ⬝ᵥ O.U s *ᵥ w)^2)) ≤ l*H := by
    have a := mem_range.mp hi
    refine (sum_le_sum (g := fun _ => H) fun j hj => ?_).trans ?_
    · have d := mem_range.mp hj
      rw [O.marked_next P.dominated_self (by omega : j ≤ 2*N) (fun w => (v ⬝ᵥ w)^2)]
      exact step_bound O room v b j (by omega)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) hp
  refine (sum_le_sum row).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  change _ ≤ 2*(l:ℝ)^2*H
  nlinarith only [mul_nonneg (sq_nonneg (l:ℝ)) hp]

theorem product_test {w : ι → ℝ} (hz : z ∈ P.dom^(2*N)) (hs : x ∈ P.dom)
    (room : l+1 ≤ 2*N) :
    let v := shift (O.act z).symm *ᵥ w;
    (O.triangle P l).avg (fun u => (v ⬝ᵥ O.U x *ᵥ u)^2) =
    (O.triangle P l).avg (fun u => (shift (O.act (z*x)).symm *ᵥ w ⬝ᵥ u)^2) := by
  dsimp only
  by_cases lp : 0 < l
  · apply mul_left_cancel₀ (show 2*(l:ℝ)^2 ≠ 0 by positivity)
    rw [O.triangle_avg P l (by simp),O.triangle_avg P l (by simp)]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [O.marked_avg,O.marked_avg]
    apply Law.congr
    intro y hy
    rw [Law.walk_dom] at hy
    apply P.congr
    intro a ha
    have u := mem_range.mp hi
    have t := mem_range.mp hj
    have hm : y*a ∈ P.dom^(2*N) :=
      mem_power_le O.unit hy (in_power O.unit ha (le_refl 1)) (by omega)
    have e := in_power O.unit hs (by omega : 0 < 2*N)
    rw [adjoint,adjoint,← O.diff (O.pad hy (by omega)) (O.base ha)]
    change (_ ⬝ᵥ O.U z *ᵥ _ )^2 = (_ ⬝ᵥ O.U (z*x) *ᵥ _ )^2
    rw [mulVec_sub,mulVec_sub,mulVec_sub,O.act_act hz e hm,
      O.act_act hz e (O.pad hy (by omega))]
  simp [Orbit.triangle,lp,Law.point]

end BGT.Gap.Power.Ratio
