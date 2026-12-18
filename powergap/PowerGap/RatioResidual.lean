/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioTrace
public import PowerGap.ScaleCut
public import GrowthGap.MixedMotion
public import GrowthGap.WalkRotation

/-! Uniform projection errors from overlap. The commutator controls the failure of the discarded part to be a cocycle, once for each word step. -/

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

variable {d j q : ℕ} {η : ℝ}
variable (O : Orbit P ι N A δ)

theorem residual_pair (Z : Slice O d ε) (hx : x ∈ P.dom) (hy : y ∈ P.dom) :
    let q := fun a => len ((1-Z.Q) *ᵥ O.b a);
    q (x*y) ≤ q x + q y + ε*A ∧ q y ≤ q x + q (x*y) + ε*A := by
  let R := 1-Z.Q
  have e : R *ᵥ O.b (x*y) - R *ᵥ O.b x - O.U x *ᵥ R *ᵥ O.b y =
      (O.U x * Z.Q - Z.Q * O.U x) *ᵥ O.b y := by
    rw [O.add (O.base hx) (O.base hy)]
    simp only [R,sub_mulVec,one_mulVec,mulVec_add,mulVec_sub,← mulVec_mulVec]
    abel
  have f := op_len Z.ep (Z.comm x hx) (O.b y)
  have b := f.trans (mul_le_mul_of_nonneg_left (O.short y hy) Z.ep)
  rw [← e] at b
  have c := len_diff (R *ᵥ O.b (x*y)-R *ᵥ O.b x) (O.U x *ᵥ R *ᵥ O.b y)
  have c' := len_diff (O.U x *ᵥ R *ᵥ O.b y) (R *ᵥ O.b (x*y)-R *ᵥ O.b x)
  rw [len_comm (O.U x *ᵥ R *ᵥ O.b y)] at c'
  rw [O.isometry] at c c'
  change len (R *ᵥ O.b (x*y)) ≤ _ ∧ len (R *ᵥ O.b y) ≤ _
  constructor
  · linarith only [b,c,len_diff (R *ᵥ O.b (x*y)) (R *ᵥ O.b x)]
  · linarith only [b,c',len_sub (R *ᵥ O.b (x*y)) (R *ᵥ O.b x)]

theorem residual_power (h : Overlap S r P) (Z : Slice O d ε) (hx : x ∈ P.dom)
    (res : P.avg (fun s => len ((1-Z.Q) *ᵥ O.b s)^2) ≤ a) :
    len ((1-Z.Q) *ᵥ O.b x) ≤ (r:ℝ)*(√(32*a)+2*ε*A) := by
  let q := fun s => len ((1-Z.Q) *ᵥ O.b s)
  let F := fun s => q s ^2
  have dif (x) (hx : x ∈ S) (y) (hy : y ∈ P.dom) (_ : y*x ∈ P.dom) :
      q x ≤ √(F y) + √(F (y*x)) + ε*A := by
    simp only [F,q,sqrt_sq (len_nn _)]
    exact (residual_pair O Z hy (h.sub hx)).2
  have b (x) (hx : x ∈ S) : q x ≤ √(32*a)+ε*A :=
    (h.compare (fun _ _ => sq_nonneg _) dif hx).trans (add_le_add_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left res (by norm_num))) _)
  refine (h.power_le (by simp [q,O.zero]) b
    (fun _ hu _ hv => (residual_pair O Z hu (h.sub hv)).1) hx).trans_eq ?_
  ring

end BGT.Gap.Power.Ratio
