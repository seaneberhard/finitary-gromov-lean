/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Wave

/-! Summing the waves twice produces a vector comparable in norm to
k² times the input, with drift bounded by the original norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Wave
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {n r k j : ℕ} {C : ℝ} {f : ι → ℝ}

variable (W : Window P ι r)

theorem state (sym : P.Symm) (ctrl : P.Controls C) (supp : W.Supported n f)
    (room : n+k ≤ r) (slow : 2*(k:ℝ)*sqrt (C*W.en f) ≤ len f) (hj : j ≤ k) :
    ∃ x y a b : ι → ℝ,
      W.Supported (n+j) x ∧ W.Supported (n+j) y ∧
      W.Supported (n+j) a ∧ W.Supported (n+j) b ∧
      pair W.toMoves x y = W.en f ∧ len (y-f) ≤ j * sqrt (C*W.en f) ∧
      (2:ℝ) • W.drift a = y-x ∧ (2:ℝ) • W.drift b = y-f ∧
      j*len f^2 ≤ 2*(f ⬝ᵥ a) ∧ (j:ℝ)^2*len f^2 ≤ 4*(f ⬝ᵥ b) := by
  induction j with
  | zero =>
    have z : W.Supported (n+0) 0 := by simp [Window.Supported]
    refine ⟨f,f,0,0,supp,supp,z,z,rfl,?_⟩
    simp [drift_zero]
  | succ j ih =>
    obtain ⟨x,y,a,b,hx,hy,ha,hb,e,v,r₁,r₂,c₁,c₂⟩ := ih (by omega)
    let z := step W.toMoves x y
    have e' : pair W.toMoves y z = W.en f := by
      unfold z
      rw [pair_step,pair_comm W sym (W.larger hx (by omega)),e]
    have t := pair_bound W ctrl (W.larger hy (by omega)) z
    rw [e'] at t
    have a' := support_add W ha hy
    have b' := support_add W hb a'
    have close : 2*len (y-f) ≤ len f := by
      have q := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ k by exact_mod_cast (show j ≤ k by omega))
        (sqrt_nonneg (C*W.en f))
      linarith only [q,v,slow]
    have inner : len f ^ 2 ≤ 2*(f ⬝ᵥ y) := by
      have u := (abs_le.mp (dot_le f (y-f))).1
      rw [dotProduct_sub,dot_self] at u
      linarith only [u,mul_le_mul_of_nonneg_left close (len_nn f)]
    have p : (2:ℝ) • W.drift (a+y) = z-y := by
      rw [drift_add,smul_add,r₁,step_diff W.toMoves x y]
      unfold z
      abel
    refine ⟨y,z,a+y,b+(a+y),W.larger hy (by omega),support_step W hx hy (by omega : n+j ≤ r),
      W.larger a' (by omega),W.larger b' (by omega),e',?_,p,?_,?_,?_⟩
    · rw [← sub_add_sub_cancel z y f]
      refine (len_add _ _).trans ?_
      rw [Nat.cast_succ]
      linarith only [v,t]
    · rw [drift_add,smul_add,r₂,p]
      abel
    · rw [Nat.cast_succ,dotProduct_add]
      linarith only [inner,c₁]
    · rw [Nat.cast_succ,dotProduct_add,dotProduct_add]
      linarith only [inner,c₁,c₂,sq_nonneg (len f)]

theorem smooth (sym : P.Symm) (ctrl : P.Controls C) (supp : W.Supported n f)
    (room : n+k ≤ r) (slow : 2*(k:ℝ)*sqrt (C*W.en f) ≤ len f)
    (pos : 0 < len f) :
    ∃ b, W.Supported r b ∧ (k:ℝ)^2 * len f ≤ 4*len b ∧
      4*len (W.drift b) ≤ len f := by
  obtain ⟨_,y,_,b,_,_,_,hb,_,v,_,e,_,c⟩ := state W sym ctrl supp room slow le_rfl
  refine ⟨b,W.larger hb room,?_,?_⟩
  · have low := (abs_le.mp (dot_le f b)).2
    apply le_of_mul_le_mul_right _ pos
    linarith only [c,low]
  · rw [← e] at v
    rw [len_smul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at v
    linarith only [slow,v]

end BGT.Gap.Power.Wave
