/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Block

/-! Normalized displacements from a short vector in a finite permutation
window. The comparison with the escape word controls the cost of normalization. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Wave
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {N r k B w : ℕ} {C δ : ℝ}

structure Source (W : Window P ι r) (C δ : ℝ) where
  v : ι → ℝ
  supp : W.Supported r v
  en : W.en v = 1
  drift : len (W.drift v) ≤ δ
  short : ∀ s ∈ P.dom, len (W.jump v s) ≤ C

variable {W : Window P ι r}

def Source.orbit (F : Source W C δ) (np : 0 < N) (nr : N ≤ r) : Orbit P ι N C δ where
  act := W.act
  b := W.jump F.v
  pos := np
  unit := W.unit
  inv := W.inv
  zero := by rw [Moves.jump,W.on_center F.supp,sub_self]
  cocycle := fun x hx y hy => W.jump_mul F.supp (pow_subset_pow_right W.unit (by omega) hx)
    (pow_subset_pow_right W.unit (by omega) hy)
  short := F.short
  energy := F.en
  drift := F.drift

theorem Source.positive (F : Source W C δ) : 0 < len F.v := by
  have a := W.en_le F.v
  rw [F.en] at a
  nlinarith only [a,len_nn F.v]

variable (W : Window P ι r)

theorem disjoint {f : ι → ℝ} (supp : W.Supported r f)
    {x : G} (hx : x ∈ P.dom^(8*r)) (out : x ∉ P.dom^(2*r)) :
    W.move x f ⬝ᵥ f = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases a : f i = 0
  · rw [a,mul_zero]
  have z : W.move x f i = 0 := by
    rw [Moves.move,Local.Paths.shift_apply]
    by_contra b
    have g := W.exact_move _ hx _ (W.larger supp (by omega) _ b)
    rw [Equiv.apply_symm_apply] at g
    apply out
    have y := mem_power_le W.unit (supp _ a) (inv_power W.inv (supp _ b))
      (by omega : r+r ≤ 2*r)
    rwa [g,mul_inv_cancel_right] at y
  rw [z,zero_mul]

theorem escape (ctrl : P.Controls C) (out : ∃ x ∈ P.dom^(2*r+1), x ∉ P.dom^(2*r))
    {f : ι → ℝ} (supp : W.Supported r f) :
    len f ≤ ((2*r+1:ℕ):ℝ) * sqrt (C * W.en f) := by
  obtain ⟨x,hx,exit⟩ := out
  have p := W.pos
  apply le_trans _ (W.jump_bound ctrl supp (by omega) hx)
  apply le_of_sq_le_sq _ (len_nn _)
  rw [Moves.jump,len_sub_sq,W.disjoint_shift supp hx exit,mul_zero,sub_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem normalized (ctrl : P.Controls C) (cp : 1 ≤ C) (kp : 0 < k)
    (out : ∃ x ∈ P.dom^(2*r+1), x ∉ P.dom^(2*r))
    {f : ι → ℝ} (supp : W.Supported r f) (pos : 0 < len f)
    (slow : (k:ℝ)^2 * len (W.drift f) ≤ len f)
    (cost : ((2*r+1:ℕ):ℝ) * C ≤ (k:ℝ)^2*δ) : Nonempty (Source W C δ) := by
  have ep : 0 < W.en f := by
    refine lt_of_le_of_ne (W.en_nonneg _) ?_
    intro z
    have e := escape W ctrl out supp
    rw [← z,mul_zero,sqrt_zero,mul_zero] at e
    exact pos.not_ge e
  let a := (sqrt (W.en f))⁻¹
  have ap : 0 < a := by unfold a; positivity
  let v := a • f
  obtain ⟨en,d⟩ := W.normalized ep
  have h : W.Supported r v := fun i hi => supp i (fun z => hi (by simp [v,z]))
  refine ⟨⟨v,h,en,?_,?_⟩⟩
  · have e := escape W ctrl out h
    have env : W.en v = 1 := en
    rw [env,mul_one] at e
    have q : sqrt C ≤ C := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [sq_sqrt (by linarith : 0 ≤ C)]
      nlinarith only [cp]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)^2)
    calc
      _ = a * ((k:ℝ)^2 * len (W.drift f)) := by rw [d]; ring
      _ ≤ a * len f := mul_le_mul_of_nonneg_left slow ap.le
      _ = len v := by rw [show v = a • f from rfl,len_smul,abs_of_pos ap]
      _ ≤ _ := e.trans ((mul_le_mul_of_nonneg_left q (by positivity)).trans cost)
  intro s hs
  have m : len (W.jump v s)^2 ≤ C * W.en v := ctrl (fun t => len (W.jump v t)^2) (fun _ _ => sq_nonneg _) s hs
  have env : W.en v = 1 := en
  rw [env,mul_one] at m
  exact le_of_sq_le_sq (m.trans (by nlinarith only [cp])) (by linarith)

theorem source (sym : P.Symm) (ctrl : P.Controls C) (cp : 1 ≤ C)
    (out : ∃ x ∈ P.dom^(2*r+1), x ∉ P.dom^(2*r))
    (p : 0 < B) (kp : 0 < k) (start : 8*(k:ℝ)^2*C ≤ (B:ℝ)^2)
    (room : w*B + k ≤ r) (cap : (P.dom^r).card < 2^w)
    (cost : ((2*r+1:ℕ):ℝ) * C ≤ (k:ℝ)^2*δ) : Nonempty (Source W C δ) := by
  obtain ⟨_,h,a,b⟩ := smoothing W sym ctrl p kp (by linarith) start room cap
  exact normalized W ctrl cp kp out h a b cost

end BGT.Gap.Power.Wave
