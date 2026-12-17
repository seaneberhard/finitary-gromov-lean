/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Wave

/-! A taper on a block of shells in which the volume increases by at
most a factor two. This initial vector starts the finite wave at low energy. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Wave
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {n r b k : ℕ} {s : G}

variable (W : Window P ι r)

def mark (b j : ℕ) (i : ι) := if W.loc i ∈ P.dom^(b+j) then (1:ℝ) else 0

def ramp (b k : ℕ) (i : ι) := ∑ j ∈ range k, mark W b j i

theorem ramp_support (b k : ℕ) : W.Supported (b+k) (ramp W b k) := by
  intro i hi
  by_contra out
  apply hi
  exact sum_eq_zero fun j hj => ite_eq_right fun hx =>
    out (pow_subset_pow_right W.unit (by have := mem_range.mp hj; omega : b+j ≤ b+k) hx)

theorem slide (room : b+k ≤ r) (hs : s ∈ P.dom) (i : ι) :
    W.move s (ramp W b k) i ≤ ramp W b k i + 1 := by
  have p := W.pos
  have each (j : ℕ) (hj : j ∈ range k) :
      mark W b j ((W.act s).symm i) ≤ mark W b (j+1) i := by
    have le : b+j ≤ 8*r := by have := mem_range.mp hj; omega
    unfold mark
    split
    · rename_i h
      have e := W.exact_move s (W.letter hs (by omega)) _
        (pow_subset_pow_right W.unit le h)
      rw [Equiv.apply_symm_apply] at e
      have z : W.loc i ∈ P.dom^(b+(j+1)) := by
        rw [e,← add_assoc,pow_succ']
        exact mul_mem_mul hs h
      rw [ite_eq_left z]
    split <;> norm_num
  rw [Moves.move,Local.Paths.shift_apply]
  unfold ramp
  apply (sum_le_sum each).trans
  have a := sum_range_succ' (fun j => mark W b j i) k
  rw [sum_range_succ] at a
  have l : 0 ≤ mark W b 0 i := by unfold mark; split <;> norm_num
  have u : mark W b k i ≤ 1 := by unfold mark; split <;> norm_num
  linarith only [l,u,a]

theorem ramp_jump (room : b+k ≤ r) (hs : s ∈ P.dom) (i : ι) :
    (W.jump (ramp W b k) s i)^2 ≤ 1 := by
  have a := slide W room hs i
  have q := W.inverse (W.larger (ramp_support W b k) room) _ hs
  have v := slide W room (W.inv _ hs) ((W.act s).symm i)
  have e := congrFun q i
  rw [Moves.move,Local.Paths.shift_apply] at e
  rw [e] at v
  have lower : ramp W b k i ≤ W.move s (ramp W b k) i + 1 := by
    rwa [Moves.move,Local.Paths.shift_apply]
  rw [Moves.jump,Pi.sub_apply]
  nlinarith only [a,lower]

theorem jump_support (room : b+k ≤ r) (hs : s ∈ P.dom) :
    W.Supported (b+k) (W.jump (ramp W b k) s) := by
  intro i hi
  by_contra out
  have h : ramp W b k i = 0 := by
    by_contra bad
    exact out (ramp_support W b k i bad)
  rw [Moves.jump,Pi.sub_apply,h,sub_zero,Moves.move,Local.Paths.shift_apply] at hi
  apply hi
  have p := W.pos
  refine sum_eq_zero fun j hj => ite_eq_right fun hx => out ?_
  have lt := mem_range.mp hj
  have e := W.exact_move s (W.letter hs (by omega)) _
    (pow_subset_pow_right W.unit (by omega : b+j ≤ 8*r) hx)
  rw [Equiv.apply_symm_apply] at e
  rw [e]
  exact mem_power_le W.unit (W.letter hs (le_refl 1)) hx (by omega)

theorem ramp_en (room : b+k ≤ r) :
    W.en (ramp W b k) ≤ ((P.dom^(b+k)).card:ℝ) := by
  refine P.le fun s hs => ?_
  let J := univ.filter (fun i => W.loc i ∈ P.dom^(b+k))
  let v := W.jump (ramp W b k) s
  have sz : J.card ≤ (P.dom^(b+k)).card := card_le_card_of_injOn W.loc
    (fun i hi => (mem_filter.mp hi).2) W.inj.injOn
  rw [len_sq]
  calc
    _ = ∑ i ∈ J, v i ^ 2 := by
      refine (sum_subset (subset_univ J) fun i hi out => ?_).symm
      have z : v i = 0 := by
        by_contra ne
        exact out (mem_filter.mpr ⟨hi,jump_support W room hs i ne⟩)
      change v i ^ 2 = 0
      rw [z]; norm_num
    _ ≤ ∑ _ ∈ J, (1:ℝ) := sum_le_sum fun i _ => ramp_jump W room hs i
    _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr sz

theorem ramp_mass (room : b+k ≤ r) :
    ((P.dom^b).card:ℝ)*(k:ℝ)^2 ≤ len (ramp W b k)^2 := by
  let z := fun x => W.act x W.center
  have eq (x) (hx : x ∈ P.dom^b) : W.loc (z x) = x := by
    rw [show W.loc (z x) = _ from W.exact_move x
      (pow_subset_pow_right W.unit (by omega : b ≤ 8*r) hx) W.center
      (by rw [W.center_eq]; exact one_mem_pow W.unit),W.center_eq,mul_one]
  have inj : Set.InjOn z (P.dom^b : Finset G) := fun x hx y hy e =>
    (eq x hx).symm.trans ((congrArg W.loc e).trans (eq y hy))
  have flat x (hx : x ∈ P.dom^b) : ramp W b k (z x) = (k:ℝ) := by
    have one j : mark W b j (z x) = 1 := by
      unfold mark
      rw [eq x hx,ite_eq_left (pow_subset_pow_right W.unit (Nat.le_add_right b j) hx)]
    simp [ramp,one]
  rw [len_sq]
  calc
    _ = ∑ _ ∈ P.dom^b, (k:ℝ)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ i ∈ (P.dom^b).image z, (ramp W b k i)^2 := by
      rw [sum_image inj]
      exact sum_congr rfl fun x hx => by rw [flat x hx]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end BGT.Gap.Power.Wave
