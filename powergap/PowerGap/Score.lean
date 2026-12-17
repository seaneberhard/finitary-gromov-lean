/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import GrowthGap.WalkTriangle

/-! A walk started at a maximum. Up to time l the score loss is
nonnegative, so its small mean controls the second moment of a marked
increment. No lower bound for the probability of an individual path enters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {N l j : ℕ} {A δ D J : ℝ}

structure Score (P : Law G) (f : G → ℝ) (l : ℕ) (D J : ℝ) : Prop where
  zero : f 1 = 0
  unit : 1 ∈ P.dom
  dp : 0 ≤ D
  jp : 0 ≤ J
  nonneg : ∀ x ∈ P.dom^l, 0 ≤ f x
  drift : ∀ x ∈ P.dom^l, P.avg (fun s => f (x*s) - f x) ≤ D
  short : ∀ x ∈ P.dom^l, ∀ s ∈ P.dom, |f (x*s) - f x| ≤ J

variable {f : G → ℝ}

theorem Score.first (h : Score P f l D J) (hj : j ≤ l) :
    (P.walk j).avg f ≤ j*D := by
  induction j with
  | zero => simp [h.zero]
  | succ j ih =>
    rw [P.walk_last]
    have b (x : G) (hx : x ∈ (P.walk j).dom) :
        P.avg (fun s => f (x*s)) ≤ f x + D := by
      rw [P.walk_dom] at hx
      have a := h.drift x (pow_subset_pow_right h.unit (by omega : j ≤ l) hx)
      rw [P.sub,P.const] at a
      linarith only [a]
    refine ((P.walk j).mono b).trans ?_
    rw [Law.add,Law.const,Nat.cast_succ]
    linarith only [ih (by omega)]

theorem Score.second (h : Score P f l D J) (hj : j < l) :
    (P.walk j).avg (fun x => P.avg (fun s => (f (x*s)-f x)^2)) ≤
      2*J*l*D := by
  have b (x : G) (hx : x ∈ (P.walk j).dom) (s : G) (hs : s ∈ P.dom) :
      (f (x*s)-f x)^2 ≤ J*(f (x*s)+f x) := by
    rw [P.walk_dom] at hx
    have a := pow_subset_pow_right h.unit hj.le hx
    have u := h.nonneg _ a
    have v := h.nonneg _ (mem_power_le h.unit hx (in_power h.unit hs (le_refl 1)) (by omega))
    rw [← sq_abs,sq]
    exact mul_le_mul (h.short x a s hs) (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_nonneg _) h.jp
  refine ((P.walk j).mono fun x hx => P.mono (b x hx)).trans ?_
  simp_rw [P.mul,P.add,P.const,Law.mul,Law.add]
  rw [← P.walk_last]
  have a := h.first hj.le
  have c := h.first (show j+1 ≤ l from hj)
  have d := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hj : (j:ℝ)+1 ≤ l) h.dp
  rw [Nat.cast_add,Nat.cast_one] at c
  calc
    _ ≤ J*((l:ℝ)*D + l*D) := mul_le_mul_of_nonneg_left
      (by linarith only [a,c,d,h.dp]) h.jp
    _ = _ := by ring

variable (O : Orbit P ι N A δ)

theorem triangle_bound (lp : 0 < l) {B : ℝ} (bp : 0 ≤ B)
    {F : (ι → ℝ) → ℝ} (zero : F 0 = 0)
    (cap : ∀ j < l, (O.marked P j).avg F ≤ B) :
    (O.triangle P l).avg F ≤ B := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(l:ℝ)^2)
  rw [O.triangle_avg P l zero]
  have row (i : ℕ) (hi : i ∈ range l) :
      (∑ j ∈ range (i+1), (O.marked P j).avg F) ≤ l*B := by
    have v := mem_range.mp hi
    refine (sum_le_sum fun j hj =>
      cap j (by have := mem_range.mp hj; omega)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) bp
  refine (sum_le_sum row).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  nlinarith only [mul_nonneg (sq_nonneg (l:ℝ)) bp]

theorem score_bound (lp : 0 < l) (room : l ≤ 4*N)
    (y : ι → ℝ) (h : Score P (fun x => -(y ⬝ᵥ O.b x)) l D J) :
    (O.triangle P l).avg (fun v => (y ⬝ᵥ v)^2) ≤ 2*J*l*D := by
  have q := h.dp
  have p := h.jp
  refine triangle_bound O lp (by positivity) (by simp) fun j hj => ?_
  rw [O.marked_avg]
  refine le_trans (le_of_eq ?_) (h.second hj)
  apply (P.walk j).congr
  intro x hx
  apply P.congr
  intro s hs
  rw [P.walk_dom] at hx
  rw [O.add (O.pad hx (hj.le.trans room)) (O.base hs),dotProduct_add]
  ring

end BGT.Gap.Power.Test
