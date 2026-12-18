/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrderTuple

/-! Finite entropy of separated tuples on the torus by rounding both real coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {C : Type} {M : ℕ} {x y : ℝ} {z w : ℂ}

def binNum (M : ℕ) (x : ℝ) := ⌊(x+1)*(128*M)⌋₊

theorem bin_small (u : |x| ≤ 1) (M : ℕ) : binNum M x < 256*M+1 := by
  have a : 0 ≤ x+1 := by linarith [(abs_le.mp u).1]
  apply (Nat.floor_lt (mul_nonneg a (by positivity : (0:ℝ) ≤ 128*M))).mpr
  push_cast
  nlinarith only [(abs_le.mp u).2,Nat.cast_nonneg (α := ℝ) M]

theorem bin_close (u : |x| ≤ 1) (v : |y| ≤ 1) (e : binNum M x = binNum M y) :
    128*(M:ℝ)*|x-y| < 1 := by
  have low (z : ℝ) (h : |z| ≤ 1) :
      (binNum M z : ℝ) ≤ (z+1)*(128*M) :=
    Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp h).1]) (by positivity))
  have high (z : ℝ) : (z+1)*(128*M) < (binNum M z : ℝ)+1 := Nat.lt_floor_add_one _
  have a := low x u
  have b := high x
  rw [e] at a b
  rw [← abs_of_nonneg (show 0 ≤ (128:ℝ)*M by positivity),← abs_mul,abs_lt]
  constructor <;> linarith only [a,b,low y v,high y]

def encode (M : ℕ) (x : C → ℂ) (i : C) := (binNum M (x i).re,binNum M (x i).im)

def Apart (M : ℕ) (x y : C → ℂ) := ∃ i, 1 ≤ 32 * (M:ℝ) * ‖x i-y i‖

instance : Std.Symm (Apart (C := C) M) where
  symm _ _ h := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,by rwa [norm_sub_rev]⟩

theorem encode_close (u : ‖z‖ = 1) (v : ‖w‖ = 1)
    (r : binNum M z.re = binNum M w.re) (i : binNum M z.im = binNum M w.im) :
    32 * (M:ℝ)*‖z-w‖ < 1 := by
  have a := bin_close ((Complex.abs_re_le_norm _).trans u.le)
    ((Complex.abs_re_le_norm _).trans v.le) r
  have b := bin_close ((Complex.abs_im_le_norm _).trans u.le)
    ((Complex.abs_im_le_norm _).trans v.le) i
  have c := Complex.norm_le_abs_re_add_abs_im (z-w)
  rw [Complex.sub_re,Complex.sub_im] at c
  linarith only [a,b,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) M)]

def binCount (M k : ℕ) := ((256*M+1)*(256*M+1))^k

theorem count_bins [Fintype C] (S : Finset (C → ℂ)) (u : ∀ x ∈ S, ∀ i, ‖x i‖ = 1)
    (sep : (S : Set (C → ℂ)).Pairwise (Apart M)) :
    S.card ≤ binCount M (Fintype.card C) := by
  let a := range (256*M+1)
  let T := Fintype.piFinset (fun _ : C => a ×ˢ a)
  have h : T.card = binCount M (Fintype.card C) := by
    simp [T,Fintype.card_piFinset,a,binCount]
  rw [← h]
  apply card_le_card_of_injOn (encode M)
  · intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_product.mpr ⟨mem_range.mpr (bin_small ((Complex.abs_re_le_norm _).trans
      (u x hx i).le) _),mem_range.mpr (bin_small ((Complex.abs_im_le_norm _).trans
      (u x hx i).le) _)⟩
  intro x hx y hy e
  by_contra ne
  obtain ⟨i,g⟩ := sep hx hy ne
  exact g.not_gt (encode_close (u x hx i) (u y hy i)
    (congrArg Prod.fst (congrFun e i)) (congrArg Prod.snd (congrFun e i)))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
