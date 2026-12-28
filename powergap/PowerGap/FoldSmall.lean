/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldToll

/-! Local cover prices on any fine separated family. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace ShortProbes
open Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ}
set_option exponentiation.threshold 25000000

variable {g B w y : ℕ} {centers : Finset (E →L[ℝ] E)}

def cellCost (d t y g m h : ℕ) := ((y*2^h)*(g*m)+(t^3*2^h)*d)*h

theorem cells_from_cover (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ 2^t)
    (dim : finrank ℝ E ≤ n)
    (ks : 1 ≤ q) (slots : 1+B*q ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^q)
    (kn : q ≤ n) (words : m^g ≤ n^6) (enough : (t^3*2^h+3)*(finrank ℝ E)^2 < B^g)
    (steps : 2*(separationIndex g+1) ≤ t) (wp : 1 ≤ w) (wn : 2^h*w ≤ n)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (cover : ∀ U ∈ C^((l+l)*2^(t^16*(2^h*w))), ∃ Z ∈ centers,
      ‖op U - Z‖ ≤ ((2:ℝ)^(t^16*(2^h*w)))⁻¹)
    (size : centers.card ≤ 2^(y*(2^h*w))) (rad : 2*invPower n (100*2^h) ≤ ε) :
    FineCells (C^l) ε (invPower n 300) (2^cellCost (finrank ℝ E) t y g m h) := by
  have tn : t ≤ n := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans lo
  have nn := big.trans tn
  have z : 0 < (2:ℕ)^h := by positivity
  have p : w ≤ 2^h*w := Nat.le_mul_of_pos_left _ z
  have prec := clock_fine big nn hi dim steps (wp.trans p)
  have saved := invPower_mono nn (band_payment big wp h g)
  rw [← invPower_pow n (100*t^10), ← invPower_pow n (100*2^h)] at saved
  rw [← mul_assoc y, pow_mul (2:ℕ) (y*2^h) w] at size
  intro S sub sep X x close
  have near : ∀ U ∈ S, ud U X ≤ invPower n 100 := by
    have a := base_near nn
    rw [inv_scaled] at a
    exact fun U u => (close U u).trans ((two_mul _).symm.trans_le a)
  have dist : UDSeparated S (2*invPower n (100*2^h)) :=
    fun U u V v e => rad.trans_lt (sep U u V v e)
  have s := local_pack nn dim (le_refl 100) ks slots width gain kn words (band_j big hi h)
    enough (steps.trans tn) (p.trans wn) one sym sub (band_length big hi words steps wp h)
    (prec.trans_le saved) cover size (by positivity : 0 < (2:ℕ)^(y*2^h)) wp (sub x) near dist
  unfold cellCost
  rw [pow_mul (2:ℕ) _ h, pow_add, pow_mul (2:ℕ) (y*2^h) (g*m)]
  exact s

end ShortProbes
end BGT.Gap.Power.Rotations
