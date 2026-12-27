/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTracePack

/-! An explicit exclusion of long lists of weakly commuting matrix families. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

variable {j k m : ℕ}

theorem no_clouds [Nonempty I] (A : Fin t → Type) [∀ i, Fintype (A i)]
    (U : ∀ i, A i → Table I) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 2*(b+2*a) < c^2) (many : 2 < (t:ℝ)*c^2)
    (budget : (Fintype.card I:ℝ) ≤ k*a)
    (jk : 0 < j) (scale : (k:ℝ) ≤ (j:ℝ)^2*c)
    (localCap : ∀ i, LocalBound (U i) (27*c) m)
    (large : ∀ i, 2 * (m * radix k j ^ k) < Fintype.card (A i))
    (mass : ∀ i, trace (rowGram (U i)) ≤ Fintype.card I)
    (diag : ∀ i, pair (rowGram (U i)) (rowGram (U i)) ≤ Fintype.card I)
    (off : ∀ i s, i < s → error (U i) (U s) ≤ b*Fintype.card I) : False := by
  choose V w h p using fun i => rich (U i) hc ha (localCap i) (mass i) budget jk scale (large i)
  refine no_long_list (fun i => rowGram (V i)) hc.le
    (show 0 ≤ b + 2*a by positivity) small many h (fun i => ((w i).gram (w i)).trans (diag i)) ?_
  intro i s hs
  refine (control (V i) (V s)).trans ?_
  have e := ((w i).comm (w s)).trans (off i s hs)
  linarith only [e,p i,p s]

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq I]

def Orthogonal (X : Table I) : Prop :=
  ∀ i j, (∑ y, X i y * X j y) = if i = j then 1 else 0

def scaleBy (u : ℝ) (X : A → Table I) : A → Table I := fun a i j => u * X a i j

theorem gram_unit {u : ℝ} {X : A → Table I}
    (unit : (Fintype.card A:ℝ) * u^2 = 1) (h : ∀ a, Orthogonal (X a)) (i j : I) :
    rowGram (scaleBy u X) i j = if i = j then 1 else 0 := by
  have r (a : A) (k : I) :
      scaleBy u X a i k * scaleBy u X a j k = u^2 * (X a i k * X a j k) := by
    unfold scaleBy
    ring
  simp only [rowGram, r, ← Finset.mul_sum, fun a => h a i j, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc,mul_comm (u^2),unit,one_mul]

theorem gram_total {u : ℝ} {X : A → Table I}
    (unit : (Fintype.card A:ℝ) * u^2 = 1) (h : ∀ a, Orthogonal (X a)) :
    trace (rowGram (scaleBy u X)) ≤ Fintype.card I ∧
      pair (rowGram (scaleBy u X)) (rowGram (scaleBy u X)) ≤ Fintype.card I := by
  simp [trace, pair, gram_unit unit h]

omit [DecidableEq I] in
theorem scale_distance {u : ℝ} (X : A → Table I)
    (unit : (Fintype.card A:ℝ) * u^2 = 1) (x y : A) :
    (Fintype.card A:ℝ) * pair (scaleBy u X x - scaleBy u X y) (scaleBy u X x - scaleBy u X y)
      = pair (X x-X y) (X x-X y) := by
  simp only [pair, Pi.sub_apply, scaleBy, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_sub, ← pow_two,mul_pow,← mul_assoc,unit,one_mul,pow_two]

omit [DecidableEq I] in
theorem scale_error (X : A → Table I) (Y : B → Table I) (u v : ℝ) :
    error (scaleBy u X) (scaleBy v Y) = (u*v)^2 * error X Y := by
  have l (a i b j) : front (scaleBy u X a) (scaleBy v Y b) i j =
      (u*v)*front (X a) (Y b) i j := by
    rw [front,front,Finset.mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    unfold scaleBy
    ring
  have r (a i b j) : back (scaleBy u X a) (scaleBy v Y b) i j =
      (u*v)*back (X a) (Y b) i j := by
    rw [back,back,Finset.mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    unfold scaleBy
    ring
  simp only [error, l, r, ← mul_sub, mul_pow, Finset.mul_sum]

end Growth.Sieve
