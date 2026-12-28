/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldCenter

/-! Iteration over successive squarings of the initial radius.
The covering and word length hypotheses stay fixed throughout. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Sketch
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {A C D P Q : Finset (Rot E)} {U V W : Rot E}
  {ξ η ε ρ σ τ : ℝ} {k m n d t : ℕ} {l s : List (Rot E × Rot E)}

variable [FiniteDimensional ℝ E]
variable {S : Finset (Rot E)} {J B H K N l₀ j R h : ℕ}
variable {F : Finset (E →L[ℝ] E)}

theorem local_pack (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n)
    (low : 100 ≤ K) (ks : 1 ≤ k) (slots : 1+B*k ≤ m)
    (width : m ≤ n) (gain : 32*n^3 ≤ 2^k) (kn : k ≤ n)
    (words : m^H ≤ n^6) (dyad : 4*n^(12*(K*2^h)) ≤ 2^j)
    (enough : (j+3)*(finrank ℝ E)^2 < B^H)
    (step : 2*(separationIndex H+1) ≤ n) (length : J ≤ n)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (letters : S ⊆ C^l₀)
    (len : ((l₀+l₀)+(l₀+l₀))*m^H*(1+4^(2*(separationIndex H+1)))^J ≤ R)
    (scale : √(finrank ℝ E:ℝ)*(2*ε) <
      invPower n (K*2^h) ^ (separationIndex H+1+(separationIndex H+2)*(2*(separationIndex H+1)*J)))
    (cover : ∀ U ∈ C^R, ∃ Y ∈ F, ‖op U - Y‖ ≤ ε)
    (size : F.card ≤ N^J) (np : 1 ≤ N) (jp : 0 < J)
    (v : V ∈ C^l₀) (close : ∀ U ∈ S, ud U V ≤ invPower n K)
    (sep : UDSeparated S (2*invPower n (K*2^h))) :
    S.card ≤ (N^(H*m)*2^(j*finrank ℝ E))^h := by
  induction h generalizing K S V with
  | zero =>
    rw [pow_zero]
    rw [pow_zero, mul_one] at sep
    apply card_le_one.mpr
    intro U u W w
    by_contra ne
    exact (sep U u W w ne).not_ge (calc
      ud U W ≤ ud U V + ud V W := ud.tri _ _ _
      _ ≤ invPower n K + invPower n K :=
        add_le_add (close U u) ((ud.symm V W).trans_le (close W w))
      _ = _ := (two_mul _).symm)
  | succ h ih =>
    rcases S.eq_empty_or_nonempty with eq|ne
    · simp [eq]
    obtain ⟨D,sub,dist,mesh⟩ := ud.net S (invPower_pos big (2*K)).le
    have le : K ≤ K*2^(h+1) := Nat.le_mul_of_pos_right _ (by positivity)
    have dy : 4*n^(12*K) ≤ 2^j :=
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega : 0 < n)
        (Nat.mul_le_mul_left 12 le))).trans dyad
    have u := centered_step big dim low ks slots width gain kn words dy enough step length
      one sym (subset_trans sub letters) len
      (scale.trans_le (pow_le_pow_left₀ (invPower_pos big _).le (invPower_mono big le) _))
      cover size np jp v (fun U x => close U (sub x)) dist
    obtain ⟨b,sh,W,w,near⟩ := large_record (p := fun X Y => ud X Y ≤ invPower n (2*K)) ne mesh
    have shift : K*2^(h+1) = (2*K)*2^h := by rw [pow_succ]; ring
    rw [shift] at dyad scale sep
    have count := ih (K:=2*K) (S:=b) (V:=W) (by omega) dyad
      (subset_trans sh.1 letters) scale (letters (sub w)) near
      (fun X x Y y diff => sep X (sh.1 x) Y (sh.1 y) diff)
    rw [pow_succ']
    exact sh.2.2.trans (Nat.mul_le_mul u count)

end BGT.Gap.Power.Rotations.ShortProbes
