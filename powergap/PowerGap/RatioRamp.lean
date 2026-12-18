/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioWave
public import PowerGap.Source

/-! A small relative volume is enough for a slowly varying compactly supported wave. We reserve one step for a final uniform average. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open Wave

theorem relative_block (cap : (S^(w*B+1)).card < 2^w*S.card) :
    ∃ b, b+B ≤ w*B+1 ∧ (S^(b+B)).card ≤ 2*(S^b).card := by
  by_contra! bad
  have grow (j : ℕ) (hj : j ≤ w) : 2^j*S.card ≤ (S^(j*B+1)).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : j*B+1+B = (j+1)*B+1 := by ring
      have a := bad (j*B+1)
        (by rw [e]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _)
      rw [e] at a
      rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans a.le
  exact cap.not_ge (grow w le_rfl)

theorem Overlap.smooth_wave (h : Overlap S r P) (W : Window P ι N)
    (ctrl : (r:ℝ)^2*128 ≤ C) (p : 0 < B) (kp : 0 < k)
    (cost : 8*(k:ℝ)^2*C ≤ (B:ℝ)^2)
    (room : w*B+1+k+1 ≤ N) (cap : (P.dom^N).card < 2^w*P.dom.card) :
    ∃ g, W.Supported (N-1) g ∧ 0 < len g ∧ (k:ℝ)^2 * len (W.drift g) ≤ len g := by
  have v := lt_of_le_of_lt (card_le_card
    (pow_subset_pow_right W.unit (by omega : w*B+1 ≤ N))) cap
  obtain ⟨b,hb,q⟩ := relative_block v
  have cp : 0 ≤ C := by linarith only [ctrl,sq_nonneg (r:ℝ)]
  obtain ⟨pos,slow⟩ := Wave.initial W (by omega : b+B ≤ N) p q cp cost
  obtain ⟨g,supp,low,small⟩ := Ratio.smooth W h.sym h ctrl (ramp_support W b B)
    (by omega : b+B+k ≤ N) slow pos
  have gp : 0 < 4 * len g := lt_of_lt_of_le (by positivity) low
  refine ⟨g,W.larger supp (by omega),by linarith only [gp],?_⟩
  linarith only [low,mul_le_mul_of_nonneg_left small (sq_nonneg (k:ℝ))]

theorem Overlap.word (h : Overlap S r P) (W : Window P ι N) (ctrl : (r:ℝ)^2*128 ≤ C)
    (hf : W.Supported N f) (hn : n ≤ 4*N) (hx : x ∈ P.dom^n) :
    len (W.jump f x) ≤ (n:ℝ) * √(C * W.en f) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hx
    simp [hx,Moves.jump,W.on_center hf]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨y,hy,s,hs,rfl⟩ := mem_mul.mp hx
    rw [W.jump_mul hf (pow_subset_pow_right W.unit (by omega : n ≤ 4*N) hy)
      (W.letter hs (by omega)),Nat.cast_succ,add_mul,one_mul]
    refine (len_add _ _).trans (add_le_add (ih (by omega) hy) ?_)
    rw [W.move_len]
    exact Real.le_sqrt_of_sq_le (h.jump W ctrl hf hs)

theorem Overlap.escape (h : Overlap S r P) (W : Window P ι N)
    (ctrl : (r:ℝ)^2*128 ≤ C) (hf : W.Supported N f)
    (out : ∃ x ∈ P.dom^(2*N+1), x ∉ P.dom^(2*N)) :
    len f ≤ ((2*N+1:ℕ):ℝ) * √(C * W.en f) := by
  obtain ⟨x,hx,exit⟩ := out
  have p := W.pos
  apply le_trans _ (h.word W ctrl hf (by omega) hx)
  apply le_of_sq_le_sq _ (len_nn _)
  rw [Moves.jump,len_sub_sq,W.disjoint_shift hf hx exit,mul_zero,sub_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

end BGT.Gap.Power.Ratio
