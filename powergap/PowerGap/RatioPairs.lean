/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioMotion

/-! Passing from average control of a translated vector to control of each jump and of the two consecutive wave states. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open Wave
namespace Overlap
variable (h : Overlap S r P) (W : Window P ι N)
include h

theorem shifted (hf : W.Supported N f) (g : ι → ℝ) (hx : x ∈ P.dom) :
    len (W.jump f x)^2 ≤ (r:ℝ)^2*32*Wave.pair W.toMoves f g := by
  let q := fun z => len (W.jump f z)
  let F := fun z => len (W.move z f - g)^2
  have z : q 1 = 0 := by simp [q,Moves.jump,W.on_center hf]
  have dif (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ P.dom) (_ : b*a ∈ P.dom) :
      q a ≤ √(F b) + √(F (b*a)) + 0 := by
    have e : W.move b (W.jump f a) = (W.move (b*a) f-g)-(W.move b f-g) := by
      rw [W.compose hf (W.letter hb (by have := W.pos; omega))
        (W.letter (h.sub ha) (by have := W.pos; omega)),sub_sub_sub_cancel_right]
      simp only [Moves.move,Moves.jump,mulVec_sub]
    unfold F q
    rw [← W.move_len b (W.jump f a),e,sqrt_sq (len_nn _),sqrt_sq (len_nn _),add_zero,add_comm]
    exact len_sub _ _
  have base (a : G) (ha : a ∈ S) : q a ≤ √(32*P.avg F) := by
    simpa only [add_zero] using h.compare (fun _ _ => sq_nonneg _) dif ha
  have step (a : G) (ha : a ∈ P.dom) (b : G) (hb : b ∈ S) : q (a*b) ≤ q a + q b + 0 := by
    unfold q
    rw [W.jump_mul hf (W.letter ha (by have := W.pos; omega))
      (W.letter (h.sub hb) (by have := W.pos; omega)),add_zero]
    exact (len_add _ _).trans_eq (by rw [W.move_len])
  have out := h.power_le z base step hx
  have p : 0 ≤ P.avg F := P.ge fun _ _ => sq_nonneg _
  rw [add_zero] at out
  refine (pow_le_pow_left₀ (len_nn _) out 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 32*P.avg F),mul_assoc]
  exact le_rfl

theorem wave_pair (cap : (r:ℝ)^2*128 ≤ C) (hf : W.Supported N f) (g : ι → ℝ) :
    len (f-g) ≤ √(C*Wave.pair W.toMoves f g) := by
  obtain ⟨y,hy,_,size,_⟩ := h.pair (fun z _ => sq_nonneg (len (W.move z f-g))) h.letters.unit
  have shift := h.shifted W hf g hy
  have a : len (f-g) ≤ len (W.move y f-g) + len (W.jump f y) := by
    have e := len_sub (W.move y f-g) (W.jump f y)
    rw [Moves.jump,show W.move y f-g-(W.move y f-f) = f-g by abel] at e
    exact e
  have b : (r:ℝ)^2*32*2+16 ≤ C := by
    have p : (1:ℝ) ≤ r := by exact_mod_cast h.pos
    nlinarith only [p,cap]
  have pos : 0 ≤ Wave.pair W.toMoves f g := P.ge fun _ _ => sq_nonneg _
  change len (W.move y f-g)^2 ≤ 8*Wave.pair W.toMoves f g at size
  apply Real.le_sqrt_of_sq_le
  apply (pow_le_pow_left₀ (len_nn _) a 2).trans
  linarith only [mul_le_mul_of_nonneg_right b pos,shift,size,
    sq_nonneg (len (W.move y f-g)-len (W.jump f y))]

theorem jump (cap : (r:ℝ)^2*128 ≤ C) (hf : W.Supported N f) (hx : x ∈ P.dom) :
    len (W.jump f x)^2 ≤ C*W.en f := by
  refine (h.shifted W hf f hx).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [cap,sq_nonneg (r:ℝ)]
    : (r:ℝ)^2*32 ≤ C) (W.en_nonneg f)

end Overlap

end BGT.Gap.Power.Ratio
