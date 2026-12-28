/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldNear
public import PowerGap.LocalCentral

/-! Packing many nested products using any cover by small operator balls.
The centres may be arbitrary linear maps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Digits
open Finset Real Module ContinuousLinearMap TensorProduct InnerProductSpace Sketch
open scoped Pointwise RealInnerProductSpace commutatorElement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r ε : ℝ} {U V X : Rot E}

variable {c b : ℝ} {I : Type} {w : I → Rot E} {K J L N : ℕ}

theorem available (rp : 0 < r) (small : r ≤ 1/8)
    (room : 4*r*((K*J : ℕ):ℝ) ≤ 1/2) : r ≤ (1-4*r)^(K*J) := by
  have h := one_add_mul_le_pow (show -2 ≤ -(4*r) by linarith) (K*J)
  rw [sub_eq_add_neg]
  exact le_trans (by linarith only [room, small]) h

theorem conditions (hc : 2*ud X 1 ≤ c) (c1 : c ≤ 1) (tiny : c^K * (2*r) ≤ b)
    (bp : 0 < b) (br : b ≤ r) (dim : √(finrank ℝ E:ℝ) * (4*r) ≤ 1)
    (small : r ≤ 1/8) (room : 4*r*((K*J : ℕ):ℝ) ≤ 1/2)
    (letters : ∀ i, ud (w i) 1 ≤ r)
    (sep : ∀ i j, i ≠ j → 3*b ≤ ud (comm X (w i)) (comm X (w j))) :
    Hyp w (comm X) hs (fun x => ud x 1 ≤ 2*r) (b*r) b (1-4*r) K J := by
  have rp := bp.trans_le br
  have r1 : r ≤ 1 := by linarith
  refine ⟨mul_pos bp rp, ?_, bp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_of_le_one_right bp.le r1).trans (br.trans r1)
  · linarith
  · linarith
  · exact mul_le_mul_of_nonneg_left (available rp small room) bp.le
  · simp only [ud, sub_self, norm_zero]
    positivity
  · intro x hx
    exact (op_step hc x).trans ((mul_le_of_le_one_left (ud.nonneg _ _) c1).trans hx)
  · exact fun i _ hu => block_close hc tiny hu br letters i
  · exact fun {_ _ _ _} => first hc c1 tiny bp br dim letters sep
  · exact fun i => hs_shift (w i)
  · exact fun i => hs_after X (w i)
  · exact fun {_ _} => hs_convex X

section
omit [FiniteDimensional ℝ E]
variable [DecidableEq (Rot E)] {C : Finset (Rot E)}

theorem iterate_length (one : 1 ∈ C) (sym : C⁻¹ = C)
    (x : X ∈ C^L) (u : U ∈ C^L) (K : ℕ) :
    ((comm X)^[K]) U ∈ C^(L*4^K) := by
  induction K with
  | zero => simpa using u
  | succ K ih =>
    have l : L ≤ L * 4^K := Nat.le_mul_of_pos_right L (by positivity)
    have x' : X ∈ C^(L*4^K) := pow_subset_pow_right one l x
    rw [Function.iterate_succ_apply', comm, commutatorElement_def]
    refine pow_subset_pow_right one ?_
      (sym_word_mul (sym_word_mul (sym_word_mul x' ih) (sym_word_inv sym x')) (sym_word_inv sym ih))
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem word_length (one : 1 ∈ C) (sym : C⁻¹ = C)
    (x : X ∈ C^L) (letters : ∀ i, w i ∈ C^L) (K J : ℕ) (u : Fin J → I) :
    word w (comm X) K J u ∈ C^(L*(1+4^K)^J) := by
  induction J with
  | zero => exact one_mem_pow one
  | succ J ih =>
    have l : L ≤ L*(1+4^K)^J := Nat.le_mul_of_pos_right L (by positivity)
    have x' : X ∈ C^(L*(1+4^K)^J) := pow_subset_pow_right one l x
    rw [word,block]
    refine pow_subset_pow_right one ?_
      (sym_word_mul (letters (u 0)) (iterate_length one sym x' (ih _) K))
    rw [pow_succ, ← mul_assoc, mul_add, mul_one]
    exact Nat.add_le_add_right l _

end

theorem packing [DecidableEq (Rot E)] [Fintype I]
    {C : Finset (Rot E)} {B : Finset (E →L[ℝ] E)}
    (h : Hyp w (comm X) hs (fun x => ud x 1 ≤ 2*r) (b*r) b (1-4*r) K J)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (x : X ∈ C^L) (letters : ∀ i, w i ∈ C^L)
    (len : L*(1+4^K)^J ≤ N)
    (scale : √(finrank ℝ E:ℝ)*(2*ε) < b*(b*r)^(K*J))
    (cover : ∀ U ∈ C^N, ∃ Y ∈ B, ‖op U - Y‖ ≤ ε) :
    Fintype.card I ^ J ≤ B.card := by
  classical
  let f := word w (comm X) K J
  have exists_center (u : Fin J → I) : ∃ Y : ↥B, ‖op (f u) - Y.val‖ ≤ ε := by
    obtain ⟨Y,hy,hw⟩ := cover (f u)
      (pow_subset_pow_right one len (word_length one sym x letters K J u))
    exact ⟨⟨Y,hy⟩,hw⟩
  choose g hg using exists_center
  rw [← Fintype.card_coe B]
  apply h.size g
  intro u v he
  have h₁ := hg u
  have h₂ := hg v
  rw [he] at h₁
  have t : ud (f u) (f v) ≤ 2*ε := by
    unfold ud
    apply (norm_sub_le_norm_sub_add_norm_sub _ (g v).val _).trans
    rw [norm_sub_rev (g v).val (op (f v)), two_mul]
    exact add_le_add h₁ h₂
  exact lt_of_le_of_lt ((hs_upper _ _).trans
    (mul_le_mul_of_nonneg_left t (sqrt_nonneg _))) scale

end BGT.Gap.Power.Rotations.Digits
