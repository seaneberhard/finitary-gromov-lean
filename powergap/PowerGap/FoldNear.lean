/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldHS
public import PowerGap.FoldData

/-! Commutator contraction and separation of distinct first letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Digits
open Finset Real Module ContinuousLinearMap TensorProduct InnerProductSpace Sketch
open scoped Pointwise RealInnerProductSpace commutatorElement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r ε : ℝ} {U V X : Rot E}

variable {c b : ℝ} {I : Type} {w : I → Rot E} {K J : ℕ}

section
omit [FiniteDimensional ℝ E]

theorem op_rel (U V : Rot E) : ud U V = ‖rel U V‖ := by
  rw [← ud.left U⁻¹, inv_mul_cancel, ud.symm]
  simp only [ud, rel, map_one]

theorem op_comm (X U V : Rot E) :
    ud (comm X U) (comm X V) ≤ 2*ud X 1 * ud U V := by
  rw [op_rel (comm X U), rel_eq, op_right, op_left, op_rel U]
  let A := rel U V
  have e : act X A - A = (op X-1)*A*op X⁻¹ + A*(op X⁻¹-1) := by
    rw [act, sub_mul, one_mul, sub_mul, mul_sub, mul_one]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  rw [op_right]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_
  have p (W : Rot E) : ‖op W-1‖ = ud W 1 := by rw [ud,map_one]
  have i : ud X⁻¹ 1 = ud X 1 := by rw [← ud.inv X⁻¹ 1, inv_inv, inv_one]
  rw [p, p, i]
  change ud X 1*‖A‖ + ‖A‖*ud X 1 = 2 * ud X 1 * ‖A‖
  ring

theorem comm_one (X : Rot E) : comm X 1 = 1 := by
  simp [comm, commutatorElement_def]

theorem op_step (hc : 2*ud X 1 ≤ c) (U : Rot E) : ud (comm X U) 1 ≤ c*ud U 1 := by
  have h := op_comm X U 1
  rw [comm_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right hc (ud.nonneg _ _))

theorem op_iterate (hc : 2*ud X 1 ≤ c) (K : ℕ) (U : Rot E) :
    ud (((comm X)^[K]) U) 1 ≤ c^K * ud U 1 := by
  have c0 : 0 ≤ c := (mul_nonneg (by norm_num) (ud.nonneg X 1)).trans hc
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (op_step hc _).trans (mul_le_mul_of_nonneg_left ih c0)

theorem tail (hc : 2*ud X 1 ≤ c) (tiny : c^K * (2*r) ≤ b)
    (uw : ud U 1 ≤ 2*r) (i : I) :
    ud (block w (comm X) K i U) (w i) ≤ b := by
  have c0 : 0 ≤ c := (mul_nonneg (by norm_num) (ud.nonneg X 1)).trans hc
  unfold block
  rw [← ud.left (w i)⁻¹, inv_mul_cancel_left, inv_mul_cancel]
  exact (op_iterate hc K U).trans
    ((mul_le_mul_of_nonneg_left uw (pow_nonneg c0 _)).trans tiny)

theorem block_close (hc : 2*ud X 1 ≤ c) (tiny : c^K * (2*r) ≤ b)
    (uw : ud U 1 ≤ 2*r) (br : b ≤ r) (letters : ∀ i, ud (w i) 1 ≤ r) (i : I) :
    ud (block w (comm X) K i U) 1 ≤ 2*r :=
  (ud.tri _ (w i) 1).trans <|
    (add_le_add ((tail hc tiny uw i).trans br) (letters i)).trans_eq (two_mul r).symm

theorem op_contract (hc : 2*ud X 1 ≤ c) (c1 : c ≤ 1) (U V : Rot E) :
    ud (comm X U) (comm X V) ≤ ud U V :=
  (op_comm X U V).trans (mul_le_of_le_one_left (ud.nonneg _ _) (hc.trans c1))

theorem first_op (hc : 2*ud X 1 ≤ c) (c1 : c ≤ 1) (tiny : c^K * (2*r) ≤ b)
    (sep : ∀ i j, i ≠ j → 3*b ≤ ud (comm X (w i)) (comm X (w j)))
    {i j : I} (ne : i ≠ j) (hu : ud U 1 ≤ 2*r) (hv : ud V 1 ≤ 2*r) :
    b ≤ ud (comm X (block w (comm X) K i U)) (comm X (block w (comm X) K j V)) := by
  let A := block w (comm X) K i U
  let B := block w (comm X) K j V
  have l : ud (comm X (w i)) (comm X A) ≤ b := by
    rw [ud.symm]
    exact (op_contract hc c1 _ _).trans (tail hc tiny hu i)
  have r' : ud (comm X B) (comm X (w j)) ≤ b :=
    (op_contract hc c1 _ _).trans (tail hc tiny hv j)
  have z := (sep i j ne).trans
    ((ud.tri _ (comm X A) _).trans
      (add_le_add l ((ud.tri _ (comm X B) _).trans (add_le_add le_rfl r'))))
  change b ≤ ud (comm X A) (comm X B)
  linarith only [z]

end

theorem hs_ball (dim : √(finrank ℝ E:ℝ) * (4*r) ≤ 1)
    (hu : ud U 1 ≤ 2*r) (hv : ud V 1 ≤ 2*r) : hs U V ≤ 1 := by
  have h : ud U V ≤ 4*r := by
    rw [ud.symm V 1] at hv
    exact (ud.tri _ 1 _).trans ((add_le_add hu hv).trans_eq (by ring))
  exact (hs_upper _ _).trans ((mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans dim)

theorem first (hc : 2*ud X 1 ≤ c) (c1 : c ≤ 1) (tiny : c^K * (2*r) ≤ b)
    (bp : 0 < b) (br : b ≤ r) (dim : √(finrank ℝ E:ℝ) * (4*r) ≤ 1)
    (letters : ∀ i, ud (w i) 1 ≤ r)
    (sep : ∀ i j, i ≠ j → 3*b ≤ ud (comm X (w i)) (comm X (w j)))
    {i j : I} (ne : i ≠ j) (hu : ud U 1 ≤ 2*r) (hv : ud V 1 ≤ 2*r) :
    Bound (comm X) hs (b*r) b (1-4*r) 0
      (block w (comm X) K i U) (block w (comm X) K j V) := by
  have h := first_op hc c1 tiny sep ne hu hv
  have e := hs_ball dim (block_close hc tiny hu br letters i)
    (block_close hc tiny hv br letters j)
  simp only [Bound, pow_zero, mul_one]
  exact ⟨(h.trans (op_contract hc c1 _ _)).trans (hs_op _ _),
    (mul_le_of_le_one_right bp.le e).trans (h.trans (hs_op _ _))⟩

end BGT.Gap.Power.Rotations.Digits
