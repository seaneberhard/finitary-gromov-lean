/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldScore

/-! Greedy selection of logarithmically many short probes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Real ContinuousLinearMap InnerProductSpace Sketch
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X U V Z : Rot E} {p q k m : ℕ} {a b δ ε : ℝ} {A B D : E →L[ℝ] E} {x : E}

variable [FiniteDimensional ℝ E]
variable {G : Type} [Group G] [DecidableEq G] {rep : G →* Rot E} {C : Finset G}

def allowance (d m p q j : ℕ) (δ : ℝ) :=
  (1/2:ℝ)^j * (m*(4*d:ℝ)) + 2*(m*(loss p q (m*δ)*d))

theorem family (pp : 0 < p) (qq : 0 < q) (one : 1 ∈ C) (dp : 0 ≤ δ)
    (small : ∀ Y ∈ C, ∀ Z ∈ C, ce (rep Y) (rep Z) ≤ δ) (j : ℕ) :
    ∃ P ⊆ C^C.card, P.card ≤ j ∧ ∃ T : E →L[ℝ] E, ‖T‖ ≤ 1 ∧
      score C rep p T ≤ allowance (finrank ℝ E) C.card p q j δ ∧
      ∀ (x : E) (a : ℝ), (∀ W ∈ P, ‖op (rep W) x-x‖ ≤ a) →
        ‖T x-x‖ ≤ 2*j*q*a := by
  induction j with
  | zero =>
    refine ⟨∅, empty_subset _, by simp, 1, ?_, ?_, ?_⟩
    · simpa only [map_one] using norm_op (1:Rot E)
    · unfold allowance
      rw [pow_zero, one_mul]
      exact (score_first C rep pp).trans (le_add_of_nonneg_right <| by
        have := loss_nonneg p q (mul_nonneg (Nat.cast_nonneg C.card) dp)
        positivity)
    · intros
      simp
  | succ j ih =>
    obtain ⟨P,sub,c,T,t,u,d⟩ := ih
    obtain ⟨W,w,h⟩ := score_step pp qq one small t
    refine ⟨insert W P, insert_subset w sub, (card_insert_le _ _).trans (Nat.succ_le_succ c),
      smooth q (rep W)*T, maps_mul (smooth_norm qq _) t, ?_, ?_⟩
    · exact h.trans ((add_le_add (div_le_div_of_nonneg_right u (by norm_num : (0:ℝ) ≤ 2))
        le_rfl).trans_eq (by unfold allowance; rw [pow_succ]; ring))
    · intro x a z
      have e := d x a (fun V v => z V (mem_insert_of_mem v))
      apply (norm_sub_le_norm_sub_add_norm_sub _ (smooth q (rep W) x) _).trans
      change ‖smooth q (rep W) (T x) - smooth q (rep W) x‖ + _ ≤ _
      rw [← map_sub,Nat.cast_succ]
      exact (add_le_add ((maps_unit (smooth_norm qq _) _).trans e)
        (smooth_move qq (z W (mem_insert_self _ _)))).trans_eq (by ring)

omit [FiniteDimensional ℝ E] in
theorem word_error {Y : G} (small : ∀ Z ∈ C, ce (rep Z) X ≤ δ) (w : Y ∈ C^k) :
    ce (rep Y) X ≤ k*δ := by
  induction k generalizing Y with
  | zero =>
    rw [pow_zero, Finset.mem_one] at w
    simp [w,ce,ud]
  | succ k ih =>
    rw [pow_succ] at w
    obtain ⟨U,u,V,v,rfl⟩ := mem_mul.mp w
    rw [map_mul, Nat.cast_succ, add_mul, one_mul]
    exact (ce.mul _ _ _).trans (add_le_add (ih u) (small V v))

omit [FiniteDimensional ℝ E] in
theorem error_diff (h : ce U X ≤ δ) (v : ‖op U x-x‖ ≤ ε) :
    ‖op U (op X x-x) - (op X x-x)‖ ≤ δ*‖x‖+2*ε := by
  have c : ‖op U (op X x) - op X (op U x)‖ ≤ δ*‖x‖ := by
    rw [ce,ud,map_mul,map_mul] at h
    exact (le_opNorm (op U*op X-op X*op U) x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have d : ‖op X (op U x-x) - (op U x-x)‖ ≤ 2*ε := by
    exact (norm_sub_le _ _).trans ((add_le_add ((op_iso X _).le.trans v) v).trans_eq
      (two_mul _).symm)
  have e : op U (op X x-x) - (op X x-x) =
      (op U (op X x) - op X (op U x)) + (op X (op U x-x) - (op U x-x)) := by
    rw [map_sub,map_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add c d)

omit [FiniteDimensional ℝ E] in
theorem recover (pp : 0 < p) (g : ‖diff p X * A‖ ≤ 1/2)
    (h : ‖A (op X x-x)-(op X x-x)‖ ≤ a) :
    ‖op X x-x‖ ≤ 4/(p:ℝ)*‖x‖+4*a := by
  let y := op X x-x
  let D := diff p X
  have t : ‖D (A y)‖ ≤ 1/2*‖y‖ :=
    (le_opNorm (D*A) y).trans (mul_le_mul_of_nonneg_right g (norm_nonneg _))
  have c : ‖D y - D (A y)‖ ≤ 2*a := by
    rw [← map_sub]
    exact (diff_bound pp X _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_rev _ _).le.trans h) (by norm_num))
  have s : ‖D y‖ ≤ 2*a+1/2*‖y‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add c t)
  have r : ‖y‖ ≤ 2*a+1/2*‖y‖ + 2/(p:ℝ)*‖x‖ :=
    (norm_le_norm_sub_add y (avg p X y)).trans (add_le_add s (avg_diff pp X x))
  change ‖y‖ ≤ _
  simp only [div_eq_mul_inv] at r ⊢
  linarith only [r]

theorem probes (pp : 0 < p) (qq : 0 < q) (one : 1 ∈ C) (dp : 0 ≤ δ)
    (small : ∀ Y ∈ C, ∀ Z ∈ C, ce (rep Y) (rep Z) ≤ δ)
    (price : allowance (finrank ℝ E) C.card p q k δ ≤ 1/4) :
    ∃ P ⊆ C^C.card, P.card ≤ k ∧
      ∀ (x : E) (a : ℝ), (∀ W ∈ P, ‖op (rep W) x-x‖ ≤ a) →
        ∀ Y ∈ C, ‖op (rep Y) x-x‖ ≤
          4/(p:ℝ)*‖x‖ + 4*(2*k*q*(C.card*δ*‖x‖ + 2*a)) := by
  obtain ⟨P,sub,c,T,_,t,u⟩ := family pp qq one dp small k
  refine ⟨P,sub,c,?_⟩
  intro x a near Y y
  exact recover pp (score_one (t.trans price) y)
    (u _ _ (fun W w => error_diff (word_error (fun Z z => small Z z Y y) (sub w)) (near W w)))

end BGT.Gap.Power.Rotations.ShortProbes
