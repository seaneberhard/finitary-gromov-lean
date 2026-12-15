import Vtlean.NonVN.Diffusion

/-!
# The real radius for a Lipschitz cutoff
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {C x V w : ℝ} {k : ℕ} {S : Finset G}

/-- The radius increment is real. There is no extra cost for rounding. -/
theorem small_doubling (hv : volume S (exp x) ≤ V)
    (hw : 0 < w) (hw' : countStep V*(2*w) ≤ exp x) :
    ∃ R : ℝ, 0 ≤ R ∧ R+2*w ≤ countStep V*(2*w) ∧
      ((ball S (R+2*w)).card : ℝ) ≤ 2*((ball S R).card : ℝ) := by
  by_contra! hn
  have hlow (i : ℕ) (hi : i ≤ countStep V) :
      (2:ℝ)^i ≤ ((ball S ((i:ℝ)*(2*w))).card : ℝ) := by
    induction i with
    | zero =>
      simpa only [pow_zero] using (show (1:ℝ) ≤ (ball S ((↑(0:ℕ):ℝ)*(2*w))).card by
        exact_mod_cast Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,pow_succ']
      apply le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
      apply le_of_lt
      apply hn _ (by positivity)
      have hs : (i:ℝ)+1 ≤ countStep V := by exact_mod_cast hi
      nlinarith [mul_le_mul_of_nonneg_right hs hw.le]
  have hbad := (hlow _ le_rfl).trans (Nat.cast_le.mpr (Finset.card_le_card (ball_mono hw')))
  exact (countStep_volume hv).not_ge (by exact_mod_cast hbad)

theorem cutoff_width (h : Regime C x V k) :
    ∃ w : ℝ, 1 ≤ w ∧ countStep V*(2*w) ≤ exp (2/5*x)/4 ∧
      4 < exp (-(7/10)*x)*w^2 := by
  have hx := h.xpos
  have hp : 0 < (countStep V:ℝ) := by unfold countStep; positivity
  let w := exp (2/5*x)/(8*countStep V)
  have hcnt : 32*(countStep V:ℝ) ≤ factor x k :=
    le_trans (by linarith [countStep_le h.vpos.le,h.v1]) (h.v_le.trans h.factor_base)
  have hfe : factor x k ≤ exp (x/20) :=
    le_trans (le_self_pow₀ (by linarith [h.factor_big]) (by norm_num : (2:ℕ) ≠ 0)) h.factor_time
  have hw : 1 ≤ w := by
    apply (one_le_div (by positivity : 0 < 8*(countStep V:ℝ))).mpr
    exact le_trans (by linarith) (exp_le_exp.mpr (by linarith : x/20 ≤ 2/5*x))
  refine ⟨w,hw,?_,?_⟩
  · unfold w
    field_simp
    linarith
  · have hlt : 4*(8*countStep V:ℝ)^2 < exp (x/20)^2 := by
      have he := pow_le_pow_left₀ (by positivity) (hcnt.trans hfe) 2
      nlinarith
    unfold w
    rw [div_pow,←mul_div_assoc,lt_div_iff₀ (by positivity),←exp_nat_mul,←exp_add]
    rw [←exp_nat_mul] at hlt
    push_cast at hlt ⊢
    ring_nf at hlt ⊢
    exact hlt

theorem cutoff_radius (h : Regime C x V k) (hv : volume S (exp x) ≤ V) :
    ∃ R w : ℝ, 0 ≤ R ∧ 1 ≤ w ∧ R+2*w ≤ exp (2/5*x)/4 ∧
      4 < exp (-(7/10)*x)*w^2 ∧ ((ball S (R+2*w)).card:ℝ) ≤ 2*(ball S R).card := by
  obtain ⟨w,hw,hw',hη⟩ := cutoff_width h
  have hsize : exp (2/5*x)/4 ≤ exp x :=
    le_trans (div_le_self (exp_pos _).le (by norm_num)) (exp_le_exp.mpr (by linarith [h.xpos]))
  obtain ⟨R,hR,hR',hd⟩ := small_doubling hv (by linarith : 0 < w) (hw'.trans hsize)
  exact ⟨R,w,hR,hw,hR'.trans hw',hη,hd⟩

end Vtlean.NonVN
