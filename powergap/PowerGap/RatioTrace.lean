/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioBulk

/-! Clipped dimension with a relative volume budget. The individual and collective penalties each cost two powers of the support, and both are cancelled. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

open Wave
namespace Averaged
variable (F : Averaged W C δ) {θ Z : ℝ}

theorem relative_trace (h : Overlap S r P) (p : 0 ≤ t) (d : δ ≤ C)
    (lp : 0 < l) (room : l+2 ≤ 2*N)
    (th : 0 < θ)
    (cost : 8*(2*(16*(t+1)*C)*((l+1:ℕ):ℝ)*(8*(t+1)*δ)) ≤ θ*a)
    (size : 2 + (6*(t+1))^2 ≤ M) (ha : 0 < a) (fit : M*a ≤ 1) (kp : 1 ≤ k)
    (dim : Fintype.card ι ≤ (Space P N).card)
    (ratio : ((Space P N).card:ℝ) ≤ P.dom.card*Z)
    (up : Z^2*(62+k*M^(k+1)) ≤ exp t)
    (low : 2*Z*(62+k*M^(k+1)) < ((2*a)^(k+1))⁻¹) :
    (clipped ((F.toSource.orbit W.pos le_rfl).triangle P l) th).A.trace < 2*k + 4 := by
  classical
  by_contra! tr
  let O := F.toSource.orbit W.pos le_rfl
  let Q := clipped (O.triangle P l) th
  let T := Space P N
  let U := (univ : Finset (Fin 3)) ×ˢ (T ×ˢ T)
  let b := center F.v (2*(t+1))
  have sm : len b ≤ 6*(t+1) :=
    (center_len F.v (by positivity : 0 < 2*(t+1))).trans_eq (by ring)
  have m : 2 + len b^2 ≤ M :=
    (add_le_add le_rfl (pow_le_pow_left₀ (len_nn _) sm 2)).trans size
  let f (i : Fin 3 × G × G) := F.tests i.1 i.2
  let R := fun g => (Q.rotate (W.act g)).shifted b
  have spread (g : G) (_ : g ∈ T) : (R g).Spread k M :=
    (Q.rotate (W.act g)).spread b (by rwa [Q.rotate_trace]) m
  have mp : 0 < M := by nlinarith only [m,sq_nonneg (len b)]
  let K := 62+(k:ℝ)*M^(k+1)
  have kp' : 0 < K := by unfold K; positivity
  have tp : 1 ≤ (T.card:ℝ) := by
    exact_mod_cast (show 1 ≤ T.card from Finset.card_pos.mpr ⟨1,one_mem_pow W.unit⟩)
  have pp : 0 < (P.dom.card:ℝ) := by exact_mod_cast h.card_pos
  have pos : 0 < (T.card:ℝ) := by linarith
  have charge : 2 * (Fintype.card ι:ℝ) + 20*U.card + (T.card:ℝ)^2*((k:ℝ)*M^(k+1)) ≤
      (T.card:ℝ)^2*K := by
    have u : (U.card:ℝ) = 3*(T.card:ℝ)^2 := by simp [U,sq]
    rw [u]
    unfold K
    nlinarith only [tp,show (Fintype.card ι:ℝ) ≤ T.card by exact_mod_cast dim]
  obtain ⟨x,hx,hq⟩ := test_budget U T f R spread ha mp fit kp charge
  have cap : (T.card:ℝ)^2*K ≤ (P.dom.card:ℝ)^2*exp t := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ratio 2)
      kp'.le).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left up (sq_nonneg _)
  have seen := F.gather h p (v := x) (hx.trans cap)
  obtain ⟨V,sub,sz,small⟩ := F.bulk h p d lp room seen th cost
  have rich : (T.card:ℝ)^2*K < (T.card:ℝ)*V.card*((2*a)^(k+1))⁻¹ := by
    have w : 0 < (V.card:ℝ) := by exact_mod_cast (show 0 < V.card by have := h.card_pos; omega)
    have zp : 0 ≤ Z := nonneg_of_mul_nonneg_right (pos.le.trans ratio) pp
    have d' := ratio.trans (mul_le_mul_of_nonneg_right
      (show (P.dom.card:ℝ) ≤ 2*V.card by exact_mod_cast sz) zp)
    rw [sq,mul_assoc,mul_assoc]
    apply mul_lt_mul_of_pos_left _ pos
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right d' kp'.le)
    rw [show 2*(V.card:ℝ)*Z*K = (V.card:ℝ)*(2*Z*K) by ring]
    exact mul_lt_mul_of_pos_left low w
  obtain ⟨g,hg,large⟩ := hq V sub rich
  have z : a < Q.energy (shift (W.act g).symm *ᵥ (x+b)) := by
    rw [← Q.rotate_energy]
    exact large
  exact z.not_ge (small g hg)

end Averaged

end BGT.Gap.Power.Ratio
