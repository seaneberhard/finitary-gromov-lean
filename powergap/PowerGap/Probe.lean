/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AtPeak
public import PowerGap.Select
public import PowerGap.Clip

/-! Combining the deterministic simultaneous tests with a walk started
at the highest value of a translated coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks BGT.Gap.Power.Wave

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {N l k : ℕ} {A δ L a B M θ : ℝ} {W : Window P ι N}

variable (F : Source W A δ)

open Classical in
def probes : Finset (ι → ℝ) :=
  {F.v,W.drift F.v} ∪ P.dom.image (W.jump F.v)

theorem count_probes : (probes F).card ≤ 2 + P.dom.card := by
  classical
  unfold probes
  exact (card_union_le _ _).trans (Nat.add_le_add card_le_two card_image_le)

theorem trace_test (p : 0 < θ) (lp : 0 < l) (room : l ≤ 2*N)
    (cost : 2*(4*L*A)*l*(4*L*δ) ≤ θ*a)
    (size : 2 + (3*L)^2 ≤ M) (ha : 0 < a) (fit : M*a ≤ 1) (kp : 1 ≤ k)
    (charge : 2 * (Fintype.card ι:ℝ) + 2*((P.dom^(4*N)).card * ((probes F).card:ℝ))
      + (P.dom^(4*N)).card*((k:ℝ)*M^(k+1)) ≤ B)
    (large : 2 ≤ L) (up : B < exp L) (low : B < ((2*a)^(k+1))⁻¹) :
    (clipped ((F.orbit W.pos le_rfl).triangle P l) p).A.trace < 2*k + 4 := by
  classical
  by_contra! tr
  let O := F.orbit W.pos le_rfl
  let V := O.triangle P l
  let Q := clipped V p
  let T := P.dom^(4*N)
  let U := T ×ˢ probes F
  let v := fun t : G × (ι → ℝ) => W.move t.1 t.2
  let b := center F.v L
  have pL : 0 < L := by linarith
  have sm : len b ≤ 3*L := center_len _ pL
  have m : 2 + len b^2 ≤ M :=
    (add_le_add le_rfl (pow_le_pow_left₀ (len_nn _) sm 2)).trans size
  have c : 2 * (Fintype.card ι:ℝ) + 2*U.card + T.card*((k:ℝ)*M^(k+1)) ≤ B := by
    simpa only [U,T,card_product,Nat.cast_mul] using charge
  obtain ⟨x,hx,hq⟩ := select U T v W.act Q b tr m ha fit kp c large up low
  have linear (t) (ht : t ∈ T) (u) (hu : u ∈ probes F) :
      |x ⬝ᵥ W.move t u| ≤ L*len (W.move t u) :=
    hx (t,u) (mem_product.mpr ⟨ht,hu⟩)
  obtain ⟨g,hg,win⟩ := peak F x pL fun t ht => by
    simpa only [W.move_len] using linear t ht F.v (by simp [probes])
  have s := shifted_score O pL room sm hg win
    (fun t ht => linear t ht (W.drift F.v) (by simp [probes]))
    (fun t ht u hu => linear t ht (W.jump F.v u)
      (mem_union_right _ (mem_image_of_mem _ hu)))
  let y := shift (W.act g).symm *ᵥ (x+b)
  have below : a < Q.energy y := hq g (O.pad hg (by omega : 2*N ≤ 4*N))
  apply (mul_lt_mul_of_pos_left below p).not_ge
  exact (clipped_energy V p y).trans
    ((score_bound O lp (by omega : l ≤ 4*N) y s).trans cost)

end BGT.Gap.Power.Test
