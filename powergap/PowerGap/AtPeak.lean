/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Peak

/-! Controlling marked moments at the translate selected by the score. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks BGT.Gap.Power.Wave

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {N l : ℕ} {A δ L : ℝ} {g : G}

variable (O : Orbit P ι N A δ)

theorem shifted_increment (z : ι → ℝ) (hg : g ∈ P.dom^(2*N))
    {u s : G} (hu : u ∈ P.dom^(2*N)) (hs : s ∈ P.dom) :
    let y := shift (O.act g).symm *ᵥ z;
    -(y ⬝ᵥ O.b (u*s)) - -(y ⬝ᵥ O.b u) = - (z ⬝ᵥ O.U (g*u) *ᵥ O.b s) := by
  have p := O.pos
  dsimp only
  rw [O.add (O.pad hu (by omega)) (O.base hs),dotProduct_add,
    O.act_act hg hu (in_power O.unit hs (by omega)),
    adjoint (O.act g) z (O.U u *ᵥ O.b s)]
  unfold Orbit.U
  ring

theorem shifted_score (lp : 0 < L) (room : l ≤ 2*N)
    {x b : ι → ℝ} (size : len b ≤ 3*L)
    (hg : g ∈ P.dom^(2*N))
    (min : ∀ u ∈ P.dom^(2*N), 0 ≤ -(shift (O.act g).symm *ᵥ (x+b) ⬝ᵥ O.b u))
    (drift : ∀ t ∈ P.dom^(4*N),
      |x ⬝ᵥ O.U t *ᵥ P.meanVec O.b| ≤ L*len (O.U t *ᵥ P.meanVec O.b))
    (short : ∀ t ∈ P.dom^(4*N), ∀ s ∈ P.dom,
      |x ⬝ᵥ O.U t *ᵥ O.b s| ≤ L*len (O.U t *ᵥ O.b s)) :
    Score P (fun u => -(shift (O.act g).symm *ᵥ (x+b) ⬝ᵥ O.b u))
      l (4*L*δ) (4*L*A) := by
  have dp := O.dp
  have ap := O.ap
  refine ⟨by simp [O.zero],O.unit,by positivity,by positivity,
    fun u hu => min u (O.pad hu room),?_,?_⟩
  · intro u hu
    have e (s : G) (hs : s ∈ P.dom) := shifted_increment O (x+b) hg (O.pad hu room) hs
    have a : P.avg (fun s => -((x+b) ⬝ᵥ O.U (g*u) *ᵥ O.b s)) =
        -((x+b) ⬝ᵥ O.U (g*u) *ᵥ P.meanVec O.b) := by
      rw [← P.mean_mulVec,P.dot_mean]
      simpa only [neg_one_mul] using P.mul (-1) (fun s => (x+b) ⬝ᵥ O.U (g*u) *ᵥ O.b s)
    rw [P.congr e,a]
    have q := test_bound size (drift _ (mem_power_le O.unit hg hu (by omega)))
    rw [O.isometry] at q
    exact (neg_le_abs _).trans (q.trans (mul_le_mul_of_nonneg_left O.drift (by positivity)))
  intro u hu s hs
  rw [shifted_increment O (x+b) hg (O.pad hu room) hs,abs_neg]
  have q := test_bound size (short _ (mem_power_le O.unit hg hu (by omega)) _ hs)
  rw [O.isometry] at q
  exact q.trans (mul_le_mul_of_nonneg_left (O.short _ hs) (by positivity))

end BGT.Gap.Power.Test
