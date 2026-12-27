/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveProbeRep

/-! The quadratic form of the centered sum measures the deficit in the sampled commutator errors. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Sample

variable {A B R : Type} {n k J h : ℕ}

open Matrix
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {X Y : Matrix I I ℝ} {u : I → ℝ}

variable {M L : Table I}

def energy (M L : Table I) :=
  ∑ i, ∑ j, (front M L i j - back M L i j)^2

theorem energy_eq (p : Frame M) (q : Frame L) :
    vec L ⬝ᵥ ((rep M + (rep M)ᵀ) *ᵥ vec L) = 2*(Fintype.card I:ℝ) - energy M L := by
  have z : energy M L = (∑ i, ∑ j, (front M L i j)^2) +
        (∑ i, ∑ j, (back M L i j)^2) -
        2*(∑ i, ∑ j, front M L i j * back M L i j) := by
    simp only [energy,← sum_add_distrib,Finset.mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [z,front_norm p.rows q.rows,back_norm p q,cross_rep,add_mulVec,dotProduct_add,
    mulVec_transpose,dotProduct_comm (vec L) (vec L ᵥ* rep M),← dotProduct_mulVec]
  ring

theorem sample_energy (U : A → Table I) (p : ∀ x, Frame (U x)) (q : Frame L)
    (f : Fin J → A) :
    vec L ⬝ᵥ (sample (fun i => rep (U i)) f *ᵥ vec L) =
      J * (∑ x, energy (U x) L) - Fintype.card A * (∑ i, energy (U (f i)) L) := by
  have z (i : Fin J) (x : A) :
      vec L ⬝ᵥ (((rep (U (f i)) + (rep (U (f i)))ᵀ) -
               (rep (U x) + (rep (U x))ᵀ)) *ᵥ vec L) =
      energy (U x) L - energy (U (f i)) L := by
    rw [sub_mulVec,dotProduct_sub,energy_eq (p _) q,energy_eq (p _) q]
    ring
  simp only [sample,centered,Matrix.sum_mulVec,dotProduct_sum,z]
  simp only [Finset.sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,← Finset.mul_sum]

omit [DecidableEq I] in
theorem total_energy [Fintype B] (U : A → Table I) (V : B → Table I) :
    error U V = ∑ y, ∑ x, energy (U x) (V y) := by
  unfold error energy
  rw [Finset.sum_comm (f := fun y => fun x =>
    ∑ i, ∑ j, (front (U x) (V y) i j - back (U x) (V y) i j)^2)]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

theorem energy_probes [Nonempty A] [Nonempty I] (U : A → Table I) (p : ∀ x, Frame (U x))
    (h : ℕ) (dyadic : h = 2^k) (dim : (Fintype.card I:ℝ)^2 ≤ 2^h)
    {b : ℝ} (nonneg : 0 ≤ b) (enough : 128*(h:ℝ)^2 ≤ J*b^2) (jp : 0 < J) :
    ∃ f : Fin J → A, ∀ L : Table I, Frame L →
      (∀ i, energy (U (f i)) L ≤ b/2*Fintype.card I) →
      (∑ x, energy (U x) L) ≤ (Fintype.card A:ℝ)*(b*Fintype.card I) := by
  have d : (Fintype.card (I × I):ℝ) ≤ 2^h := by
    rw [Fintype.card_prod,Nat.cast_mul,← pow_two]
    exact dim
  obtain ⟨f,g⟩ := probes (fun i => rep (U i)) (fun i => (p i).action) h dyadic d nonneg enough
  refine ⟨f,?_⟩
  intro L q sm
  have u := g (vec L) (by rw [vec_norm q.rows]; positivity)
  rw [sample_energy _ p q, vec_norm q.rows] at u
  have m := sum_le_sum (s := univ) (fun i _ => sm i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at m
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < J by positivity)
  linarith only [u,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]

end Sample
end Growth.Sieve
