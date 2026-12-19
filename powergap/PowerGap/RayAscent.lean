/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayBucket
public import PowerGap.AscentPrecision

/-! Projected scores increase by a factor of at least 1.999 at the cost of squaring the loss of density. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 1200000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}
variable [DecidableEq (Rot E)] {g : Rot E × Rot E → Rot E}
   {s : Finset (Rot E × Rot E)}

theorem ray_ascent [Nontrivial E] {G K : ℕ} (h : a.Nonempty) (far : Apart a r)
    (fine : 2*δ ≤ r) (p : √(dR E)*δ ≤ ε) (ep : 0 < ε)
    (start : 10^6*ε ≤ rayScore P a)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (rayMean P a*op U*adjoint (rayMean P a))‖^2 +
      ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P))
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ)
    (into : ∀ x ∈ a ×ˢ a, g x ∈ c) (k : 0 < K)
    (budget : c.card^2 ≤ G*(a ×ˢ a).card) (pay : 10*G/K ≤ 10*ε) :
    ∃ b ⊆ a, b.Nonempty ∧ c.card ≤ K*b.card ∧
      (1999/1000)*rayScore P a ≤ rayScore P b := by
  have trial := ray_cross_bound h P small ((le_add_of_nonneg_right (sq_nonneg _)).trans mix)
  have cell := ray_bucket far fine p small ((le_add_of_nonneg_left (sq_nonneg _)).trans mix) cl
  let y := (2-1/2000)*rayScore P a
  have yp : 0 ≤ y := by unfold y;linarith only [ep,start]
  have m : y + 10*G/K < 𝔼 x ∈ a ×ˢ a, rayTest P a U x := by
    unfold y
    linarith only [ep,start,pay,trial]
  have bound (Z : Rot E) (_ : Z ∈ c) (ne : (bucket a g Z).Nonempty) :
      (𝔼 x ∈ bucket a g Z, rayTest P a U x) ≤ 10 := by
    have n := (ray_score_le P _).trans (meanScore_le (ne.image Prod.fst))
    have l := (ray_score_le P _).trans (meanScore_le h)
    exact ((cell Z).2.2 ne).trans (by linarith only [n,l,start])
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into k budget yp bound m
  obtain ⟨sub,card,ub⟩ := cell Z
  refine ⟨(bucket a g Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp,start,ep]

variable {A : Type} [Finite A] {i h q j k : ℕ} {big : 600001 ≤ t}
    {S : Finset A} {R : A → Rot E}

theorem Design.ray_step (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card)
    (start : 10^6*invPower t 199200 ≤ rayScore P a)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      (1999/1000)*rayScore P a ≤ rayScore P f := by
  let := Ready.nontrivial p
  obtain ⟨U,hu,m⟩ := ray_middle p d eq (rayMean_small P ne) (rayMean_image P a)
  obtain ⟨g,into,cl⟩ := orbit_round big (Ready.has_one p) (relatives_inv _ _) o hu sub
  have b' : c.card^2 ≤ 2^(2*k)*(a ×ˢ a).card := by
    rw [card_product, two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq c.card).le.trans (Nat.mul_le_mul size size)
  exact ray_ascent ne (fun _ hx _ hy l => o.apart _ (sub hx) _ (sub hy) l)
    (last_room big (t^32)) (score_resolution big (t^32) p.dim) (invPower_pos big _)
    start small m cl into (by positivity) b' (ascent_pay big k)

end Sketch
end BGT.Gap.Power.Rotations
