/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveBlockMetric

/-! The commutator estimates on each stable block follow from the operator metric. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace RealBlocks
open Phases Sample Matrix
open scoped Matrix

variable {G I B : Type} [Group G] [Fintype I] [DecidableEq I]
  {u v : I → ℝ} {s : Finset I} {x y z : G} {a b : ℝ}

namespace Motion
variable (F : Motion G I)

theorem displace (x : G) (q : On s v) :
    mag (F.act x *ᵥ v-v) ≤ F.distance s x 1 * mag v := by
  simpa only [F.id,one_mulVec] using F.attains x 1 q

theorem bracket_dist (ok : F.stable s) (x y : G) :
    F.distance s (bracket x y) 1 = F.distance s (x*y) (y*x) := by
  rw [← F.right ok (y*x)]
  unfold bracket
  congr 1 <;> group

theorem bracket_l (ok : F.stable s) (x y : G) :
    F.distance s (bracket x y) 1 ≤ 2 * F.distance s x 1 := by
  rw [F.bracket_dist ok,two_mul]
  have a := F.triangle s (x*y) y (y*x)
  have e : F.distance s (x*y) y = F.distance s x 1 := by simpa using F.right ok y x 1
  have f : F.distance s y (y*x) = F.distance s x 1 := by
    rw [F.flip]; simpa using F.left s y x 1
  rwa [e,f] at a

theorem bracket_r (ok : F.stable s) (x y : G) :
    F.distance s (bracket x y) 1 ≤ 2 * F.distance s y 1 := by
  rw [F.bracket_dist ok,F.flip,← F.bracket_dist ok]
  exact F.bracket_l ok y x

theorem bracket_sq (ok : F.stable s) (x y : G) :
    F.distance s (bracket x y) 1 ≤ 2 * F.distance s x 1 * F.distance s y 1 := by
  rw [F.bracket_dist ok]
  have p := F.distance_nn s x 1
  have q := F.distance_nn s y 1
  refine F.upper (by positivity) ?_
  intro v r
  have w (x y : G) :
      mag (F.act x *ᵥ (F.act y *ᵥ v-v) - (F.act y *ᵥ v-v)) ≤
        F.distance s x 1 * (F.distance s y 1 * mag v) :=
    (F.displace x ((ok y v r).sub r)).trans
      (mul_le_mul_of_nonneg_left (F.displace y r) (F.distance_nn s x 1))
  have eq : F.act (x*y) *ᵥ v - F.act (y*x) *ᵥ v =
      (F.act x *ᵥ (F.act y *ᵥ v-v) - (F.act y *ᵥ v-v)) -
      (F.act y *ᵥ (F.act x *ᵥ v-v) - (F.act x *ᵥ v-v)) := by
    rw [F.compose,F.compose,mulVec_sub,mulVec_sub]
    abel
  rw [eq]
  exact (mag_sub _ _).trans ((add_le_add (w x y) (w y x)).trans (le_of_eq (by ring)))

def system (Q : B → Finset I) (ok : ∀ i, F.stable (Q i)) : Blocks G B where
  dev i x := F.distance (Q i) x 1
  nn i x := F.distance_nn (Q i) x 1
  first i := F.bracket_l (ok i)
  second i := F.bracket_r (ok i)
  square i := F.bracket_sq (ok i)

end Motion
end RealBlocks
end Growth.Sieve
