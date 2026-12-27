/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveBlockVector

/-! Operator distance restricted to a stable coordinate space is a bi-invariant gauge. -/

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

def bounds (s : Finset I) (x y : G) : Set ℝ :=
  {r | 0 ≤ r ∧ ∀ v, On s v → mag (F.act x *ᵥ v - F.act y *ᵥ v) ≤ r*mag v}

def distance (s : Finset I) (x y : G) := sInf (F.bounds s x y)

theorem easy (s : Finset I) (x y : G) : 2 ∈ F.bounds s x y := by
  refine ⟨by norm_num,fun v _ => (mag_sub _ _).trans ?_⟩
  rw [F.iso,F.iso,two_mul]

theorem upper (pos : 0 ≤ a)
    (f : ∀ v, On s v → mag (F.act x *ᵥ v - F.act y *ᵥ v) ≤ a*mag v) :
    F.distance s x y ≤ a :=
  csInf_le ⟨0,fun _ h => h.1⟩ (show a ∈ F.bounds s x y from ⟨pos,f⟩)

theorem distance_nn (s : Finset I) (x y : G) : 0 ≤ F.distance s x y :=
  le_csInf ⟨2,F.easy s x y⟩ (fun _ hr => hr.1)

theorem attains (x y : G) (q : On s v) :
    mag (F.act x *ᵥ v - F.act y *ᵥ v) ≤ F.distance s x y * mag v := by
  rcases (mag_nn v).eq_or_lt with h|h
  · have u := (F.easy s x y).2 v q
    rw [← h,mul_zero] at u ⊢
    exact u
  rw [← div_le_iff₀ h]
  exact le_csInf ⟨2,F.easy s x y⟩
    (fun _ hr => (div_le_iff₀ h).mpr (hr.2 _ q))

theorem distance_id (s : Finset I) (x : G) : F.distance s x x = 0 := by
  refine le_antisymm (F.upper le_rfl ?_) (F.distance_nn _ _ _)
  intro v _
  simp [mag]

theorem flip (s : Finset I) (x y : G) : F.distance s x y = F.distance s y x := by
  have l (x y : G) : F.distance s x y ≤ F.distance s y x := by
    refine F.upper (F.distance_nn _ _ _) ?_
    intro v q
    simpa only [neg_sub] using
      (show mag (-(F.act y *ᵥ v-F.act x *ᵥ v)) ≤ F.distance s y x*mag v by
        rw [mag_neg]; exact F.attains y x q)
  exact le_antisymm (l x y) (l y x)

theorem triangle (s : Finset I) (x y z : G) :
    F.distance s x z ≤ F.distance s x y + F.distance s y z := by
  refine F.upper (add_nonneg (F.distance_nn _ _ _) (F.distance_nn _ _ _)) ?_
  intro v q
  rw [add_mul]
  exact (mag_triangle _ _ _).trans (add_le_add (F.attains x y q) (F.attains y z q))

theorem left (s : Finset I) (p x y : G) : F.distance s (p*x) (p*y) = F.distance s x y := by
  have eq (v : I → ℝ) :
      mag (F.act (p*x) *ᵥ v - F.act (p*y) *ᵥ v) =
      mag (F.act x *ᵥ v - F.act y *ᵥ v) := by
    rw [F.compose,F.compose,← mulVec_sub,F.iso]
  simp only [distance,bounds,eq]

theorem right (ok : F.stable s) (p x y : G) : F.distance s (x*p) (y*p) = F.distance s x y := by
  have l (p x y : G) : F.distance s (x*p) (y*p) ≤ F.distance s x y := by
    refine F.upper (F.distance_nn _ _ _) ?_
    intro v q
    have u := F.attains x y (ok p v q)
    rw [F.iso] at u
    rw [F.compose,F.compose]
    exact u
  exact le_antisymm (l _ _ _) (by simpa using l p⁻¹ (x*p) (y*p))

def gauge (ok : F.stable s) : Gauge G where
  d := F.distance s
  self := F.distance_id s
  symm := F.flip s
  triangle := F.triangle s
  left := F.left s
  right := F.right ok

def ambient := F.gauge F.whole

end Motion
end RealBlocks
end Growth.Sieve
