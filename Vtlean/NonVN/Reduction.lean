import Vtlean.NonVN.Lift
import Vtlean.NonVN.Refine
import Vtlean.NonVN.Shrink

/-!
# The precise interface used by the series induction

Radii are represented by their natural logarithms. No uniformity in a
fixed exponent loss appears. The interface names the local geometric
input and the combinatorial consequences are proved separately.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S T : Finset G} {k : ℕ} {x V C c W : ℝ}

def volume (S : Finset G) (R : ℝ) := log ((ball S R).card : ℝ)

/-- Index i is zero-based, so i.val corresponds to h−1 in the draft. -/
def exponent {k : ℕ} (i : Fin k) : ℝ :=
  1/4 - (i.val : ℝ) / (8*k) - 1 / (13*k)

def scale {k : ℕ} (x : ℝ) (i : Fin k) := exp (exponent i * x)

def potential (S : Finset G) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin k, volume S (scale x i)

def depth (x : ℝ) : ℕ := ⌈log x / log 2⌉₊ + 4

/-- All numbers except the dimension and k are real. Here x=log(R),
V=d*x and W=log(w). The next subgroup is literally N^((s)) in G. -/
structure ReductionData (S : Finset G) (x C c : ℝ) {k : ℕ} (j : Fin k) (D : ℕ) (W : ℝ) where
  N : Subgroup G
  normal : N.Normal
  quotient : letI := normal
             volume (markImage (QuotientGroup.mk' N) S) (exp W) ≤ C * (D : ℝ)^2
  layers : ∀ a < depth x, ∃ U : Finset G, Subgroup.closure (U : Set G) = derived N a ∧
    U ⊆ ball S (exp (2*W))
  T : Finset (derived N (depth x))
  gen : Subgroup.closure (T : Set (derived N (depth x))) = ⊤
  letters : ∀ t ∈ T, (t : G) ∈ ball S (exp (2*W))
  outer : volume T (exp (x - 1000*W)) ≤ volume S (exp x)
  inner : ∀ i : Fin k, volume T (scale (x - 1000*W) i) ≤ volume S (scale x i)
  saving : c * D * x / k ≤ volume S (scale x j) - volume T (scale (x - 1000*W) j)

/-- Only consequences of the December single reduction (lines 291–365).
The local log degree is V/x. The same C may majorize both large constants.
The choices of j and D precede **every** admissible W. -/
def WordReduction (C c : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] (S : Finset G) (x V : ℝ) (k : ℕ),
    Subgroup.closure (S : Set G) = ⊤ → (∀ g ∈ S, g⁻¹ ∈ S) → 1 ∉ S →
    0 < x → x ≤ V → volume S (exp x) ≤ V → (S.card : ℝ) ≤ 10*V →
    (¬ ∀ g, g ∈ ball S (exp (2/5*x))) →
    1 ≤ (k : ℝ) → log (C*(V/x)) ≤ k →
    4*log (C*(2+V)) ≤ x/(4000*k) →
    ∃ (j : Fin k) (D : ℕ), 1 ≤ (D : ℝ) ∧ (D : ℝ) ≤ C*(V/x) ∧
      ∀ W : ℝ, 4*log (C*(2+V)) ≤ W → W ≤ x/(4000*k) →
      Nonempty (ReductionData S x C c j D W)

theorem volume_nonneg (S : Finset G) (R : ℝ) : 0 ≤ volume S R := by
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ (ball S R).card from Finset.card_pos.mpr ⟨1,one_ball _ _⟩)

theorem volume_le {r R : ℝ} (h : ball S r ⊆ ball T R) :
    volume S r ≤ volume T R :=
  Real.log_le_log (card_pos _ _) (Nat.cast_le.mpr (Finset.card_le_card h))

theorem potential_nonneg (S : Finset G) (k : ℕ) (x : ℝ) : 0 ≤ potential S k x :=
  Finset.sum_nonneg (fun _ _ => volume_nonneg _ _)

theorem potential_mono (h : ∀ r, ball S r ⊆ ball T r) :
    potential S k x ≤ potential T k x :=
  Finset.sum_le_sum (fun _ _ => volume_le (h _))

theorem potential_le (hx : 0 ≤ x) (hv : volume S (exp x) ≤ V) :
    potential S k x ≤ k * V := by
  calc
    _ ≤ ∑ _ : Fin k, V := by
      refine Finset.sum_le_sum (fun i _ => (volume_le (ball_mono (Real.exp_le_exp.mpr ?_))).trans hv)
      have h : exponent i ≤ 1 := by
        unfold exponent
        linarith [show (0:ℝ) ≤ (i.val : ℝ) / (8*k) by positivity,
          show (0:ℝ) ≤ 1 / (13*k) by positivity]
      exact mul_le_of_le_one_left hx h
    _ = _ := by simp

theorem ReductionData.potential_drop {j : Fin k} {D : ℕ}
    (r : ReductionData S x C c j D W) :
    c * D * x / k ≤ potential S k x - potential r.T k (x - 1000*W) := by
  unfold potential
  rw [← Finset.sum_sub_distrib]
  exact r.saving.trans (Finset.single_le_sum
    (f := fun i => volume S (scale x i) - volume r.T (scale (x - 1000*W) i))
    (fun i _ => sub_nonneg.mpr (r.inner i)) (Finset.mem_univ j))

/-- Radius costs can be paid locally, so no infinite product or sequence
of choices is needed. -/
theorem ReductionData.splice {j : Fin k} {D : ℕ}
    (r : ReductionData S x C c j D W) (hw : 0 ≤ W) (hwx : 2*W ≤ x)
    (hq : letI := r.normal
          HasSeries (ball (markImage (QuotientGroup.mk' r.N) S) (exp W)))
    (ht : HasSeries (ball r.T (exp (x - 1000*W)))) : HasSeries (ball S (exp x)) := by
  have inst := r.normal
  have h1 := subgroup_lift (derived r.N (depth x)) S r.T (Real.exp_pos _).le
    (Real.exp_pos _).le r.letters ht
  have hcost : exp (2*W) * exp (x - 1000*W) ≤ exp x := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have h2 := derived_refinement r.N (depth x) r.layers
  have h3 := quotient_lift r.N S (exp W) hq
  exact ((h1.mono (ball_mono hcost)).trans (h2.mono (ball_mono (Real.exp_le_exp.mpr hwx)))).trans
    (h3.mono (ball_mono (Real.exp_le_exp.mpr (by linarith))))

end Vtlean.NonVN
