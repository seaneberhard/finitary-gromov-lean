/- Growth project. 27 December 2026. Apache-2.0.
   Product of two marked laws, following PowerGap.SymLaw. -/
module
public import PowerGap.SymLaw

/-! Convolution with all collisions in the finite support counted with multiplicity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset
open scoped Pointwise
namespace Front

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mulMark (p : Mark E × Mark E) : Mark E :=
  (p.1.1+p.2.1,p.1.2*p.2.2)

variable [DecidableEq (Rot E)]

def jointAtoms (μ ν : Law E) := (μ.atoms ×ˢ ν.atoms).image mulMark

def jointWeight (μ ν : Law E) (i : Mark E) :=
  ∑ p ∈ μ.atoms ×ˢ ν.atoms, if mulMark p = i then μ.mass p.1 * ν.mass p.2 else 0

theorem joint_weighted {V : Type} [AddCommMonoid V] [Module ℝ V]
    (μ ν : Law E) (f : Rot E → V) :
    ∑ i ∈ jointAtoms μ ν, jointWeight μ ν i • f i.2 =
      μ.mean (fun X => ν.mean (fun Y => f (X*Y))) := by
  unfold jointWeight
  simp only [sum_smul]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ μ.atoms ×ˢ ν.atoms, (μ.mass p.1 * ν.mass p.2) • f (mulMark p).2 := by
      refine sum_congr rfl fun p hp => ?_
      simp only [ite_smul,zero_smul,sum_ite_eq,ite_eq_left
        (show mulMark p ∈ jointAtoms μ ν from mem_image_of_mem _ hp)]
    _ = _ := by
      rw [sum_product]
      simp only [Law.mean,smul_sum,mulMark,mul_smul]

def together (μ ν : Law E) : Law E where
  atoms := jointAtoms μ ν
  mass := jointWeight μ ν
  pos := fun _ _ => sum_nonneg fun p hp => by
    split
    · exact mul_nonneg (μ.pos _ (mem_product.mp hp).1) (ν.pos _ (mem_product.mp hp).2)
    exact le_rfl
  total := by simpa only [smul_eq_mul,mul_one,Law.mean_const] using
    joint_weighted μ ν (fun _ => (1:ℝ))

theorem together_eval {V : Type} [AddCommMonoid V] [Module ℝ V]
    (μ ν : Law E) (f : Rot E → V) :
    (together μ ν).mean f = μ.mean (fun X => ν.mean (fun Y => f (X*Y))) :=
  joint_weighted μ ν f

theorem together_words {μ ν : Law E} {D : Finset (Rot E)} {a b : ℕ}
    (h : ∀ x ∈ μ.atoms, x.2 ∈ D^a) (k : ∀ y ∈ ν.atoms, y.2 ∈ D^b) :
    ∀ z ∈ (together μ ν).atoms, z.2 ∈ D^(a+b) := by
  intro z hz
  obtain ⟨⟨x,y⟩,j,rfl⟩ := mem_image.mp (show z ∈ jointAtoms μ ν from hz)
  rw [pow_add]
  exact Finset.mul_mem_mul (h _ (mem_product.mp j).1) (k _ (mem_product.mp j).2)

end Front
end BGT.Gap.Power.Rotations
end
