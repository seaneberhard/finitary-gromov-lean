/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinRows

/-! Sums of squared entries and the two Gram matrices of a real array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

def energy (f : A → ℝ) : ℝ := ∑ x, (f x)^2

def area (T : A → B → ℝ) : ℝ := ∑ a, energy (T a)

def pair (T : A → C → ℝ) (U : B → C → ℝ) (a : A) (b : B) : ℝ :=
  ∑ c, T a c * U b c

def mass (T : A → C → ℝ) := area (pair T T)

theorem ep (f : A → ℝ) : 0 ≤ energy f := sum_nonneg fun _ _ => sq_nonneg _

theorem ap (T : A → B → ℝ) : 0 ≤ area T := sum_nonneg fun _ _ => ep _

theorem mp (T : A → B → ℝ) : 0 ≤ mass T := ap _

theorem area_flip (T : A → B → ℝ) : area (flip T) = area T := by
  unfold area energy
  exact sum_comm

theorem energy_equiv (e : A ≃ B) (f : A → ℝ) (g : B → ℝ)
    (k : ∀ a, f a = g (e a)) : energy f = energy g :=
  Fintype.sum_equiv e _ _ (fun a => by rw [k])

theorem area_equiv {T : A → B → ℝ} {U : C → D → ℝ}
    (e : A ≃ C) (w : B ≃ D) (k : ∀ a b, T a b = U (e a) (w b)) : area T = area U :=
  Fintype.sum_equiv e _ _ (fun a => energy_equiv w _ _ (k a))

theorem mass_equiv {T : A → B → ℝ} {U : C → D → ℝ}
    (e : A ≃ C) (w : B ≃ D) (k : ∀ a b, T a b = U (e a) (w b)) : mass T = mass U :=
  area_equiv e e fun a c => Fintype.sum_equiv w _ _ (fun b => by rw [k,k])

theorem pair_area (T : A → C → ℝ) (U : B → C → ℝ) :
    area (pair T U) =
      ∑ i, ∑ j, pair (flip T) (flip T) i j * pair (flip U) (flip U) i j := by
  let f (x : A × B) (y : C × C) := T x.1 y.1 * U x.2 y.1 * (T x.1 y.2 * U x.2 y.2)
  have h := sum_comm (s := univ) (t := univ) (f := f)
  simp only [Fintype.sum_prod_type,f] at h
  simp only [area,energy,pair,flip,sq,sum_mul_sum]
  rw [h]
  simp only [mul_mul_mul_comm (T _ _) (U _ _) (T _ _) (U _ _)]

theorem mass_flip (T : A → B → ℝ) : mass (flip T) = mass T := by
  unfold mass
  rw [pair_area T T]
  simp only [area,energy,sq]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
