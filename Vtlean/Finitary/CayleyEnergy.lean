import Vtlean.Finitary.CayleyGraph
import Vtlean.Finitary.RegularSeed
import Vtlean.Harmonic

/-!
# Matching the graph energy to the coefficient-space energy

The graph edge averages agree exactly with right-generator averages. In
particular the regular seed's coefficient functions are Lipschitz for the same
weighted graph that supplies the entropy estimates.
-/

namespace Vtlean.Finitary

open scoped lp

variable {G : Type*} [Group G] [DecidableEq G]

theorem cayley_neighborFinset (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    (cayleyVTGraph S hS hsym h1 hgen).neighborFinset x = S.image (x * ·) := by
  apply Finset.coe_injective
  change (↑((cayleyVTGraph S hS hsym h1 hgen).neighborSet_finite x).toFinset : Set G) = _
  rw [Set.Finite.coe_toFinset]
  exact cayley_neighborSet S hsym h1 x

theorem cayley_average_real (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) (u : G → ℝ) :
    (∑ᶠ y, (cayleyVTGraph S hS hsym h1 hgen).ν x y * u y) =
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, u (x * s) := by
  rw [Vtlean.VTGraph.finsum_ν_mul_real_eq_sum, cayley_neighborFinset,
    Finset.sum_image (fun a _ b _ h => mul_left_cancel h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  change cayleyWeight S x (x * s) * u (x * s) = _
  rw [cayleyWeight_generator S x hs]

theorem cayley_localEnergy_real (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) (u : G → ℝ) :
    (cayleyVTGraph S hS hsym h1 hgen).localEnergy (fun y => (u y : ℂ)) x =
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, (u (x * s) - u x) ^ 2 := by
  rw [Vtlean.VTGraph.localEnergy, cayley_average_real]
  simp [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

noncomputable local instance cayleyEnergyRealInner : InnerProductSpace ℝ ℓ²(G, ℂ) :=
  InnerProductSpace.rclikeToReal ℂ ℓ²(G, ℂ)

/-- The seed's quotient norm bounds the actual graph Lipschitz seminorm. -/
theorem regularSeed_graph_lipschitz (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {ε : ℝ} {f : ℓ²(G, ℂ)}
    (hf : RegularSeedProperties S ε f)
    (v : coefficientSpace (realRepresentation (rightRegular (𝕜 := ℂ))) f) :
    let Γ := cayleyVTGraph S hS hsym h1 hgen
    let u := fun x => (coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ))) f v x : ℂ)
    Γ.IsLipschitz u ∧ Γ.lipschitzNormSq u ≤ ‖v‖ ^ 2 := by
  intro Γ u
  have hb (x : G) : Γ.localEnergy u x ≤ ‖v‖ ^ 2 := by
    rw [cayley_localEnergy_real]
    exact (hf.bounds v x).1
  constructor
  · exact ⟨‖v‖ ^ 2, fun _ ⟨x, hx⟩ => hx ▸ hb x⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    exact hb x

/-- The almost-harmonic bound uses the very same graph transition weights. -/
theorem regularSeed_graph_laplacian (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {ε : ℝ} {f : ℓ²(G, ℂ)}
    (hf : RegularSeedProperties S ε f)
    (v : coefficientSpace (realRepresentation (rightRegular (𝕜 := ℂ))) f) (x : G) :
    let Γ := cayleyVTGraph S hS hsym h1 hgen
    let u := coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ))) f v
    |u x - ∑ᶠ y, Γ.ν x y * u y| ≤ ‖v‖ * Real.sqrt (ε / 2) := by
  intro Γ u
  rw [cayley_average_real]
  exact (hf.bounds v x).2

end Vtlean.Finitary
