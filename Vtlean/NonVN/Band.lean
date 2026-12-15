import Vtlean.NonVN.Prefix
import Vtlean.NonVN.Regime

/-!
# The uniform growth theorem from a single spectral band

The band condition contains only projection and directional estimates.
The entropy and word-ball arguments are proved using them.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {C : ℝ}

/-- The analytic selection statement proved by band_selection in Cutoff.lean.
Its formulation separates the spectral estimates from the entropy argument. -/
def BandSelection (C : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] (S : Finset G) (x V : ℝ) (k : ℕ),
    Marking S → Regime C x V k → volume S (exp x) ≤ V → (S.card : ℝ) ≤ 10*V →
    (¬ ∀ g, g ∈ ball S (exp (2/5*x))) →
    ∃ (j : Fin k) (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (p : Compression G (E →L[ℝ] E)) (v : E) (L : ℝ),
      FiniteDimensional ℝ p.space ∧ (p.rank:ℝ) ≤ C*(V/x) ∧
      p.Band S v (scale x j) (factor x k) L
        (C*√(S.card:ℝ)*(V/x)^2/(scale x j * factor x k^4))

theorem packing_of_band (hC : exp 1200000 ≤ C) (hp : BandSelection.{u} C) :
    EvaluationPacking.{u} C (1/400000) := by
  intro G _ S x V k hS hs hne hx hxV hvol hcard hfull hk hlog hwin
  have h : Marking S := Marking.of_not_full hS hs hne hfull
  have hr : Regime C x V k := ⟨hC,hx,hxV,hk,hlog,hwin⟩
  obtain ⟨j,E,_,_,_,p,v,L,hfd,hd,hb⟩ := hp S x V k h hr hvol hcard hfull
  obtain ⟨X,hX,hcount,hsep⟩ := p.values_of_band v h (hr.times j) hvol hr.v1 hr.errors hr.factor_log hb
  exact ⟨j,E,inferInstance,inferInstance,p,v,X,hfd,hb.rank_pos,hd,
    (p.energy_sum v h hb.energy).le,hb.leak,hX,hcount,hsep⟩

theorem nonVN_growth_of_band_and_cyclic {C' : ℝ} (hC : exp 1200000 ≤ C)
    (hp : BandSelection.{u} C) (hC' : 1 ≤ C') (hST : CyclicExtension.{u} C') :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ¬ Group.IsVirtuallyNilpotent G →
        ∀ R : ℝ, 1 ≤ R →
          b * (Real.log R)^2 / (Real.log (Real.exp 1 + Real.log R))^4 ≤
            Real.log ((ball S R).card : ℝ) := by
  have hc : 2001 ≤ C := by linarith [Real.add_one_le_exp 1200000]
  exact nonVN_growth_of_packing_and_cyclic hc (by norm_num)
    (packing_of_band hC hp) hC' hST

end Vtlean.NonVN
