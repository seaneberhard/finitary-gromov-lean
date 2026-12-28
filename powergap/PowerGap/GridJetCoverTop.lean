/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverMesh

/-! A simultaneous bound on the off-diagonal columns in a scaled jet norm. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type} [Fintype σ]

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (Controlled mismatch)

structure Estimates (w : σ → ℂ) (S : Finset σ) (r L A J p : ℕ) (P R : Poly) : Prop where
  one : eval w P = 1
  center : eval w R = 1
  same : P-R ∈ (atPoint w)^(J+1)
  degree : (P.totalDegree:ℝ) ≤ totalDegreeCost r L A J S.card p
  cost : mass P ≤ totalMass S.card J L
  local_bound : ∀ t, CostRange r L A J S.card t → GridBudget S.card L p t →
    mass (zoom w t R) ≤ Real.exp 1 * 2 * Real.exp 1

variable {w : σ → ℂ} {m : σ → σ} {S : Finset σ} {r L A J : ℕ} {ε : ℝ}

theorem simultaneous (cw : Controlled r w ε) (hw : Paired m w S)
    (rl : r ≤ L) (ap : 0 < A) (k : 0 < S.card)
    (room : 8*((Fintype.card σ:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ))
    (budget : S.card ≤ A^2*J) (p : ℕ) :
    ∃ (P R : Poly) (V : (σ → ℂ) → Poly), Estimates w S r L A J p P R ∧
      (∀ z : σ → ℂ, P-V z ∈ (atPoint z)^(J+1)) ∧
      ∀ (α : Type) (z : α → σ → ℂ) (F : Finset α) (ord : α → ℕ), Distinct z S F →
        (∀ a ∈ F, ord a ≤ L) → (∀ a ∈ F, Controlled (ord a) (z a) ε) →
        (∀ a ∈ F, Paired m (z a) S) → (∀ a ∈ F, 0 < (mismatch w (z a) S).card) →
        ∀ t, CostRange r L A J S.card t → GridBudget S.card L p t →
          ∑ a ∈ F, mass (zoom (z a) t (V (z a))) ≤ error S.card J A L := by
  obtain ⟨P,R,hp,hr,same,d,h,loc,away⟩ := pointwise cw hw rl ap k room budget
  let M := mesh w S L p
  have lp := cw.pos.trans_le rl
  have v : eval w M = 1 := mesh_one w cw.unit lp _ _
  refine ⟨P*M,R*M,representative P M J, ⟨?_,?_,?_,?_,?_,?_⟩,repr_ok P M J,?_⟩
  · rw [map_mul,hp,v,one_mul]
  · rw [map_mul,hr,v,one_mul]
  · rw [← sub_mul]
    exact Ideal.mul_mem_right _ _ same
  · have de : ((P*M).totalDegree:ℝ) ≤ (P.totalDegree:ℝ) + ↑(S.card*(p*(16*L))) := by
      exact_mod_cast (totalDegree_mul P M).trans (Nat.add_le_add_left
        (mesh_degree w S L p) P.totalDegree)
    exact de.trans (add_le_add_left d _)
  · exact (mass_mul _ _).trans ((mul_le_of_le_one_right (mass_nonneg _)
      (mesh_mass w cw.unit lp S p)).trans h)
  · intro t good b
    rw [map_mul]
    exact (mass_mul _ _).trans (mul_le_mul (loc t good) (mesh_center cw.unit lp b)
      (mass_nonneg _) (by positivity))
  · intro α z F ord inject sl cz hz dif t good b
    have orders : Orders z S F L ord := ⟨fun a ha => (cz a ha).pos,sl,
      fun a ha i _ => (cz a ha).root i⟩
    refine repr_total cw.unit b inject orders ?_
    intro a ha
    exact (away _ (sl a ha) _ (cz a ha) (hz a ha) (dif a ha)).imp_right (fun h => h t good)

end Growth.ScalarGrid.Row

end
