/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AbelianChild

/-! Linear-in-dimension metric entropy of an almost commuting family, with explicit error reserves. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [DecidableEq (Rot E)]
open Submodule
variable {P : Submodule ℝ E} {τ ρ g : ℝ}

variable {I : Type} {s : Finset I} {Y : I → Rot E} {σ : ℝ}

variable [Finite I]

theorem NearComm.price_aux (c : NearComm s Y ε) (p : 0 ≤ τ) (small : τ < 1)
    (nn : 0 ≤ δ) (pg : 0 < g) (pa : 0 < a) (size : 1+a ≤ 2^l*a) (q : 4*a ≤ σ)
    (fit : (r:ℝ)^2*(g⁻¹*(8*δ)) ≤ τ) (room : (4*a)^2+2*((r:ℝ)*g) ≤ σ^2)
    (d : finrank ℝ E ≤ m) (cap : m ≤ r) (h : ε+6*(m:ℝ)*τ^2 ≤ δ) :
    cost s (fun i => op (Y i)) (σ+8*(m:ℝ)*τ) ≤ 2^(l*finrank ℝ E) := by
  induction m generalizing E ε with
  | zero =>
    have hard : Rigid s (fun i => op (Y i)) 1 τ := by
      intro P _
      have := P.finrank_add_finrank_orthogonal
      exact Or.inl (by omega)
    have lo : ε ≤ δ := by simpa using h
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero]
    refine rigid_price (ε := δ) hard (fun i hi j hj => (c i hi j hj).trans lo) pg ?_
      pa size ?_ q
    · exact le_trans (by gcongr; omega) fit
    exact le_trans (by gcongr; omega) room
  | succ m ih =>
    have ps : 0 < σ := by linarith only [pa,q]
    by_cases hard : Rigid s (fun i => op (Y i)) 1 τ
    · have lo : ε ≤ δ := le_trans (le_add_of_nonneg_right (by positivity)) h
      have e : (finrank ℝ E:ℝ) ≤ (r:ℝ) := Nat.cast_le.mpr (d.trans cap)
      have y : σ ≤ σ+8*((m+1:ℕ):ℝ)*τ := le_add_of_nonneg_right (by positivity)
      refine rigid_price (ε := δ) hard (fun i hi j hj => (c i hi j hj).trans lo) pg ?_
        pa size ?_ (q.trans y)
      · exact le_trans (by gcongr) fit
      exact le_trans (by gcongr) (room.trans (pow_le_pow_left₀ ps.le y _))
    unfold Rigid at hard
    push Not at hard
    obtain ⟨P,hp,f,gp⟩ := hard
    have k : ∀ i ∈ s, SmallCross P (Y i) τ := hp
    obtain ⟨X,cx,ax⟩ := c.child p small k
    obtain ⟨Z,cz,az⟩ := c.child p small (fun i hi => (k i hi).flip)
    have b : ε+6*τ^2+6*(m:ℝ)*τ^2 ≤ δ := by
      push_cast at h
      linarith only [h]
    have dim := P.finrank_add_finrank_orthogonal
    have px := ih cx (by omega) (by omega) b
    have pz := ih cz (by omega) (by omega) b
    refine (join_cost (σ := σ+8*(m:ℝ)*τ) (by positivity) (by positivity) ?_ ax az).trans ?_
    · push_cast
      linarith
    exact (Nat.mul_le_mul px pz).trans_eq (by rw [← pow_add,← Nat.mul_add,dim])

end Sketch
end BGT.Gap.Power.Rotations
