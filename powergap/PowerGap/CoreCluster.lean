/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreCover

/-! A trace cluster is covered with a single phase record and a square-dimensional record. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] [Finite I]

omit [FiniteDimensional ℝ E] [Nontrivial E] [Finite I] in
theorem CoreGuard.subset {T : Finset I} (p : CoreGuard D J H m S R) (g : T ⊆ S) :
    CoreGuard D J H m T R := by
  obtain ⟨C,h,b⟩ := p
  exact ⟨C,fun _ x _ y => h _ (g x) _ (g y),b⟩

theorem CoreGuard.phase (p : CoreGuard D J H m S R) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε ((2:ℝ)^l)⁻¹ ((2:ℝ)^q)⁻¹ H m r) (le : 10*((2:ℝ)^q)⁻¹ ≤ δ)
    (high : ∀ i ∈ S, EarlyOrbit D J H 1 (V⁻¹*R i) ∧ 1/100 < bias J (V⁻¹*R i)) :
    price S R δ ≤ 2^((l+3)*2+(q+3)*((160*r)*(160*r))) := by
  rcases eq_empty_or_nonempty S with e|ne
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  let Y := fun i => V⁻¹*R i
  have ex (i : I) : ∃ u : ℂ, i ∈ S → ‖u‖ = 1 ∧
      NearOn (Y i) (scaleMatrix J u) r ((2:ℝ)^l)⁻¹ := by
    by_cases h : i ∈ S
    · obtain ⟨u,w⟩ := NearOn.arc s (high i h).1 b z.powers z.nn z.tiny z.few z.scale z.room
        (high i h).2
      exact ⟨u,fun _ => w⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose u y using ex
  have fee := unit_family_cost S u (fun i hi => (y i hi).1.le) l
  rw [Complex.finrank_real_complex] at fee
  obtain ⟨T,h,_,c,f⟩ := select_data ne z.scale fee (fun i => op (R i)) δ
  rw [pow_add]
  refine c.trans (Nat.mul_le_mul_left _ ((p.subset h).charge s b z le ?_))
  have low (i) (hi : i ∈ T) : 1-bias J (Y i) ≤ ε^2 :=
    b.upper _ ((high i (h hi)).1.mem (by decide) z.powers) (high i (h hi)).2
  intro i hi j hj
  rw [show (R i)⁻¹ * R j = (Y i)⁻¹ * Y j by unfold Y; group]
  refine ⟨bias_step s z.nn z.tiny (by rw [bias_reverse s]; exact low i hi) (low j hj),?_⟩
  exact (y i (h hi)).2.translate (y j (h hj)).2 s (f i hi j hj)

theorem CoreGuard.cluster (p : CoreGuard D J H m S R) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε ((2:ℝ)^l)⁻¹ ((2:ℝ)^q)⁻¹ H m r) (le : 10*((2:ℝ)^q)⁻¹ ≤ δ)
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ n) :
    price S R δ ≤ n * 2^((l+3)*2+(q+3)*((160*r)*(160*r))) := by
  obtain ⟨C,inside,access⟩ := p
  rcases eq_empty_or_nonempty S with e|ne
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  let score := fun i j => bias J ((R i)⁻¹*R j)
  have sym (i j) : score i j = score j i := by
    rw [show score i j = bias J ((R i)⁻¹*R j) from rfl,← bias_reverse s,
      mul_inv_rev,inv_inv]
  have self (i) (_ : i ∈ S) : 1/50 ≤ score i i := by
    simp only [score,inv_mul_cancel,bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
    norm_num
  have bound (T : Finset I) (t : T ⊆ S)
      (g : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → score i j < 1/50) : T.card ≤ n :=
    cap T t fun i hi j hj e =>
      b.small ((access.one z.steps (inside i (t hi) j (t hj))).mem (by decide) z.powers) z.nn z.tiny (g i hi j hj e)
  obtain ⟨T,h,j,hj,c,u⟩ := score_cluster S ne (fun i => op (R i)) δ score (1/50)
    sym self bound
  have p : CoreGuard D J H m S R := ⟨C,inside,access⟩
  refine c.trans (Nat.mul_le_mul_left _ ((p.subset h).phase (V := R j) s b z le ?_))
  intro i hi
  exact ⟨access.one z.steps (inside j hj i (h hi)),
    (by norm_num : (1:ℝ)/100 < 1/50).trans_le (u i hi)⟩

end Sketch
end BGT.Gap.Power.Rotations
