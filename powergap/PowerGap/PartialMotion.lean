/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MomentBudget

/-! An induction statement uniform in the index type, its cardinality and the chosen orthonormal coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 1200000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

structure Admissible (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (V : Rot E) : Prop where
  left : J * op V = op V * J
  right : K * op V = op V * K
  fix : ∀ x ∈ Q, V x = x

def UniformMove (b : OrthonormalBasis D ℝ E) (s : Finset A) (U : A → Rot E)
    (V : Rot E) (t i h q : ℕ) : Prop :=
  ∀ {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F), Fintype.card I ≤ q →
    ∀ X : F, ‖X‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε →
    (tower t 109076)^q*ε ≤ scalarTrack t i h*tower t 109189 →
    (∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ ε) →
    ‖X - liftRot b c V X‖ ≤ tensorLoss t q

theorem tail_card {I : Type} [Fintype I] [DecidableEq I] (j : I) :
    Fintype.card {i // i ≠ j} < Fintype.card I := by
  rw [Fintype.card_subtype,← card_univ]
  exact card_lt_card (filter_ssubset.mpr ⟨j,mem_univ _,by simp⟩)

omit [FiniteDimensional ℝ E] in
theorem UniformMove.six (prev : UniformMove b s U V t i h q)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ q)
    (X : F) (n : ‖X‖ ≤ 6) {ε : ℝ} (ep : 0 ≤ ε)
    (pay : (tower t 109076)^q*ε ≤ scalarTrack t i h*tower t 109189)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ 2*ε) :
    ‖X - liftRot b c V X‖ ≤ 6*tensorLoss t q := by
  have y : ‖(1/6:ℝ) • X‖ ≤ 1 := by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]; linarith
  have e := prev c ord _ y ε ep pay fun W hW => by
    rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]
    linarith only [fix W hW,ep]
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)] at e
  linarith only [e]

theorem uniform_zero (v : Admissible Q J K V) :
    UniformMove b s U V t i h 0 := by
  intro I F _ _ _ _ _ c ord X _ _ _ _ _
  have z : (univ : Finset I) = ∅ := Finset.card_eq_zero.mp (by rw [card_univ]; omega)
  apply (telescope_slots b c Q v.fix X).trans
  rw [z,sum_empty]
  exact (tensor_pos _ _).le

theorem uniform_step [Finite A] (a : Ready big i h s U J K)
    (captures : Captures (relatives s U) id (t^190650)
      (scalarTrack t i h*tower t 109190) (tower t 109070)⁻¹ Q)
    (v : Admissible Q J K V) (qmax : q+1 ≤ momentOrder t (finrank ℝ E))
    (prev : UniformMove b s U V t i h q) : UniformMove b s U V t i h (q+1) := by
  intro I F _ _ _ _ _ c ord X n ε ep cost fix
  have pay : (tower t 109076)^q*(tower t 109076*ε) ≤ scalarTrack t i h*tower t 109189 := by
    rwa [pow_succ,mul_assoc] at cost
  have zp := mul_nonneg (tower_pos t 109076).le ep
  have lim := (le_mul_of_one_le_left zp (one_le_pow₀ (tower_one t 109076))).trans pay
  have size := ord.trans qmax
  apply (telescope_slots b c Q v.fix X).trans
  have k : (Fintype.card (I × UnitIndex J K):ℝ) ≤ power t 108970 :=
    (le_mul_of_one_le_left (by positivity) (by norm_num)).trans (unit_count big (size.trans (moment_order_le big _)) J K)
  apply le_trans _ (moment_spend big (size.trans (moment_order_le big _)) k q)
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ => ?_
  rw [map_sub,focus_rotate]
  have d := tail_card j
  have under : Fintype.card {l // l ≠ j} ≤ q := by omega
  have place : InPlace b (tails j D) s U (focusAt b c j X) ε := by
    intro W hW
    rw [← focus_rotate,← map_sub,LinearIsometryEquiv.norm_map]
    exact fix W hW
  obtain ⟨Y,e,part⟩ := pair_resolution b (tails j D) a (d.le.trans size) captures
    (by rwa [LinearIsometryEquiv.norm_map]) place ep lim
  apply (part_motion b (tails j D) Q v.fix e (assembly_motion _ _ v.left v.right Y
    (r := 6*tensorLoss t q) (fun p => prev.six b _ ((tail_card p.1).le.trans under)
      _ (part p).1 zp pay (part p).2))).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (tensor_pos _ _).le))
  rw [Fintype.card_prod,Fintype.card_prod]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ d.le)

theorem uniform_move [Finite A] (a : Ready big i h s U J K)
    (captures : Captures (relatives s U) id (t^190650)
      (scalarTrack t i h*tower t 109190) (tower t 109070)⁻¹ Q)
    (v : Admissible Q J K V) (qmax : q ≤ momentOrder t (finrank ℝ E)) :
    UniformMove b s U V t i h q := by
  induction q with
  | zero => exact uniform_zero b v
  | succ _ ih => exact uniform_step b a captures v qmax (ih (by omega))

theorem partial_invariance [Finite A] (a : Ready big i h s U J K)
    (captures : Captures (relatives s U) id (t^190650)
      (scalarTrack t i h*tower t 109190) (tower t 109070)⁻¹ Q)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (X : F) (n : ‖X‖ ≤ 1)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ scalarTrack t i h / tower t 218100)
    (v : Admissible Q J K V) :
    ‖X - liftRot b c V X‖ ≤ (tower t 109040)⁻¹ := by
  have ep := div_nonneg ((stage_δ big i).le.trans (track_base big i h)) (tower_pos t 218100).le
  exact (uniform_move b a captures v ord c le_rfl X n _ ep
    (moment_ready big (ord.trans (moment_order_le big _)) ep le_rfl) fix).trans (moment_exact big (ord.trans (moment_order_le big _)))

end Sketch
end BGT.Gap.Power.Rotations
