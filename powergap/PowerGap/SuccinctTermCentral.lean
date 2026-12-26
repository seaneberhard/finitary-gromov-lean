/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Labels
public import PowerGap.PilotPrelude
public import PowerGap.PlanePolar
public import PowerGap.SuccinctAngleSeparation
public import PowerGap.SuccinctArcRep
public import PowerGap.SuccinctBulkCycle
public import PowerGap.SuccinctJetSeparation
public import PowerGap.SuccinctLocalProbes
public import PowerGap.SuccinctPhaseAverage
public import PowerGap.SuccinctPowerSieve
public import PowerGap.SuccinctSummandActions
public import PowerGap.SuccinctTermFill
public import PowerGap.SuccinctTermPrice
public import PowerGap.TraceBlock

/-! The dimension left outside the regular summands, measured by the second moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {U : Rot E}
  {P : Submodule ℝ E} {δ ε w : ℝ} {m k d : ℕ}

namespace Spectrum
variable {Y₀ : Rot P}

theorem shadows_thin (sh : Shadows P.subtypeₗᵢ U Y₀ ε)
    (nn : 0 ≤ ε) (light : Disc.Light k U)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) (dim : (k:ℝ)*δ^2 ≤ dR E^2)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (cover : 384*(finrank ℝ E)^2 < d*m*k) :
    Scattered (angleValues Y₀) w d m := by
  intro A large
  by_contra! bad
  have f := (overlap_many Y₀ A cost (fun i hi => (bad i hi).le)).trans
    (mul_le_mul_of_nonneg_left (shadows_pairs sh nn light small dim) (by norm_num : (0:ℝ) ≤ 4))
  have g : (d:ℝ) ≤ 4*A.card := by exact_mod_cast large
  have h : 384*(dR E)^2 < (d:ℝ)*m*k := by unfold dR; exact_mod_cast cover
  have r : 0 < k := by by_contra! z; simp [show k = 0 by omega] at cover
  have j := mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr r)
  linarith only [j,f,mul_le_mul_of_nonneg_right g
    (by positivity : 0 ≤ m*((k:ℝ)/2)^2)]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Turn the spectral mass bound into the two paid collections. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} 

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable [DecidableEq (Rot E)]
  {F₀ G₀ : Finset (Rot P)}

variable {c : Finset (Finset (Spectrum.Axis P))}

variable {u t w e h : ℕ}
set_option exponentiation.threshold 120000000


omit [DecidableEq (Rot E)] in
theorem TerminalSize.choose [Nontrivial E] (p : TerminalSize u (finrank ℝ E) e h)
    (sh : Shadows P.subtypeₗᵢ W L (4*termE u 464580))
    (light : Disc.AtLevel u 464840 W)
    (near : commError P.starProjection W ≤ termE u 464580)
    (tiny : termE u 464580 < 1) (pilot : FastPilot u) :
    ∃ c : Finset (Finset (Spectrum.Axis P)),
      Spectrum.Selection (angleValues L) (invPower u 6000000) (u^(e-464740)) c ∧
      TermPayment u (finrank ℝ E*u^2111950) (2*u^(e-464740)) c.card ∧
      TermPayment u (finrank ℝ E*u^2111950) (univ \ c.biUnion id).card 1 := by
  have b := p.big
  have y := p.room P.finrank_le
  have bound : bulkSaving e + Disc.excessDegree u (finrank ℝ E) 464840 + 3 ≤ 464840 := by
    unfold bulkSaving Disc.excessDegree Disc.prefixDegree
    by_cases high : 2920000 ≤ e
    · have many : u^2920000 ≤ finrank ℝ E :=
        (Nat.pow_le_pow_right (by omega : 0 < u) high).trans p.floor
      rw [if_pos high,if_pos many]
      decide
    rw [if_neg high]
    split <;> decide
  have thin := Spectrum.independent_scattering b (κ := 464580) (L₀ := 464840)
    (r := 464740) (M := bulkSaving e) (by decide) (by decide) p.ceil
    (by decide) bound near tiny sh light
  have f : Rotations.Separated univ (angleValues L) (invPower u 6000000) :=
    fun _ _ j z => (z (mem_univ _)).elim
  have size : (Fintype.card (Spectrum.Axis P):ℝ)*invPower u 6000000 ≤ invPower u 2600000 := by
    rw [Fintype.card_fin];exact y
  obtain ⟨c,g,_,w,s⟩ := thin.fill (invPower_pos b _) size (by positivity) f
  rw [card_univ,Fintype.card_fin] at w
  exact ⟨c,g,first_fee pilot b p.high p.stop p.floor p.ceil p.dim (w.trans P.finrank_le),
    second_fee pilot b p.high p.stop p.floor s⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Recover the ambient distance from actions on a subspace and its complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

structure Both (P : Submodule ℝ E) (U : Rot E) (L : Rot P) (R : Rot Pᗮ) (ε : ℝ) : Prop where
  main : Shadows P.subtypeₗᵢ U L ε
  tail : Shadows Pᗮ.subtypeₗᵢ U R ε

section
omit [FiniteDimensional ℝ E]

theorem Both.mul (a : Both P U L R ε) (b : Both P V N T₀ δ) :
    Both P (U*V) (L*N) (R*T₀) (δ+ε) :=
  ⟨a.main.mul b.main,a.tail.mul b.tail⟩

theorem Both.inv (a : Both P U L R ε) : Both P U⁻¹ L⁻¹ R⁻¹ ε :=
  ⟨a.main.symm,a.tail.symm⟩

theorem Both.mono (a : Both P U L R ε) (h : ε ≤ δ) : Both P U L R δ :=
  ⟨shadows_relax a.main h,shadows_relax a.tail h⟩

theorem Both.one (P : Submodule ℝ E) (p : 0 ≤ ε) : Both P 1 1 1 ε := by
  constructor <;> intro v <;> simp [mul_nonneg p (norm_nonneg _)]

theorem main_distance
    (a : Shadows P.subtypeₗᵢ U L ε) (b : Shadows P.subtypeₗᵢ V N ε)
    (h : ud L N ≤ δ) (v : P) :
    ‖U (v:E)-V (v:E)‖ ≤ (2*ε+δ)*‖v‖ := by
  have q := ((op L-op N).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  have t := three_distances (U (P.subtypeₗᵢ v)) (V (P.subtypeₗᵢ v))
    (P.subtypeₗᵢ (L v)) (P.subtypeₗᵢ (N v))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map] at t
  exact t.trans ((add_le_add (add_le_add (a v) q) (b v)).trans_eq (by ring))

end

theorem Both.distance (a : Both P U L R ε) (b : Both P V N T₀ ε) (p : 0 ≤ ε)
    (h : ud L N ≤ δ) (w : ud R T₀ ≤ σ) : ud U V ≤ 4*ε+δ+σ := by
  have d := (ud.nonneg _ _).trans h
  have g := (ud.nonneg _ _).trans w
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have t := main_distance a.main b.main h (P.orthogonalProjectionOnto x)
  have y := main_distance a.tail b.tail w (Pᗮ.orthogonalProjectionOnto x)
  have i := t.trans (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) (by positivity))
  have j := y.trans (mul_le_mul_of_nonneg_left (Pᗮ.norm_starProjection_apply_le x) (by positivity))
  change ‖U x-V x‖ ≤ _
  calc
    _ = ‖(U (P.starProjection x)-V (P.starProjection x))+
        (U (Pᗮ.starProjection x)-V (Pᗮ.starProjection x))‖ := by
          rw [← add_sub_add_comm,← map_add,← map_add,starProjection_add_starProjection_orthogonal]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add i j).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! An orthogonal correction with exact actions on both subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

def halfGroup (P : Submodule ℝ E) : Subgroup (Rot E) :=
  subspaceGroup (fun _ : Unit => P)

omit [FiniteDimensional ℝ E] in
theorem half_action (P : Submodule ℝ E) :
    Actions (halfGroup P) (fun _ : Unit => actionAt P) :=
  actions_inside _

omit [FiniteDimensional ℝ E] in
theorem half_shadow (z : X ∈ halfGroup P) :
    Shadows P.subtypeₗᵢ X (actionAt P X) 0 :=
  (show actsInside P X from z ()).witness

omit [FiniteDimensional ℝ E] in
theorem lift_half (z : X ∈ halfGroup P) (a : ud U X ≤ σ) :
    Shadows P.subtypeₗᵢ U (actionAt P X) σ := by
  intro v
  have h : actsInside P X := z ()
  change ‖U (v:E) - (actionAt P X v : E)‖ ≤ _
  rw [← h.eq]
  exact ((op U-op X).le_opNorm (v:E)).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))

theorem terminal_correct (p : 0 ≤ ε) (tiny : 2*ε ≤ 1/2)
    (a : commError P.starProjection U ≤ ε) :
    ∃ X ∈ halfGroup P, X ∈ halfGroup Pᗮ ∧ ud U X ≤ 4*ε := by
  obtain ⟨X,v,w⟩ := summand_correction (R:=fun _ : Unit => P) (s:=univ)
    (fun _ _ _ _ => rfl) (fun _ _ => a) p (by simpa using tiny)
  have h := w () (mem_univ _)
  refine ⟨X,fun _ => acts_of_projection h,fun _ => acts_of_projection ?_,?_⟩
  · rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      mul_sub,sub_mul,mul_one,one_mul,h]
  simpa [ud] using v

omit [FiniteDimensional ℝ E] in
theorem half_joint (h : X ∈ halfGroup P) (w : X ∈ halfGroup Pᗮ)
    (a : ud U X ≤ σ) : Both P U (actionAt P X) (actionAt Pᗮ X) σ :=
  ⟨lift_half h a,lift_half w a⟩

omit [FiniteDimensional ℝ E] in
theorem half_joint_close (h : X ∈ halfGroup P) (w : X ∈ halfGroup Pᗮ)
    (a : ud U X ≤ σ) (b : ud (actionAt Pᗮ X) 1 ≤ δ) (dp : 0 ≤ δ) :
    Both P U (actionAt P X) 1 (σ+δ) :=
  ⟨shadows_relax (lift_half h a) (le_add_of_nonneg_right dp),shadows_update (lift_half w a) b⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Recording one column controls the restricted relative action of close pairs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem shadow_columns
    (a : Shadows P.subtypeₗᵢ U L σ) (b : Shadows P.subtypeₗᵢ V N σ)
    (c : ∀ x : P, ‖U (x:E)-V (x:E)‖ ≤ δ*‖x‖) (sp : 0 ≤ σ) (dp : 0 ≤ δ) :
    ud L N ≤ 2*σ+δ := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  have h := three_distances (P.subtypeₗᵢ (L v)) (P.subtypeₗᵢ (N v))
    (U (P.subtypeₗᵢ v)) (V (P.subtypeₗᵢ v))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map,norm_sub_rev (P.subtypeₗᵢ _),
    norm_sub_rev (P.subtypeₗᵢ _)] at h
  exact h.trans ((add_le_add (add_le_add (a v) (c v)) (b v)).trans_eq (by ring))

variable {I : Type} [Finite I] {s : Finset I} {f : I → Rot E} {g₀ : I → Rot P}

theorem TerminalScalar.labels (p : TerminalScalar D J P ε ρ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (b : ∀ i ∈ s, Shadows P.subtypeₗᵢ (f i) (g₀ i) σ) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (l : ℕ) :
    ∃ u : I → ℕ, (s.image u).card ≤ 2^((l+3)*finrank ℝ E) ∧
      ∀ i ∈ s, ∀ j ∈ s, u i = u j → ud (f i) (f j) ≤ ρ →
        ud (g₀ i) (g₀ j) ≤ 2*σ+(2*ε+((2:ℝ)^l)⁻¹) := by
  obtain ⟨v,h⟩ := p.base
  let g := fun i => f i (v:E)
  have n (i) (_ : i ∈ s) : ‖g i‖ ≤ 1 := by
    rw [show g i = f i (v:E) from rfl,(f i).norm_map,Submodule.norm_coe,h]
  obtain ⟨u,num,col⟩ := realization s g ((2:ℝ)^l)⁻¹
  refine ⟨u,num.trans (unit_family_cost s g n l),fun i x j y w t => ?_⟩
  exact shadow_columns (b _ x) (b _ y) (p.column (a _ x _ y) t h
    (close_in_cell (by positivity) col i x j y w)) sp (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Monochromatic subfamilies for the main action and the complementary action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s : Finset I} {f : I → Rot E} {g₀ : I → Rot P}

omit [FiniteDimensional ℝ E] [Finite I] in
theorem shrink_label (h : s.Nonempty) (f : I → ℕ) (small : (s.image f).card ≤ k) :
    ∃ b, Shrink s b k ∧ ∀ i ∈ b, ∀ j ∈ b, f i = f j := by
  let a := fun k => s.filter (fun i => f i = k)
  obtain ⟨k,hk,top⟩ := exists_max_image (s.image f) (fun k => (a k).card) (h.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  refine ⟨a (f i),⟨filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,?_⟩,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ small)
    rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, f x ∈ s.image f from
      fun x hx => mem_image_of_mem f hx)]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum top
  exact fun _ x _ y => (mem_filter.mp x).2.trans (mem_filter.mp y).2.symm

theorem TerminalScalar.shrink (p : TerminalScalar D J P ε ρ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (b : ∀ i ∈ s, Shadows P.subtypeₗᵢ (f i) (g₀ i) σ) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (ne : s.Nonempty) (l : ℕ) :
    ∃ t, Shrink s t (2^((l+3)*finrank ℝ E)) ∧
      ∀ i ∈ t, ∀ j ∈ t, ud (f i) (f j) ≤ ρ →
        ud (g₀ i) (g₀ j) ≤ 2*σ+(2*ε+((2:ℝ)^l)⁻¹) := by
  obtain ⟨u,h,t⟩ := p.labels a b ep sp l
  obtain ⟨v,c,w⟩ := shrink_label ne u h
  exact ⟨v,c,fun i x j y => t i (c.1 x) j (c.1 y) (w _ x _ y)⟩

theorem tail_shrink (h : s.Nonempty) (f : I → Rot E) (l : ℕ) :
    ∃ b, Shrink s b (2^((l+3)*(finrank ℝ E)^2)) ∧ Tight b f ((2:ℝ)^l)⁻¹ := by
  have u := unit_family_cost s (fun i => op (f i)) (fun _ _ => norm_op _) l
  rw [BGT.Walks.end_dim] at u
  exact shrink_cost h (by positivity) u

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A cheap complementary record upgrades weak separation to polynomial separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

theorem TerminalScalar.keep (p : TerminalScalar D J P ε ρ)
    (ep : 0 ≤ ε) (sp : 0 ≤ σ) (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ)
    (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → η < ud (f i) (f j))
    (small : 2*σ+δ ≤ ρ) (fine : 6*σ+2*ε+2*((2:ℝ)^l)⁻¹ ≤ η) :
    ∃ b, Shrink s b (2^((l+3)*(finrank ℝ E+(finrank ℝ Pᗮ)^2))) ∧
      Tight b (fun i => actionAt Pᗮ (g' i)) ((2:ℝ)^l)⁻¹ ∧
      ∀ i ∈ b, ∀ j ∈ b, i ≠ j → δ < ud (g' i) (g' j) := by
  have y (i) (x : i ∈ s) := half_joint (left _ x) (right _ x) (corr _ x)
  obtain ⟨t,k,w⟩ := p.shrink a (g₀:=fun i => actionAt P (g' i))
    (fun i x => (y _ x).main) ep sp ne l
  obtain ⟨b,h,z⟩ := tail_shrink k.2.1 (fun i => actionAt Pᗮ (g' i)) l
  have m := k.trans h
  rw [← pow_add,← Nat.mul_add] at m
  refine ⟨b,m,z,?_⟩
  intro i x j q e
  by_contra! d
  have near : ud (f i) (f j) ≤ ρ := by
    have s₀ := ud.tri (f i) (g' i) (f j)
    have s₁ := ud.tri (g' i) (g' j) (f j)
    rw [ud.symm (g' j)] at s₁
    linarith only [s₀,s₁,corr i (m.1 x),corr j (m.1 q),small,d]
  have i₀ := w _ (h.1 x) _ (h.1 q) near
  exact (sep _ (m.1 x) _ (m.1 q) e).not_ge
    (((y _ (m.1 x)).distance (y _ (m.1 q)) sp i₀ (z _ x _ q)).trans (by linarith only [fine]))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Use a second column record to align the conjugates at high precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

omit [FiniteDimensional ℝ E] [Finite I] in
theorem terminal_turn (L N : Rot E) (W : Rot E) :
    ce (L⁻¹*N) W = ud (turn W L) (turn W N) := by
  unfold turn ce
  rw [← ud.left L,← ud.right N⁻¹]
  rw [ud.symm]
  congr 1 <;> group

theorem TerminalScalar.turns (p : TerminalScalar D J P ε ρ)
    (ep : 0 ≤ ε) (sp : 0 ≤ σ) (w : Shadows P.subtypeₗᵢ W L σ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (turn W (f i))⁻¹*turn W (f j) ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ)
    (ne : s.Nonempty) (tight : ∀ i ∈ s, ∀ j ∈ s, ud (turn W (f i)) (turn W (f j)) ≤ ρ)
    (fine : 6*σ+2*ε+((2:ℝ)^l)⁻¹ ≤ η) :
    ∃ b, Shrink s b (2^((l+3)*finrank ℝ E)) ∧
      ∀ i ∈ b, ∀ j ∈ b, ce ((actionAt P (g' i))⁻¹*actionAt P (g' j)) L ≤ η := by
  let v := fun i => turn L (actionAt P (g' i))
  have h (i) (x : i ∈ s) :
      Shadows P.subtypeₗᵢ (turn W (f i)) (v i) (σ+(σ+σ)) := by
    have y := lift_half (left _ x) (corr _ x)
    exact (y.mul w).mul y.symm
  obtain ⟨b,r,t⟩ := p.shrink (f:=fun i => turn W (f i)) (g₀:=v) a h ep (by positivity) ne l
  refine ⟨b,r,fun i x j y => ?_⟩
  rw [terminal_turn]
  exact (t _ x _ y (tight _ (r.1 x) _ (r.1 y))).trans (by linarith only [fine])

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Word estimates for corrected rotations preserving the distinguished plane. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

omit [FiniteDimensional ℝ E]

theorem ud_pair_bound (h : ud U X ≤ ε) (k : ud V Y ≤ δ) :
    ud (U*V) (X*Y) ≤ ε+δ := by
  have a := ud.tri (U*V) (X*V) (X*Y)
  rw [ud.right,ud.left X V Y] at a
  exact a.trans (add_le_add h k)

structure MatchWord (D : Finset (Rot E)) (P : Submodule ℝ E) (L : Rot P)
    (X : Rot E) (ε δ : ℝ) : Prop where
  left : X ∈ halfGroup P
  right : X ∈ halfGroup Pᗮ
  lift : ∃ U ∈ D, ud U X ≤ ε
  align : ce (actionAt P X) L ≤ ε
  short : ud (actionAt Pᗮ X) 1 ≤ δ

variable [DecidableEq (Rot E)]

theorem MatchWord.mul
    (a : MatchWord D P L X ε δ) (b : MatchWord S P L Y σ τ) :
    MatchWord (D*S) P L (X*Y) (ε+σ) (δ+τ) := by
  obtain ⟨U,u,x⟩ := a.lift
  obtain ⟨V,v,y⟩ := b.lift
  refine ⟨(halfGroup P).mul_mem a.left b.left,(halfGroup Pᗮ).mul_mem a.right b.right,
    ⟨U*V,mul_mem_mul u v,ud_pair_bound x y⟩,?_,?_⟩
  · rw [(half_action P).mul () a.left b.left]
    exact (ce.mul _ _ _).trans (add_le_add a.align b.align)
  rw [(half_action Pᗮ).mul () a.right b.right]
  exact (ud.unit_mul _ _).trans (add_le_add a.short b.short)

theorem match_words (a : ∀ X ∈ S, MatchWord D P L X ε δ)
    (k : ℕ) (X : Rot E) (x : X ∈ S^k) : MatchWord (D^k) P L X (k*ε) (k*δ) := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    subst X
    refine ⟨Subgroup.one_mem _,Subgroup.one_mem _,⟨1,by simp,by simp [ud]⟩,?_,?_⟩
    · rw [(half_action P).unit ()]
      simp [ce,ud]
    rw [(half_action Pᗮ).unit ()]
    simp [ud]
  | succ k ih =>
    rw [pow_succ] at x
    obtain ⟨Y,y,Z,z,rfl⟩ := mem_mul.mp x
    rw [pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (ih _ y).mul (a _ z)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Products of the chosen pairs preserve the alignment and keep short lifts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

omit [FiniteDimensional ℝ E] [Finite I]
variable [DecidableEq (Rot E)]

theorem relative_match
    (inside : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ) (bound : σ+σ ≤ ε)
    (align : ∀ i ∈ s, ∀ j ∈ s, ce ((actionAt P (g' i))⁻¹*actionAt P (g' j)) L ≤ ε)
    (tight : Tight s (fun i => actionAt Pᗮ (g' i)) δ) :
    ∀ X ∈ relatives s g', MatchWord D P L X ε δ := by
  intro X x
  obtain ⟨i,a,j,b,rfl⟩ := unpack x
  have z := (halfGroup P).inv_mem (left i a)
  have y := (halfGroup Pᗮ).inv_mem (right i a)
  refine ⟨(halfGroup P).mul_mem z (left _ b),(halfGroup Pᗮ).mul_mem y (right _ b),
    ⟨_,inside _ a _ b,(ud_pair_bound ((ud.inv _ _).le.trans (corr _ a))
      (corr _ b)).trans bound⟩,?_,?_⟩
  · rw [(half_action P).mul () z (left _ b),(half_action P).inv () (left _ a)]
    exact align _ a _ b
  rw [(half_action Pᗮ).mul () y (right _ b),(half_action Pᗮ).inv () (right _ a),ud.unit_rel]
  exact tight _ a _ b

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Check the costs at the start and the end of the double transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


theorem end_tolls (big : 6000001 ≤ u) (d : ℕ) :
    (↑(2^(u^464426):ℕ):ℝ)*termE u 464470 ≤ termE u 464460 ∧
    6*termE u 464460+2*termE u 464580 ≤ wordEps (u^464408) ∧
    2*termE u 464460+(2*termE u 464580+((2:ℝ)^(u^464450))⁻¹) ≤
      wordEps (101*u^464390) ∧
    (u^464450+3)*d ≤ d*u^464451 := by
  constructor
  · rw [Summand.tower_nat]
    exact tower_fraction big (by decide : 464426 < 464470)
      (by decide : 464460 < 464470) le_rfl
  have a := termE_mono big (by decide : 464450 ≤ 464460)
  have b := termE_mono big (by decide : 464450 ≤ 464580)
  have c := termE_gain big (by decide : 464408 < 464450) (by decide)
  have f := termE_pos u 464450
  refine ⟨?_,?_,?_⟩
  · change _ ≤ termE u 464408
    linarith only [a,b,c,f]
  · have g := Summand.step big (by decide : 464390 < 464408)
      (by decide : 101 ≤ 6000001)
    refine le_trans ?_ (wordEps_mono g)
    change 2*termE u 464460+(2*termE u 464580+termE u 464450) ≤ termE u 464408
    linarith only [a,b,c,f]
  rw [Nat.mul_comm]
  have v := Summand.step big (by decide : 464450 < 464451)
    (by decide : 4 ≤ 6000001)
  have w : 1 ≤ u^464450 := one_le_pow₀ (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem termE_small (big : 6000001 ≤ u) :
    termE u 464580 ≤ 1 ∧ invPower u 72000000 ≤ 1 ∧
    2*termE u 464580 ≤ 1/2 ∧ 4*termE u 464580+4*termE u 464580 ≤ termE u 464540 ∧
    6*(4*termE u 464580)+2*termE u 464580+2*((2:ℝ)^(u^40))⁻¹ ≤ fixedR u ∧
    6*(4*termE u 464580)+2*termE u 464580+((2:ℝ)^(u^464560))⁻¹ ≤ termE u 464540 ∧
    termE u 40 ≤ 1/4 := by
  have v := termE_mono big (by decide : 40 ≤ 464580)
  have w := termE_mono big (by decide : 464560 ≤ 464580)
  have h := termE_gain big (by decide : 464540 < 464560) (by decide)
  have j := termE_gain big (by decide : 39 < 40) (by decide)
  have r : termE u 39 ≤ fixedR u := fixed_floor big _ (by omega)
  have p := termE_pos u 464580
  have m : termE u 40 ≤ 1/80000 := Summand.unit big (by decide)
  refine ⟨?_,(invPower_tiny big (by decide)).trans (by norm_num),?_,?_,?_,?_,?_⟩
  · linarith only [v,m]
  · linarith only [v,m]
  · linarith only [w,h,p]
  · change _+2*termE u 40 ≤ fixedR u
    linarith only [r,v,j,p]
  · change _+termE u 464560 ≤ termE u 464540
    linarith only [w,h,p]
  linarith only [m]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The two polynomial separations both fit into the scalar neighbourhood. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


theorem terminal_radius (big : 6000001 ≤ u) :
    4*termE u 464460+4*invPower (u^18000000) 5 ≤ invPower u 72000000 ∧
    4*termE u 464470+invPower (u^18000000) 5 ≤ invPower (u^17000000) 5 ∧
    2*(4*termE u 464580)+invPower (u^17000000) 5 ≤ invPower u 72000000 ∧
    termE u 464520+invPower (u^17000000) 5 ≤ invPower u 72000000 := by
  rw [terminal_metric,terminal_metric]
  have a := termE_power big (by decide : 90000000 ≤ 120000000) (by decide : 4 ≤ 464460)
  have b := invPower_gain big (by decide : 85000000 < 90000000)
    (by norm_num : (100:ℝ) ≤ 6000001)
  have c := invPower_gain big (by decide : 72000000 < 85000000)
    (by norm_num : (100:ℝ) ≤ 6000001)
  have p := termE_pos u 464460
  have v := termE_mono big (by decide : 464460 ≤ 464470)
  have w := termE_mono big (by decide : 464460 ≤ 464580)
  have z := termE_mono big (by decide : 464460 ≤ 464520)
  change 4*termE u 464460+4*invPower u 90000000 ≤ invPower u 72000000 ∧
    4*termE u 464470+invPower u 90000000 ≤ invPower u 85000000 ∧
    2*(4*termE u 464580)+invPower u 85000000 ≤ invPower u 72000000 ∧
    termE u 464520+invPower u 85000000 ≤ invPower u 72000000
  constructor <;> [skip;constructor <;> [skip;constructor]] <;>
    linarith only [a,b,c,p,v,w,z]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Select a paired alphabet while accounting for each record separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} 

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

variable [DecidableEq (Rot E)] {t u w : ℕ}
set_option exponentiation.threshold 120000000

def frontPrice (u r d : ℕ) := (u^40+3)*(d+r^2)+(u^464560+3)*d

set_option maxHeartbeats 750000 in
theorem terminal_front
    (p : TerminalScalar D J P (termE u 464580) (invPower u 72000000))
    (big : 6000001 ≤ u) (z : Shadows P.subtypeₗᵢ W L (4*termE u 464580))
    (pair : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ T) (inside : T ⊆ D)
    (turns : ∀ i ∈ s, ∀ j ∈ s, (turn W (f i))⁻¹*turn W (f j) ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ 4*termE u 464580)
    (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → fixedR u < ud (f i) (f j))
    (tight : ∀ i ∈ s, ∀ j ∈ s, ud (turn W (f i)) (turn W (f j)) ≤ invPower u 72000000) :
    ∃ b, Shrink s b (2^(frontPrice u (finrank ℝ Pᗮ) (finrank ℝ E))) ∧
      (∀ i ∈ b, ∀ j ∈ b, i ≠ j → invPower (u^17000000) 5 < ud (g' i) (g' j)) ∧
      ∀ X ∈ relatives b g', MatchWord T P L X (termE u 464540) (termE u 40) := by
  obtain ⟨_,_,_,bound,fine,margin,_⟩ := termE_small big
  have e := (termE_pos u 464580).le
  have r := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) e
  obtain ⟨h,v,y,d⟩ := p.keep (f:=f) e r (fun i x j b => inside (pair i x j b))
    left right corr ne sep (terminal_radius big).2.2.1 fine
  obtain ⟨b,x,c⟩ := p.turns (f:=f) (g':=g') e r z (fun i a j l => turns _ (v.1 a) _ (v.1 l))
    (fun _ a => left _ (v.1 a)) (fun _ a => corr _ (v.1 a)) v.2.1
    (fun _ a _ l => tight _ (v.1 a) _ (v.1 l)) margin
  have q := v.trans x
  rw [← pow_add] at q
  refine ⟨b,q,fun _ a _ l => d _ (x.1 a) _ (x.1 l),?_⟩
  exact relative_match (f:=f) (fun _ a _ l => pair _ (q.1 a) _ (q.1 l))
    (fun _ a => left _ (q.1 a)) (fun _ a => right _ (q.1 a))
    (fun _ a => corr _ (q.1 a)) bound c (y.sub x.1)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Near-identity words commute on the restricted action up to the error of the lifts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

theorem TerminalScalar.main_ce (p : TerminalScalar D J P ε ρ)
    (a : U ∈ D) (b : V ∈ D) (small : ud U 1 ≤ ρ)
    (lim : ρ ≤ 1) (e : ε ≤ 1) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (c : Shadows P.subtypeₗᵢ U L σ) (d : Shadows P.subtypeₗᵢ V N σ) :
    ce L N ≤ 6*σ+2*ε := by
  obtain ⟨u,y⟩ := p.phase _ a small
  obtain ⟨K,s⟩ := p.scalar
  obtain ⟨v,h⟩ := p.base
  let A := scaleMatrix J u
  have t := ((op U-op (1:Rot E)).le_opNorm (v:E)).trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  rw [Submodule.norm_coe,h,mul_one] at t
  have r := slice_on_one (U:=U) s y h t
  have m : ‖A‖ ≤ 3 := by
    have w : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
    exact (norm_le_norm_sub_add A 1).trans ((add_le_add r w).trans (by linarith))
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  have a₁ : ‖(L (N z) : E)-A (N z:E)‖ ≤ (σ+ε)*‖z‖ := by
    have l := c (N z)
    have j := y (N z)
    rw [N.norm_map] at l j
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (U (N z:E)) _).trans
      (add_le_add ((norm_sub_rev _ _).le.trans l) j)
  have a₂ : ‖A (N z:E)-V (U (z:E))‖ ≤ (3*σ+ε)*‖z‖ := by
    have j : A (V (z:E)) = V (A (z:E)) :=
      congrArg (fun H : E →L[ℝ] E => H (z:E)) (scale_central (p.central _ b) u).eq
    rw [add_mul,mul_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A (V (z:E))) _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev,← map_sub]
      exact (A.le_opNorm _).trans (mul_le_mul m (d z) (norm_nonneg _) (by norm_num))
    rw [j,← map_sub,V.norm_map,norm_sub_rev]
    exact y z
  have a₃ := d.mul c z
  change ‖L (N z)-N (L z)‖ ≤ _
  rw [← P.subtypeₗᵢ.norm_map (_-_),map_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V (U (z:E))) _).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (A (N z:E)) _).trans
      (add_le_add a₁ a₂)) a₃).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
