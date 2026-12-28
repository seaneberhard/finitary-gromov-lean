/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyFifthStage

/-! FrontThirtyFifthCapture -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Scalar test thresholds well inside the interval of the selected block. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable (st : Stage t w G W s₀ B₀ L R δ ρ)
include st

theorem Stage.powers :
    6000001 ≤ t ∧ 0 < t ∧ 80000 ≤ (duration_p t w 18:ℝ) ∧
    (finrank ℝ E:ℝ) ≤ tower t 26789110 ∧
    80000 ≤ tower t 26799110 := by
  have big := st.big
  have h : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have index := st.index
  refine ⟨h,tp,?_,?_,tower_big h _ (by decide)⟩
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_big h _ (by omega)
  have e : t^74650000 ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  unfold tower
  exact_mod_cast st.dim.trans (e.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (26789110:ℕ)))))

theorem Stage.room :
    0 < δ ∧ δ*(tower t 26799110)^24 ≤ ρ ∧ ρ ≤ 1 := by
  obtain ⟨big,_,p,_,_⟩ := st.powers
  have d := lt_of_lt_of_le (inv_pos.mpr (tower_pos _ _)) st.base
  refine ⟨d,?_,(quiet_scale p st.top).1.le⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (tower_raise big (by decide) (by omega)) d.le).trans st.ratio

def Stage.frames : Stages (finrank ℝ E) (t^74275000) ρ :=
  scaleStages (pow_pos st.powers.2.1 _) (tower_one t 26789110) st.powers.2.2.2.1
    (le_trans (by norm_num) st.powers.2.2.2.2)
    (tower_raise st.powers.1 (by decide) (by have := st.big; omega)) st.room.1.le
    st.room.2.1 st.room.2.2

end

/-! The scalar selection applies with unchanged rank and cardinal tests on the original labels. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable (st : Stage t w G W s₀ B₀ L R δ ρ)
include st

theorem Stage.money :
    3*t^74275000 ≤ finrank ℝ E ∧ 3*t^101462800 ≤ t^74275000*t^27187900 ∧
    3*t^74275000 + t^74349000 ≤ t^74350000 := by
  have big := st.big
  have tp : 0 < t := by omega
  have a : 3*t^74275000 ≤ t^74349000 :=
    (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))
  have b : 3*t^74275000+t^74349000 ≤ t^74350000 :=
    (Nat.add_le_add_right a _).trans (power_add (by omega) (by decide) (by decide))
  refine ⟨(Nat.le_add_right _ _).trans (b.trans st.large.le),?_,b⟩
  rw [← pow_add]
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))

theorem Stage.stable : NoSplitAfter s₀ B₀ (t^74275000) (3*t^101462800) (-1) ρ :=
  st.test.1.stable st.labels st.money.2.1

theorem Stage.scalar :
    HasScalarBlock s₀ B₀ (t^101462800) (-1) st.frames :=
  scalar_block st.stable st.money.1 st.frames

theorem Stage.margin (low : h ≤ 2) :
    δ ≤ st.frames.track h ∧
    20*(tower t 26799110)^6*st.frames.track h ≤ ρ := by
  exact ⟨le_mul_of_one_le_right st.room.1.le (one_le_pow₀ (one_le_pow₀ (tower_one _ _))),
    (stepError_hold (le_trans (by norm_num) st.powers.2.2.2.2) st.room.1.le
      st.room.2.1 low).2⟩

end

/-! The selected scalar block survives every subsequent restriction within a stated cardinal budget. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

abbrev Chosen (st : Stage t w G W s₀ B₀ L R δ ρ) (h : ℕ)
    (v₁ : Finset ↥G) (D₁ : ↥G → Rot E') (M N : E' →ₗᵢ[ℝ] E) (J₁ K₁ : E' →L[ℝ] E') :=
  ScalarBlock s₀ B₀ (t^101462800) (-1) st.frames h v₁ D₁ M N J₁ K₁

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

theorem Chosen.remain : Shrink s₀ v₁ (2^(h*t^101462800)) :=
  labels_keep st.labels cut.sub cut.price_ok

theorem Chosen.cost (u : Shrink v₁ v₂ (2^(t^101462800))) :
    Shrink s₀ v₂ (2^(t^74275000*t^27187900)) := by
  apply raise_cost (add_cost cut.remain u)
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ cut.stage)).trans st.money.2.1

theorem Chosen.size :
    t^74349000 < finrank ℝ E' ∧ finrank ℝ E' ≤ finrank ℝ E ∧
      finrank ℝ E ≤ finrank ℝ E' + 2*t^74275000 := by
  have part := cut.rank
  have l := st.large
  have m := st.money.2.2
  have k := Nat.mul_le_mul_right (t^74275000) cut.stage
  exact ⟨by omega,LinearMap.finrank_le_finrank_of_injective (f:=M.toLinearMap)
    M.injective,by omega⟩

theorem Chosen.cells_all (u : Shrink v₁ v₂ (2^(t^101462800))) (b : ↥G) (hb : b ∈ v₂) :
    Rigid v₂ (fun i => op ((D₁ b)⁻¹*D₁ i)) (t^74275000) (ρ-4*st.frames.track h) ∧
    ∀ Y, Rotations.Controlled v₂ (fun i => (D₁ b)⁻¹*D₁ i) Y (st.frames.test h) →
      Fits Y J₁ K₁ (t^74275000) st.frames.error := by
  have keep : price v₁ B₀ (-1) ≤ 2^(t^101462800)*price v₂ B₀ (-1) := by
    rw [price_labels,price_labels]
    exact u.2.2
  exact ⟨(cut.toRetained.test st.stable st.money.1 u.1 keep hb).hard,
    cut.scalar _ u.1 keep _ hb⟩

theorem Chosen.cells :
    ScalarCells v₁ D₁ J₁ K₁ (t^74275000) (t^101462800) (ρ-4*st.frames.track h)
      (st.frames.test h) st.frames.error :=
  ScalarBlock.cells cut st.stable st.money.1 cut.remain.2.1

end

/-! Quantitative room for an additional projection and a simultaneous displacement test. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

omit cut [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [DecidableEq (Rot F)] in
theorem field_slack (p : 80000 ≤ α) (d : 0 ≤ δ) (e : η ≤ δ*α)
    (bound : 20*α^6*δ ≤ ρ) : 8*(δ+2*η) ≤ ρ := by
  have le : 1 ≤ α := by linarith
  have k : 2*α ≤ α^6 := (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ α)
    (by linarith : 0 ≤ α)).trans ((sq α).symm.le.trans (pow_le_pow_right₀ le (by decide)))
  have v : 8*(1+2*α) ≤ 20*α^6 := by linarith only [p,k]
  linarith only [mul_le_mul_of_nonneg_right v d,e,bound]

theorem Chosen.time :
    0 < st.frames.track h ∧ δ ≤ st.frames.track h ∧
      8*(st.frames.track h+2*st.frames.test h) ≤ ρ := by
  obtain ⟨k,u⟩ := st.margin cut.stage
  have p := st.room.1.trans_le k
  exact ⟨p,k,field_slack st.powers.2.2.2.2 p.le le_rfl u⟩

theorem Chosen.capacity {P : Submodule ℝ E'} (rank : finrank ℝ Pᗮ ≤ t^74349000) :
    finrank ℝ E ≤ finrank ℝ P + t^74350000 := by
  have high := st.money.2.2
  have cap := cut.size.2.2
  have dim := P.finrank_add_finrank_orthogonal
  omega

end

/-! The actual scalar-linear relative words on every large remaining set of labels. A projection may be chosen after restricting the labels. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

variable [DecidableEq (Rot E')] [DecidableEq (Rot E)] {P : Submodule ℝ E'} {Z' : Rot E'}

theorem Chosen.constrained (u : Shrink v₁ v₂ (2^(t^101462800)))
    (rank : finrank ℝ Pᗮ ≤ t^74349000) (b : Preserves v₂ D₁ Z' P (st.frames.test h)) :
    let p := duration_p t w 18
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E*t^27187900) < T.card ∧ ∀ X ∈ T,
        (∀ v ∈ Pᗮ, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
        ∃ U ∈ (relatives v₂ B₀)^(p^4), Shadows M U X ((p:ℝ)^4*(2*st.frames.track h)) ∧
          Quiet (M.comp P.subtypeₗᵢ).toLinearMap.range U (((p:ℝ)^7)⁻¹) := by
  exact st.test.constrained (cut.cost u) st.powers.2.2.1 st.top
    ((Nat.mul_le_mul_right _ (by decide : 2 ≤ (3:ℕ))).trans st.money.1)
    (cut.capacity rank) (fun _ hi => cut.track _ (u.1 hi)) cut.time.1.le
    b (st.frames.ep _ cut.stage) cut.time.2.2

omit [DecidableEq (Rot E)] in
theorem Chosen.family (u : Shrink v₁ v₂ (2^(t^101462800)))
    (rank : finrank ℝ Pᗮ ≤ t^74349000) (b : Preserves v₂ D₁ Z' P (st.frames.test h)) :
    let p := duration_p t w 18
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^27187900) < T.card ∧
        ∀ X ∈ T, ∀ v ∈ Pᗮ, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖ := by
  classical
  obtain ⟨T,s,e,c,g⟩ := cut.constrained u rank b
  exact ⟨T,s,e,(Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ cut.size.2.1)).trans_lt c,
    fun _ x => (g _ x).1⟩

end

/-! Cost of a single common exceptional space, independent of the number of later tests. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {a b : ℝ}

theorem capture_scale (large : 80000 ≤ a) (pos : 0 ≤ b) (dim : b ≤ a) (ep : 0 ≤ η) :
    b^2 * (((a^10)⁻¹)⁻¹ * (a^4*η)) ≤ a^16*η ∧
    b^2 * (((a^10)⁻¹)⁻¹ * (4*(a^16*η))) ≤ a^30*η ∧
    a^4*(b*(a^10)⁻¹) ≤ (a⁻¹)^2/4 ∧
    b < a^4*((a⁻¹)^2/4) ∧ 0+b*(a^10)⁻¹ ≤ (a⁻¹)^2 := by
  have ap : 0 < a := by linarith
  have one : 1 ≤ a := by linarith
  rw [inv_inv]
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ a^2*(a^10*(a^4*η)) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ a^2*(a^10*(a^2*(a^16*η))) := by
        have w : 4 ≤ a^2 := (show (4:ℝ) ≤ a by linarith).trans (le_self_pow₀ one (by decide))
        gcongr
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right dim
      (inv_nonneg.mpr (pow_nonneg ap.le _))) (by positivity)).trans ?_
    have w : 4 ≤ a^3 := (show (4:ℝ) ≤ a by linarith).trans (le_self_pow₀ one (by decide))
    field_simp
    linarith
  · refine lt_of_le_of_lt dim ?_
    field_simp
    linarith
  · rw [zero_add]
    refine (mul_le_mul_of_nonneg_right dim (inv_nonneg.mpr (pow_nonneg ap.le _))).trans ?_
    field_simp
    exact one_le_pow₀ one

end

/-! A common subspace compatible with real, complex or quaternionic scalar structure. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E} {D : Finset (Rot E)}
  {r m : ℕ}

theorem field_capture (jk : ScalarList J K) (cj : ∀ U ∈ D, J*op U = op U*J)
    (ck : ∀ U ∈ D, K*op U = op U*K)
    (hard : Rigid D (fun U => op U) r ρ) (rank : 5*r ≤ finrank ℝ E)
    (big : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (ep : 0 ≤ η) (small : (m:ℝ)^30*η ≤ ρ) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ r ∧ forbidden J K Q = Q ∧
      Fixed D id Q.starProjection ((m:ℝ)^30*η) ∧
      Captures D id r η ((m:ℝ)⁻¹+(m:ℝ)⁻¹) Q := by
  obtain ⟨u,v,w,k,l⟩ := capture_scale big (by positivity) dim ep
  have pos : 0 < (m:ℝ) := by linarith
  have one : 1 ≤ (m:ℝ) := by linarith
  have y := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one
    (by decide : 16 ≤ (30:ℕ))) ep).trans small
  have c : CaptureBudget D id r (m^4) ρ η ((m:ℝ)^10)⁻¹ (m:ℝ)⁻¹ := by
    refine ⟨hard,by omega,ep,by positivity,?_,by positivity,?_,?_⟩
    all_goals rw [Nat.cast_pow]
    · exact u.trans y
    · exact w
    · exact k
  obtain ⟨P,a,b,d⟩ := c.stable
  have e : Fixed D id P.starProjection ((m:ℝ)^16*η) := by
    intro U hu
    have i := d U hu
    rw [Nat.cast_pow] at i
    exact i.trans u
  obtain ⟨Q,rk,eq,f,x⟩ := StableRefine jk cj ck hard rank a e
    (inv_pos.mpr (pow_pos pos 10)) (v.trans small)
  exact ⟨Q,rk,eq,fun U hu => (f U hu).trans v,b.pull (by positivity) x l⟩

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthCommonScale -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The scalar block inherits rigidity for all relatives. A common fixed plane gives the word test. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

variable [DecidableEq (Rot E')] {P : Submodule ℝ E'}

theorem Chosen.rigid (u : Shrink v₁ v₂ (2^(t^101462800))) :
    Rigid (relatives v₂ D₁) (fun U => op U) (t^74275000) (ρ-4*st.frames.track h) := by
  obtain ⟨b,hb⟩ := u.2.1
  exact fun P test => (cut.cells_all u b hb).1 P (fun _ hi => test _ (rel_pair hb hi))

theorem Chosen.quiet (u : Shrink v₁ v₂ (2^(t^101462800))) (rank : finrank ℝ P ≤ t^74349000)
    (a : Fixed (relatives v₂ D₁) id P.starProjection (st.frames.test h)) :
    let p := duration_p t w 18
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^27187900) < T.card ∧
        ∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖ := by
  obtain ⟨b,hb⟩ := u.2.1
  have z : Preserves v₂ D₁ (D₁ b) Pᗮ (st.frames.test h) := by
    apply preserves_of_commutes
    intro i hi
    rw [opposite,norm_sub_rev]
    have m := a _ (rel_pair hb hi)
    unfold commError at m
    rw [id_eq,map_mul] at m
    exact m
  have v := cut.family u (by rw [orthogonal_orthogonal]; exact rank) z
  rw [orthogonal_orthogonal] at v
  exact v

end

/-! Dimension and tolerance reserves on every scalar block. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

theorem Chosen.limits :
    5*t^74275000 ≤ finrank ℝ E' ∧ (finrank ℝ E':ℝ) ≤ tower t 26789110 ∧
    st.frames.test h ≤ ρ-4*st.frames.track h := by
  obtain ⟨low,up,_⟩ := cut.size
  have a := st.big
  have b := st.powers.2.1
  refine ⟨?_,(Nat.cast_le.mpr up).trans st.powers.2.2.2.1,?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right b (by decide)).trans low.le))
  · linarith only [cut.time.2.2,cut.time.1,st.frames.ep _ cut.stage]

theorem Chosen.reserve (small : k ≤ t) :
    st.frames.track h*(tower t 26789110)^k ≤ st.frames.test h :=
  mul_le_mul_of_nonneg_left (tower_raise st.powers.1 (by decide) small) cut.time.1.le

theorem Chosen.limit (small : k+30 ≤ t) :
    (tower t 26789110)^30*(st.frames.track h*(tower t 26789110)^k) ≤
      st.frames.track h*(tower t 26789110)^(k+30) ∧
    st.frames.track h*(tower t 26789110)^(k+30) ≤ st.frames.test h := by
  refine ⟨?_,cut.reserve small⟩
  rw [pow_add]
  exact le_of_eq (by ring)

end

/-! Every affordable subfamily admits a common scalar-compatible exceptional subspace. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

variable [DecidableEq (Rot E')]

theorem Chosen.capture (u : Shrink v₁ v₂ (2^(t^101462800))) (small : k+30 ≤ t) :
    ∃ P : Submodule ℝ E', finrank ℝ P ≤ t^74275000 ∧ forbidden J₁ K₁ P = P ∧
      Fixed (relatives v₂ D₁) id P.starProjection
        (st.frames.track h*(tower t 26789110)^(k+30)) ∧
      Captures (relatives v₂ D₁) id (t^74275000)
        (st.frames.track h*(tower t 26789110)^k)
        ((tower t 26789110)⁻¹+(tower t 26789110)⁻¹) P := by
  have left : Central v₂ D₁ J₁ := fun _ hi => cut.left _ (u.1 hi)
  have right : Central v₂ D₁ K₁ := fun _ hi => cut.right _ (u.1 hi)
  have cast : ((2^(t^26789110):ℕ):ℝ) = tower t 26789110 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,tower]
  obtain ⟨rk,dim,test⟩ := cut.limits
  obtain ⟨e,f⟩ := cut.limit small
  have z := field_capture cut.units (fun _ v => central_rel left v)
    (fun _ v => central_rel right v) (cut.rigid u) rk
    (m:=2^(t^26789110)) (by rw [cast]; exact tower_big st.powers.1 _ (by decide))
    (by rw [cast]; exact dim) (mul_nonneg cut.time.1.le
      (pow_nonneg (tower_pos _ 26789110).le k)) (by rw [cast]; exact e.trans (f.trans test))
  rw [cast] at z
  obtain ⟨P,a,b,c,d⟩ := z
  exact ⟨P,a,b,fun X hx => (c _ hx).trans e,d⟩

end

/-! A word close to the identity on the capturing space is close on every almost fixed small subspace. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {D : Finset (Rot E)} {r : ℕ}

theorem simultaneous (cap : Captures D id r η δ Q) (d : 0 ≤ δ) (e : 0 ≤ σ)
    (rank : finrank ℝ P ≤ r) (fix : Fixed D id P.starProjection η)
    (near : ∀ v ∈ Q, ‖X v-v‖ ≤ σ*‖v‖) (v : E) (hv : v ∈ P) :
    ‖X v-v‖ ≤ (σ+2*δ)*‖v‖ := by
  have u := (near _ (show Q.starProjection v ∈ Q from
    (Q.orthogonalProjectionOnto v).prop)).trans
      (mul_le_mul_of_nonneg_left (Q.norm_starProjection_apply_le v) e)
  have z := cap.dual rank fix hv d
  have f := norm_sub_le (X (Qᗮ.starProjection v)) (Qᗮ.starProjection v)
  rw [LinearIsometryEquiv.norm_map] at f
  have a : X v-v = (X (Q.starProjection v)-Q.starProjection v) +
      (X (Qᗮ.starProjection v)-Qᗮ.starProjection v) := by
    rw [sub_add_sub_comm,← map_add,starProjection_add_starProjection_orthogonal]
  rw [a]
  refine (norm_add_le _ _).trans ?_
  linarith only [u,z,f]

theorem small_fixed (hard : Rigid D (fun U => op U) r ρ) (tol : η ≤ ρ)
    (small : 2*finrank ℝ P ≤ finrank ℝ E)
    (fix : Fixed D id P.starProjection η) : finrank ℝ P ≤ r := by
  have a := hard P (fun _ hi => (fix _ hi).trans tol)
  have b := P.finrank_add_finrank_orthogonal
  omega

end

/-! Uniform displacement bound for the common family. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

theorem Chosen.probe :
    st.frames.track h ≤ ρ ∧
    ((duration_p t w 18:ℝ)^6)⁻¹ + 2*((tower t 26789110)⁻¹+(tower t 26789110)⁻¹)
      ≤ 5*(tower t 26789110)⁻¹ := by
  have z := st.index
  have low : tower t 26789110 ≤ (duration_p t w 18:ℝ) := by
    rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  have a : 1 ≤ (duration_p t w 18:ℝ) := (tower_one _ _).trans low
  have b := le_self_pow₀ a (by decide : 6 ≠ (0:ℕ))
  have c := one_div_le_one_div_of_le (tower_pos _ _) (low.trans b)
  rw [one_div,one_div] at c
  exact ⟨by linarith only [cut.time.1,cut.limits.2.2,st.frames.ep _ cut.stage],
    by linarith only [c]⟩

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthFieldFine -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! One separated family for all nearly fixed exceptional spaces, including spaces chosen after the family. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

variable [DecidableEq (Rot E')]

theorem Chosen.simultaneous (u : Shrink v₁ v₂ (2^(t^101462800))) (small : k+30 ≤ t) :
    let p := duration_p t w 18
    let c := tower t 26789110
    let D := relatives v₂ D₁
    ∃ (P : Submodule ℝ E') (T : Finset (Rot E')), finrank ℝ P ≤ t^74275000 ∧
      forbidden J₁ K₁ P = P ∧
      Fixed D id P.starProjection (st.frames.track h*c^(k+30)) ∧
      Captures D id (t^74275000) (st.frames.track h*c^k) (c⁻¹+c⁻¹) P ∧
      T ⊆ D^(p^4) ∧ UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^27187900) < T.card ∧
      (∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
      ∀ Q : Submodule ℝ E', 2*finrank ℝ Q ≤ finrank ℝ E' →
        Fixed D id Q.starProjection (st.frames.track h*c^k) →
          ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*c⁻¹*‖v‖ := by
  obtain ⟨P,rk,m,fix,g⟩ := cut.capture u small
  have reserve := cut.reserve small
  obtain ⟨T,e,d,n,a⟩ := cut.quiet u
    (rk.trans (Nat.pow_le_pow_right st.powers.2.1 (by decide)))
    (fun _ hi => (fix _ hi).trans reserve)
  refine ⟨P,T,rk,m,fix,g,e,d,n,a,?_⟩
  intro Q low f X hx v hv
  have r := small_fixed (cut.rigid u) ((cut.reserve (by omega : k ≤ t)).trans cut.limits.2.2) low f
  have pos := tower_pos t 26789110
  exact (Front.ThirtyFifth.simultaneous g (by positivity) (by positivity) r f (a _ hx) v hv).trans
    (mul_le_mul_of_nonneg_right cut.probe.2 (norm_nonneg _))

end

/-! The two fixed isometries compose, so every relative field letter lifts with linear error. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

theorem Chosen.track_all (u : v₂ ⊆ v₁) :
    Tracks v₂ (fun i => (i:Rot F)) D₁ (L.comp M) (R.comp N) (2*st.frames.track h) := by
  intro i hi v
  have a := st.link i (cut.sub (u hi)) (M v)
  rw [M.norm_map] at a
  have b : ‖R (B₀ i (M v))-R (N (D₁ i v))‖ ≤ st.frames.track h*‖v‖ := by
    rw [← map_sub,R.norm_map]
    exact cut.track _ (u hi) v
  exact (norm_sub_le_norm_sub_add_norm_sub _ (R (B₀ i (M v))) _).trans
    ((add_le_add a b).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [cut.time.2.1]) (norm_nonneg _)))

variable [DecidableEq (Rot E')]

theorem Chosen.lifted (u : v₂ ⊆ v₁) :
    Admits (L.comp M) (relatives v₂ D₁) G 2 (4*st.frames.track h) := by
  intro X hx
  obtain ⟨i,hi,j,hj,rfl⟩ := unpack hx
  have base (x : ↥G) : (x:Rot F) ∈ (symmetric G)^1 := by
    rw [pow_one]
    exact mem_insert_of_mem (mem_union_left _ x.2)
  refine ⟨(i:Rot F)⁻¹ * j,?_,?_⟩
  · rw [show (2:ℕ) = 1+1 by decide,pow_add]
    exact mul_mem_mul (shadow_inv (base i)) (base j)
  rw [show 4*st.frames.track h = 2*(2*st.frames.track h) by ring]
  exact track_pair (cut.track_all u) hi hj

end

/-! Error and lift budgets for a long product of words in the field alphabet. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {a b z : ℝ}

theorem long_limits (big : 80000 ≤ a) (lt : a ≤ b) (bd : b^2 ≤ z)
    (probe : b⁻¹ ≤ η) (cost : (k:ℝ)*η*a ≤ 1) :
    (k:ℝ)*2 ≤ z ∧ (k:ℝ)*(4*η)+(z^100)⁻¹ ≤ 5*a⁻¹ := by
  have one : 1 ≤ a := by linarith
  have two : 2 ≤ b := by linarith
  have m : 0 < b := by linarith
  have n : 1 ≤ b := by linarith
  have f := one_le_pow₀ (n:=2) n
  have zi := (lt.trans ((le_self_pow₀ n (by decide : 2 ≠ (0:ℕ))).trans bd))
  have p := inv_pos.mpr m
  have d := le_trans p.le probe
  have x := (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg k) d) one).trans cost
  have y : (k:ℝ) ≤ b := by
    have u := (mul_le_mul_of_nonneg_left probe (Nat.cast_nonneg k)).trans x
    rw [← div_eq_mul_inv,div_le_iff₀ m,one_mul] at u
    exact u
  have t : (k:ℝ)*η ≤ a⁻¹ := by
    rw [← one_div,le_div_iff₀ (by linarith : 0 < a)]
    exact cost
  have w := one_div_le_one_div_of_le (by linarith : 0 < a)
    (zi.trans (le_self_pow₀ (f.trans bd) (by decide : 100 ≠ (0:ℕ))))
  rw [one_div,one_div] at w
  refine ⟨?_,by linarith only [t,w]⟩
  exact (mul_le_mul y two (by norm_num) m.le).trans ((sq b).symm.le.trans bd)

end

/-! A single field word budget allowing both constrained words and long averaging products. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {a : ℝ}

def reachField (η a : ℝ) : ℕ := ⌊(η*a^2)⁻¹⌋₊

theorem reach_lower (d : 0 < η) (ap : 0 < a) (le : a ≤ (p:ℝ))
    (big : 1 ≤ (p:ℝ)) (low : η ≤ ((p:ℝ)^24)⁻¹) : p^4 ≤ reachField η a := by
  apply Nat.le_floor
  rw [Nat.cast_pow,← one_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (p:ℝ)^4*(((p:ℝ)^24)⁻¹*(p:ℝ)^2) := by gcongr
    _ = (p:ℝ)^6/((p:ℝ)^24) := by rw [div_eq_mul_inv]; ring
    _ ≤ 1 := (div_le_one (pow_pos (ap.trans_le le) _)).mpr
      (pow_le_pow_right₀ big (by decide))

theorem reach_cost (d : 0 < η) (ap : 0 < a) (le : (q:ℝ) ≤ a) :
    ((q*reachField η a:ℕ):ℝ)*η*a ≤ 1 := by
  have pos : 0 < η*a^2 := by positivity
  have u := Nat.floor_le (inv_pos.mpr pos).le
  rw [Nat.cast_mul]
  calc
    _ ≤ a*(η*a^2)⁻¹*η*a := by unfold reachField; gcongr
    _ = (η*a^2)⁻¹ * (η*a^2) := by ring
    _ = 1 := inv_mul_cancel₀ pos.ne'

end

/-! An explicit length at which both kinds of words fit and every long product has a lift. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

def reach (st : Stage t w G W s₀ B₀ L R δ ρ) (h : ℕ) :=
  reachField (st.frames.track h) (tower t 26789110)

theorem Chosen.long :
    (duration_p t w 18)^4 ≤ reach st h := by
  have z := st.index
  apply reach_lower cut.time.1 (tower_pos _ _)
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  · exact le_trans (by norm_num) st.powers.2.2.1
  · exact cut.probe.1.trans st.top

theorem Chosen.long_fit (le : (q:ℝ) ≤ tower t 26789110) :
    (q*reach st h)*2 ≤ 2^(t^27187999) ∧
    ((q*reach st h:ℕ):ℝ)*(4*st.frames.track h)+(tower t 27187999 ^ 100)⁻¹ ≤
      5*(tower t 26789110)⁻¹ := by
  have a := st.powers.1
  have k : ((q*reach st h:ℕ):ℝ)*st.frames.track h*tower t 26789110 ≤ 1 :=
    reach_cost cut.time.1 (tower_pos _ _) le
  obtain ⟨b,d⟩ := long_limits (tower_big a 26789110 (by decide))
    (tower_mono (a:=26789110) (b:=27187998) a (by decide)) (tower_raise (k:=27187998) (j:=27187999) a (by decide) (by omega))
    (st.base.trans cut.time.2.1) k
  refine ⟨?_,d⟩
  unfold tower at b
  exact_mod_cast b

end

/-! A fine cover of long products on the scalar block, with no separation assumed after compression. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

variable [FiniteDimensional ℝ F] [DecidableEq (Rot E')]

theorem Chosen.fine (u : v₂ ⊆ v₁) (le : (q:ℝ) ≤ tower t 26789110) :
    ∃ C : Finset (E' →L[ℝ] E'), C.card ≤ 2^(t^125500000) ∧
      ∀ X ∈ (relatives v₂ D₁)^(q*reach st h), ∃ A ∈ C,
        ‖op X-A‖ ≤ 5*(tower t 26789110)⁻¹ := by
  classical
  obtain ⟨l,b⟩ := cut.long_fit le
  have d := cut.time.1
  have a := projected st.full (cut.lifted u) (by positivity) l
  have f : relatives v₂ D₁ ⊆ symmetric (relatives v₂ D₁) :=
    fun _ m => mem_insert_of_mem (mem_union_left _ m)
  refine ⟨W.image (compress (L.comp M)),card_image_le.trans st.num,?_⟩
  intro X hx
  obtain ⟨A,m,z⟩ := a X (pow_subset_pow_left f hx)
  rw [Nat.cast_pow,Nat.cast_ofNat] at z
  exact ⟨_,mem_image_of_mem _ m,z.trans b⟩

theorem Chosen.long_cover (u : v₂ ⊆ v₁) (ne : v₂.Nonempty)
    {Z : Finset (Rot E')} (sub : Z ⊆ (relatives v₂ D₁)^(reach st h))
    (le : (q:ℝ) ≤ tower t 26789110) :
    ∃ C : Finset (E' →L[ℝ] E'), C.card ≤ 2^(t^125500000) ∧
      LongCover Z C q (5*(tower t 26789110)⁻¹) := by
  have g := sym_sub (W:=relatives v₂ D₁) (D:=Z) (a:=reach st h)
    (by rw [relative_symmetric ne]; exact sub)
  rw [relative_symmetric ne] at g
  obtain ⟨C,a,b⟩ := cut.fine u le
  rw [Nat.mul_comm, pow_mul] at b
  exact ⟨C,a,fun _ hx => b _ (pow_subset_pow_left g hx)⟩

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthFieldCase -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Remaining matrix question on one scalar space, after removing the selection parameters and ambient group. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

def CommonWords (t p : ℕ) (D : Finset (Rot E)) (J K : E →L[ℝ] E) (η : ℝ) :=
  ∀ k : ℕ, k+30 ≤ t →
    let c := tower t 26789110
    ∃ (P : Submodule ℝ E) (T : Finset (Rot E)), finrank ℝ P ≤ t^74275000 ∧
      forbidden J K P = P ∧
      Fixed D id P.starProjection (η*c^(k+30)) ∧
      Captures D id (t^74275000) (η*c^k) (c⁻¹+c⁻¹) P ∧
      T ⊆ D^(p^4) ∧ UDSeparated T (1/20000) ∧
      2^(finrank ℝ E*t^27187900) < T.card ∧
      (∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
      ∀ Q : Submodule ℝ E, 2*finrank ℝ Q ≤ finrank ℝ E →
        Fixed D id Q.starProjection (η*c^k) →
          ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*c⁻¹*‖v‖

structure FieldData (t p : ℕ) (s : Finset I) (B : I → Rot E)
    (J K : E →L[ℝ] E) (η : ℝ) : Prop where
  big : 120000000 ≤ t
  high : t^74349000 < finrank ℝ E
  dim : finrank ℝ E ≤ t^74650000
  large : tower t 26789110 ≤ (p:ℝ)
  low : (tower t 27187998)⁻¹ ≤ η
  small : η*tower t 26799110 ≤ ((p:ℝ)^24)⁻¹
  ne : s.Nonempty
  units : ScalarList J K
  left : Central s B J
  right : Central s B K
  rigid : ∀ u, Shrink s u (2^(t^101462800)) →
    Rigid (relatives u B) (fun U => op U) (t^74275000) (η*tower t 26799110)
  scalar : ∀ u, Shrink s u (2^(t^101462800)) → ∀ b ∈ u, ∀ Y,
    Rotations.Controlled u (fun i => (B b)⁻¹*B i) Y (η*tower t 26799110) →
      Fits Y J K (t^74275000) (tower t 26789110)⁻¹
  words : ∀ u, Shrink s u (2^(t^101462800)) →
    CommonWords t p (relatives u B) J K η
  cover : ∃ C : Finset (E →L[ℝ] E), C.card ≤ 2^(t^125500000) ∧
    ∀ X ∈ (relatives s B)^((2^(t^26789110))*reachField η (tower t 26789110)),
      ∃ A ∈ C, ‖op X-A‖ ≤ 5*(tower t 26789110)⁻¹

def FieldCase (t : ℕ) : Prop :=
  ∃ (p : ℕ) (I : Type) (_ : Finite I) (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E) (_ : DecidableEq (Rot E))
    (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E) (η : ℝ),
      FieldData t p s B J K η

end

/-! Passing to the residual scalar problem, including every quantitative requirement. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

variable [FiniteDimensional ℝ F] [DecidableEq (Rot E')]

theorem Chosen.residual :
    FieldData t (duration_p t w 18) v₁ D₁ J₁ K₁ (st.frames.track h) := by
  have a := st.index
  have f := cut.limits.2.2
  refine ⟨st.big,cut.size.1,cut.size.2.1.trans st.dim,?_,st.base.trans cut.time.2.1,
    ?_,cut.remain.2.1,cut.units,cut.left,cut.right,?_,?_,?_,?_⟩
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  · exact f.trans ((sub_le_self ρ (by have := cut.time.1; positivity)).trans st.top)
  · intro u hu P fixed
    exact cut.rigid hu P (fun _ hi => (fixed _ hi).trans f)
  · exact fun _ hu b hb => (cut.cells_all hu b hb).2
  · exact fun _ hu _ small => cut.simultaneous hu small
  exact cut.fine Subset.rfl (by rw [Nat.cast_pow,Nat.cast_ofNat,tower])

end

/-! The same explicit scalar obstruction at ratio 11/5 from the preliminary estimates. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem Remains.scalar (a : Remains t w) : FieldCase t := by
  obtain ⟨F,f₁,f₂,f₃,f₄,G,W,E,e₁,e₂,e₃,s,B,L,R,δ,ρ,st⟩ := a
  obtain ⟨h,E',g₁,g₂,g₃,v,D,M,N,J,K,cut⟩ := st.scalar
  classical
  exact ⟨duration_p t w 18,↥G,inferInstance,E',g₁,g₂,g₃,inferInstance,
    v,D,J,K,st.frames.track h,Chosen.residual cut⟩

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthRankMotion -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The rank selection argument of Growth.Sieve.Flexible.rank_step, specialized below to field projections. Adapted from FlexRank.lean (23 December 2026). -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

/-- At round i+1, a larger invariant projection would have to fit the
same dimension cap as every other permitted extension. -/
theorem rank_increment {A : Type} (allowed : ℕ → A → Prop) (rank : A → ℕ)
    (B N : ℕ) (pos : 0 < N) (bound : ∀ i ≤ N, ∀ a, allowed i a → rank a ≤ B)
    (seed : ∃ a, allowed 0 a) :
    ∃ i < N, ∃ a, allowed i a ∧
      ∀ b, allowed (i+1) b → ∀ r, rank a + r ≤ rank b → N*r ≤ B := by
  by_contra bad
  have chain : ∀ i, i ≤ N → ∃ a, allowed i a ∧ i * (B+1) ≤ N * rank a := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨a,ha⟩ := seed
      exact ⟨a, ha, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨a,ha,h⟩ := ih (by omega)
      have fail : ¬ ∀ b, allowed (i+1) b → ∀ r, rank a + r ≤ rank b → N*r ≤ B :=
        fun good => bad ⟨i,hi,a,ha,good⟩
      obtain ⟨b,hb,r,add,w⟩ : ∃ b, allowed (i+1) b ∧
          ∃ r, rank a + r ≤ rank b ∧ B < N*r := by
        push Not at fail
        exact fail
      refine ⟨b,hb,?_⟩
      have q := Nat.mul_le_mul_left N add
      rw [Nat.mul_add] at q
      rw [Nat.succ_mul]
      omega
  obtain ⟨a,ha,h⟩ := chain N le_rfl
  have q := Nat.mul_le_mul_left N (bound N le_rfl a ha)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

end

/-! Two equivalent estimates for approximate inclusion and the effect on dimension. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

structure AlmostIn (P C : Submodule ℝ E) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  small : δ ≤ 1/4
  inwards : ∀ x ∈ P, ‖Cᗮ.starProjection x‖ ≤ δ*‖x‖
  outwards : ∀ x ∈ Cᗮ, ‖P.starProjection x‖ ≤ δ*‖x‖

theorem contained (cap : Captures D id r η δ C)
    (lo : 0 ≤ δ) (hi : δ ≤ 1/4) (rank : finrank ℝ P ≤ r)
    (fix : Fixed D id P.starProjection η) : AlmostIn P C δ :=
  ⟨lo,hi,fun _ hx => cap.dual rank fix hx lo,fun _ hx => cap.unit rank fix hx⟩

theorem proj_mem (P : Submodule ℝ E) (x : E) : P.starProjection x ∈ P :=
  (P.orthogonalProjectionOnto x).prop

theorem proj_zero (h : x ∈ P) : Pᗮ.starProjection x = 0 := by
  rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
  exact h

theorem perp_zero (h : x ∈ Pᗮ) : P.starProjection x = 0 :=
  (starProjection_apply_eq_zero_iff _).mpr h

theorem proj_lower (P : Submodule ℝ E) (x : E) :
    ‖x‖ ≤ ‖P.starProjection x‖ + ‖Pᗮ.starProjection x‖ :=
  (congrArg norm (starProjection_add_starProjection_orthogonal (K:=P) x)).symm.le.trans
    (norm_add_le _ _)

theorem AlmostIn.upper (a : AlmostIn P C δ) (hx : x ∈ P) :
    ‖x‖ ≤ 2*‖C.starProjection x‖ := by
  linarith only [a.inwards _ hx,proj_lower C x,mul_le_mul_of_nonneg_right a.small
    (norm_nonneg x),norm_nonneg x]

theorem AlmostIn.inf (a : AlmostIn P C δ) : P ⊓ Cᗮ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot,← norm_le_zero_iff]
  have b := a.upper hx.1
  rw [perp_zero hx.2,norm_zero,mul_zero] at b
  exact b

end

/-! A common capturing space pays for mutually orthogonal nearly invariant projections in full. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem orthogonal_parts (sep : Q ≤ Pᗮ) (hx : x ∈ P ⊔ Q) :
    P.starProjection x + Q.starProjection x = x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,map_add,starProjection_eq_self_iff.mpr hu,starProjection_eq_self_iff.mpr hv,
    perp_zero (sep hv),perp_zero (perp_symmetry sep hu),add_zero,zero_add]

theorem orthogonal_sum (sep : Q ≤ Pᗮ) :
    finrank ℝ (P ⊔ Q : Submodule ℝ E) = finrank ℝ P + finrank ℝ Q := by
  have e : P ⊓ Q = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left P sep).trans (inf_orthogonal_eq_bot P).le)
  have v := finrank_sup_add_finrank_inf_eq P Q
  rwa [e,finrank_bot,add_zero] at v

theorem AlmostIn.rank_sum (a : AlmostIn P C δ) (b : AlmostIn Q C δ) (sep : Q ≤ Pᗮ) :
    finrank ℝ P + finrank ℝ Q ≤ finrank ℝ C := by
  have e : (P ⊔ Q) ⊓ Cᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    rw [Submodule.mem_bot,← norm_le_zero_iff]
    have u := norm_add_le (P.starProjection x) (Q.starProjection x)
    rw [orthogonal_parts sep hx.1] at u
    linarith only [a.outwards _ hx.2,b.outwards _ hx.2,u,
      mul_le_mul_of_nonneg_right a.small (norm_nonneg x)]
  have z := finrank_sup_add_finrank_inf_eq (P ⊔ Q) Cᗮ
  rw [e,finrank_bot,orthogonal_sum sep] at z
  have u := Submodule.finrank_le ((P ⊔ Q) ⊔ Cᗮ)
  have v := C.finrank_add_finrank_orthogonal
  omega

end

/-! The additional part of the common projection and its complement. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

def extra (P C : Submodule ℝ E) := Pᗮ ⊓ C
def mergeSpace (P C : Submodule ℝ E) := P ⊔ extra P C

omit [FiniteDimensional ℝ E] in
theorem extra_le : extra P C ≤ C := inf_le_right

omit [FiniteDimensional ℝ E] in
theorem extra_perp : extra P C ≤ Pᗮ := inf_le_left

theorem extra_split (h : x ∈ (extra P C)ᗮ) :
    ∃ v ∈ P, ∃ y ∈ Cᗮ, v+y=x := by
  have e : (extra P C)ᗮ = P ⊔ Cᗮ := by
    rw [extra,← orthogonal_orthogonal (K:=P ⊔ Cᗮ),← inf_orthogonal,
      orthogonal_orthogonal]
  exact Submodule.mem_sup.mp (e ▸ h)

theorem AlmostIn.extra_rank (a : AlmostIn P C δ) :
    finrank ℝ P + finrank ℝ (extra P C) ≤ finrank ℝ C := by
  refine a.rank_sum ⟨a.pos,a.small,?_,?_⟩ extra_perp
  · intro x hx
    rw [proj_zero (extra_le hx),norm_zero]
    exact mul_nonneg a.pos (norm_nonneg _)
  · intro x hx
    rw [perp_zero (orthogonal_le extra_le hx),norm_zero]
    exact mul_nonneg a.pos (norm_nonneg _)

theorem AlmostIn.merge_rank (a : AlmostIn P C δ) :
    finrank ℝ (mergeSpace P C) ≤ finrank ℝ C :=
  (orthogonal_sum extra_perp).le.trans a.extra_rank

end

/-! Stable control of the distance to the extra space using the two original projections. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem AlmostIn.decompose (a : AlmostIn P C δ)
    (vP : v ∈ P) (yC : y ∈ Cᗮ) (e : v+y=x) :
    ‖v‖ + ‖y‖ ≤ 2*(‖P.starProjection x‖ + ‖Cᗮ.starProjection x‖) := by
  subst x
  rw [map_add,map_add,starProjection_eq_self_iff.mpr vP,starProjection_eq_self_iff.mpr yC]
  have u := norm_sub_le (v+P.starProjection y) (P.starProjection y)
  have f := norm_sub_le (Cᗮ.starProjection v+y) (Cᗮ.starProjection v)
  rw [add_sub_cancel_right] at u
  rw [add_sub_cancel_left] at f
  linarith only [u,f,a.outwards _ yC,a.inwards _ vP,
    mul_le_mul_of_nonneg_right a.small (norm_nonneg v),
    mul_le_mul_of_nonneg_right a.small (norm_nonneg y),norm_nonneg v,norm_nonneg y]

theorem proj_nested (h : P ≤ C) (x : E) :
    P.starProjection (C.starProjection x) = P.starProjection x :=
  DFunLike.congr_fun (starProjection_comp_starProjection_of_le h) x

theorem AlmostIn.distance (a : AlmostIn P C δ) (x : E) :
    ‖(extra P C)ᗮ.starProjection x‖ ≤
      2*(‖P.starProjection x‖ + ‖Cᗮ.starProjection x‖) := by
  obtain ⟨v,vP,y,yC,h⟩ := extra_split (proj_mem (extra P C)ᗮ x)
  have u := a.decompose vP yC h
  rw [proj_nested (perp_symmetry extra_perp),proj_nested (orthogonal_le extra_le)] at u
  exact (congrArg norm h).symm.le.trans ((norm_add_le _ _).trans u)

end

/-! The enlarged exceptional space contains the first one exactly and retains the common bound. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem AlmostIn.merge_away (a : AlmostIn P C δ)
    (hx : x ∈ (mergeSpace P C)ᗮ) : ‖C.starProjection x‖ ≤ 2*δ*‖x‖ := by
  have xp := orthogonal_le (show P ≤ mergeSpace P C from le_sup_left) hx
  have xs := orthogonal_le (show extra P C ≤ mergeSpace P C from le_sup_right) hx
  obtain ⟨v,vP,y,yC,e⟩ := extra_split xs
  have b := a.decompose vP yC e
  rw [perp_zero xp,norm_zero,zero_add] at b
  have yl : ‖y‖ ≤ 2*‖x‖ := by
    linarith only [b,norm_nonneg v,Cᗮ.norm_starProjection_apply_le x]
  have small := (a.outwards _ yC).trans (mul_le_mul_of_nonneg_left yl a.pos)
  have z := perp_zero xp
  rw [← e,map_add,starProjection_eq_self_iff.mpr vP] at z
  rw [← neg_eq_iff_add_eq_zero.mpr z,norm_neg] at small
  refine le_trans ?_ (show δ*(2*‖x‖) ≤ 2*δ*‖x‖ by exact le_of_eq (by ring))
  rw [← e,map_add,perp_zero yC,add_zero]
  rw [← e] at small
  exact (C.norm_starProjection_apply_le v).trans small

theorem AlmostIn.merge_capture (a : AlmostIn P C δ)
    (cap : Captures D id r η δ C) :
    Captures D id r η (3*δ) (mergeSpace P C) := by
  intro L rk f x hx n
  have m := a.merge_away hx
  have u := (L.norm_starProjection_apply_le _).trans m
  have v := (cap.unit rk f (proj_mem Cᗮ x)).trans
    (mul_le_mul_of_nonneg_left (Cᗮ.norm_starProjection_apply_le x) a.pos)
  rw [n,mul_one] at u v
  rw [← starProjection_add_starProjection_orthogonal (K:=C) x,map_add]
  exact (norm_add_le _ _).trans (by linarith only [u,v])

end

/-! Mobility of an intersection at controlled angles. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem proj_motion (h : commError P.starProjection X ≤ η) (hx : x ∈ P) :
    ‖Pᗮ.starProjection (X x)‖ ≤ η*‖x‖ := by
  have e := ((P.starProjection*op X - op X*P.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _ at e
  rw [starProjection_eq_self_iff.mpr hx,norm_sub_rev] at e
  rw [starProjection_orthogonal]
  exact e

theorem proj_off (h : commError P.starProjection X ≤ η) (hx : x ∈ Pᗮ) :
    ‖P.starProjection (X x)‖ ≤ η*‖x‖ := by
  have e := ((P.starProjection*op X - op X*P.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _ at e
  rwa [perp_zero hx,map_zero,sub_zero] at e

theorem proj_compare (h : P ≤ C) (x : E) : ‖P.starProjection x‖ ≤ ‖C.starProjection x‖ :=
  (congrArg norm (proj_nested h x)).symm.le.trans (P.norm_starProjection_apply_le _)

theorem AlmostIn.motion (a : AlmostIn P C δ)
    (p₁ : commError P.starProjection X ≤ η) (c₁ : commError C.starProjection X ≤ η)
    (h : x ∈ extra P C) : ‖(extra P C)ᗮ.starProjection (X x)‖ ≤ 4*η*‖x‖ :=
  (a.distance _).trans (by linarith only [proj_motion c₁ (extra_le h),proj_off p₁ (extra_perp h)])

end

/-! Both off-diagonal blocks control the commutator, with no inverse-closure hypothesis. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem AlmostIn.off (a : AlmostIn P C δ) (e : 0 ≤ η)
    (p₁ : commError P.starProjection X ≤ η) (c₁ : commError C.starProjection X ≤ η)
    (h : x ∈ (extra P C)ᗮ) : ‖(extra P C).starProjection (X x)‖ ≤ 4*η*‖x‖ := by
  obtain ⟨v,hv,y,hy,z⟩ := extra_split h
  have f := a.decompose hv hy z
  have d : ‖v‖ + ‖y‖ ≤ 4*‖x‖ := by
    linarith only [f,P.norm_starProjection_apply_le x,Cᗮ.norm_starProjection_apply_le x]
  have k := mul_le_mul_of_nonneg_left d e
  have g := (proj_compare (extra_perp (P:=P) (C:=C)) (X v)).trans (proj_motion p₁ hv)
  have i := (proj_compare (extra_le (P:=P) (C:=C)) (X y)).trans (proj_off c₁ hy)
  subst x
  rw [map_add,map_add]
  exact (norm_add_le _ _).trans (by linarith only [k,g,i])

theorem two_sides (e : 0 ≤ η)
    (on : ∀ x ∈ P, ‖Pᗮ.starProjection (X x)‖ ≤ η*‖x‖)
    (off : ∀ x ∈ Pᗮ, ‖P.starProjection (X x)‖ ≤ η*‖x‖) :
    commError P.starProjection X ≤ 2*η := by
  let S := P.starProjection*op X-op X*P.starProjection
  have l (x : E) (h : x ∈ P) : ‖S x‖ ≤ η*‖x‖ := by
    change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _
    rw [starProjection_eq_self_iff.mpr h,norm_sub_rev]
    have v := on x h
    rw [starProjection_orthogonal] at v
    exact v
  have r (x : E) (h : x ∈ Pᗮ) : ‖S x‖ ≤ η*‖x‖ := by
    change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _
    rw [perp_zero h,map_zero,sub_zero]
    exact off _ h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖S x‖ ≤ _
  have u := (l _ (proj_mem P x)).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) e)
  have v := (r _ (proj_mem Pᗮ x)).trans
    (mul_le_mul_of_nonneg_left (Pᗮ.norm_starProjection_apply_le x) e)
  have f := (norm_add_le _ _).trans (add_le_add u v)
  rwa [← map_add,starProjection_add_starProjection_orthogonal,← two_mul,← mul_assoc] at f

end

/-! The exact nested exceptional spaces have commutator error at most nine times the larger input error. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem orthogonal_projection_sum (sep : Q ≤ Pᗮ) :
    (P ⊔ Q : Submodule ℝ E).starProjection = P.starProjection + Q.starProjection := by
  ext x
  have f := orthogonal_parts sep (proj_mem (P ⊔ Q) x)
  rw [proj_nested le_sup_left,proj_nested le_sup_right] at f
  exact f.symm

theorem AlmostIn.extra_fixed (a : AlmostIn P C δ) (e : 0 ≤ η)
    (fp : Fixed D id P.starProjection η) (fc : Fixed D id C.starProjection η) :
    Fixed D id (extra P C).starProjection (8*η) := by
  intro X hx
  rw [show 8*η=2*(4*η) by ring]
  exact two_sides (by positivity)
    (fun _ h => a.motion (fp _ hx) (fc _ hx) h)
    (fun _ h => a.off e (fp _ hx) (fc _ hx) h)

theorem AlmostIn.merge_fixed (a : AlmostIn P C δ) (e : 0 ≤ η)
    (fp : Fixed D id P.starProjection η) (fc : Fixed D id C.starProjection η) :
    Fixed D id (mergeSpace P C).starProjection (9*η) := by
  intro X hx
  have f := a.extra_fixed e fp fc X hx
  rw [mergeSpace,orthogonal_projection_sum extra_perp,commError,add_mul,mul_add,
    add_sub_add_comm,show 9*η=η+8*η by ring]
  exact (norm_add_le _ _).trans (add_le_add (fp _ hx) f)

end

/-! Closure of nested exceptional spaces under the scalar operators. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem field_closed : forbidden J K P = P ↔
    (∀ x ∈ P, J x ∈ P) ∧ (∀ x ∈ P, K x ∈ P) := by
  constructor
  · intro eq
    have l : P.map J.toLinearMap ≤ P :=
      (show P.map J.toLinearMap ≤ forbidden J K P from le_trans le_sup_right le_sup_left).trans eq.le
    have r : P.map K.toLinearMap ≤ P :=
      (show P.map K.toLinearMap ≤ forbidden J K P from le_trans le_sup_left le_sup_right).trans eq.le
    exact ⟨fun _ hx => l ⟨_,hx,rfl⟩,fun _ hx => r ⟨_,hx,rfl⟩⟩
  rintro ⟨l,r⟩
  refine le_antisymm (sup_le (sup_le le_rfl ?_) (sup_le ?_ ?_)) (le_trans le_sup_left le_sup_left)
  · rintro _ ⟨x,hx,rfl⟩
    exact l x hx
  · rintro _ ⟨x,hx,rfl⟩
    exact r x hx
  · rintro _ ⟨x,hx,rfl⟩
    exact l _ (r x hx)

theorem extra_field (s : ScalarList J K) (f : forbidden J K P = P)
    (g : forbidden J K C = C) : forbidden J K (extra P C) = extra P C := by
  obtain ⟨j,k,_⟩ := field_skew s
  obtain ⟨l,r⟩ := field_closed.mp f
  obtain ⟨l',r'⟩ := field_closed.mp g
  exact field_closed.mpr
    ⟨fun x hx => ⟨skew_preserves_orthogonal j l hx.1,l' x hx.2⟩,
     fun x hx => ⟨skew_preserves_orthogonal k r hx.1,r' x hx.2⟩⟩

theorem merge_field (s : ScalarList J K) (f : forbidden J K P = P)
    (g : forbidden J K C = C) : forbidden J K (mergeSpace P C) = mergeSpace P C := by
  obtain ⟨l,r⟩ := field_closed.mp f
  obtain ⟨a,b⟩ := field_closed.mp (extra_field s f g)
  refine field_closed.mpr ⟨?_,?_⟩
  all_goals
    intro x hx
    obtain ⟨v,hv,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
  · exact Submodule.add_mem_sup (l _ hv) (a _ hy)
  · exact Submodule.add_mem_sup (r _ hv) (b _ hy)

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthRankConclusion -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A rank increment small for all subsequent affordable restrictions and all admissible field projections. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

def Allowed (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (r b : ℕ) (θ : ℕ → ℝ) (i : ℕ) (a : Finset I × Submodule ℝ E) :=
  Shrink s a.1 (2^(i*b)) ∧ finrank ℝ a.2 ≤ r ∧
    forbidden J K a.2 = a.2 ∧ Fixed (relatives a.1 B) id a.2.starProjection (θ i)

structure WindowAt (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (r b N : ℕ) (θ : ℕ → ℝ) (i : ℕ) (u : Finset I) (P : Submodule ℝ E) : Prop where
  step : i < N
  sub : Shrink s u (2^(i*b))
  rank : finrank ℝ P ≤ r
  field : forbidden J K P = P
  fixed : Fixed (relatives u B) id P.starProjection (θ i)
  next : ∀ v, Shrink u v (2^b) → ∀ C : Submodule ℝ E,
    finrank ℝ C ≤ r → forbidden J K C = C →
      Fixed (relatives v B) id C.starProjection (θ (i+1)) →
        ∀ j, finrank ℝ P + j ≤ finrank ℝ C → N*j ≤ r

theorem select_window (ne : s.Nonempty) (np : 0 < N) (pos : 0 ≤ θ 0) :
    ∃ (i : ℕ) (u : Finset I) (P : Submodule ℝ E), WindowAt s B J K r b N θ i u P := by
  have seed : Allowed s B J K r b θ 0 (s,⊥) := by
    refine ⟨stay ne _,by simp,?_,?_⟩
    · change forbidden J K (⊥ : Submodule ℝ E) = ⊥
      simp [forbidden]
    · intro X _
      simp only [commError,starProjection_bot,zero_mul,mul_zero,sub_self,norm_zero]
      exact pos
  obtain ⟨i,h,⟨u,P⟩,⟨a,k,f,g⟩,z⟩ :=
    rank_increment (Allowed s B J K r b θ) (fun y => finrank ℝ y.2)
      r N np (fun _ _ _ y => y.2.1) ⟨_,seed⟩
  refine ⟨i,u,P,h,a,k,f,g,?_⟩
  intro v sub C rk field fixed
  exact z (v,C) ⟨by rw [Nat.succ_mul]; exact add_cost a sub,rk,field,fixed⟩

end

/-! One nearly fixed field space works for all later tests on a further family. It contains the initially chosen space exactly. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

structure Extension (J K : E →L[ℝ] E) (D : Finset (Rot E)) (P C : Submodule ℝ E)
    (r N : ℕ) (η σ δ : ℝ) : Prop where
  le : P ≤ C
  rank : finrank ℝ C ≤ r
  added : N*finrank ℝ (extra P C) ≤ r
  field : forbidden J K C = C
  fixed : Fixed D id C.starProjection σ
  cap : Captures D id r η δ C

theorem WindowAt.capture (a : WindowAt s B J K r b N θ i u P)
    (cut : Shrink u v (2^b)) (jk : ScalarList J K)
    (left : Central s B J) (right : Central s B K)
    (hard : Rigid (relatives v B) (fun U => op U) r ρ) (size : 5*r ≤ finrank ℝ E)
    (big : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (ep : 0 ≤ η) (low : θ i ≤ η) (high : 9*((m:ℝ)^30*η) ≤ θ (i+1))
    (upper : θ (i+1) ≤ ρ) :
    ∃ C, Extension J K (relatives v B) P C r N η (θ (i+1))
      (3*((m:ℝ)⁻¹+(m:ℝ)⁻¹)) := by
  have one : 1 ≤ (m:ℝ) := by linarith
  have p := a.sub.1
  have l : Central v B J := fun _ h => left _ (p (cut.1 h))
  have k : Central v B K := fun _ h => right _ (p (cut.1 h))
  have e : η ≤ (m:ℝ)^30*η := le_mul_of_one_le_left ep (one_le_pow₀ one)
  have g : (m:ℝ)^30*η ≤ θ (i+1) := by linarith
  obtain ⟨Q,rk,f,fix,cap⟩ := field_capture jk (fun _ x => central_rel l x)
    (fun _ x => central_rel k x) hard size big dim ep (g.trans upper)
  have fp : Fixed (relatives v B) id P.starProjection η :=
    fun _ x => (a.fixed _ (rel_sub cut.1 x)).trans low
  have num := inv_small big (by decide : 1 ≤ (1:ℕ))
  rw [pow_one] at num
  have near := contained cap (by positivity) (by linarith only [num]) a.rank fp
  have mn := near.merge_rank.trans rk
  have field := merge_field jk a.field f
  have fixed : Fixed (relatives v B) id (mergeSpace P Q).starProjection (θ (i+1)) :=
    fun _ x => (near.merge_fixed (ep.trans e) (fun _ y => (fp _ y).trans e) fix _ x).trans high
  refine ⟨mergeSpace P Q,le_sup_left,mn,?_,field,fixed,near.merge_capture cap⟩
  apply a.next v cut _ mn field fixed
  exact (finrank_add_inf_finrank_orthogonal (show P ≤ mergeSpace P Q from le_sup_left)).le

end

/-! All almost invariant subspaces of the complementary space have a much smaller dimension bound. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

omit [DecidableEq (Rot E)] in
theorem Extension.residual_rank (z : Extension J K D P C r N η σ δ)
    (lo : 0 ≤ δ) (tiny : δ ≤ 1/4) (sub : T ≤ Pᗮ)
    (rank : finrank ℝ T ≤ r) (fix : Fixed D id T.starProjection η) :
    N*finrank ℝ T ≤ r := by
  have u : AlmostIn P C δ := by
    refine ⟨lo,tiny,?_,?_⟩
    · intro x hx
      rw [proj_zero (z.le hx),norm_zero]
      exact mul_nonneg lo (norm_nonneg _)
    intro x hx
    rw [perp_zero (orthogonal_le z.le hx),norm_zero]
    exact mul_nonneg lo (norm_nonneg _)
  have w := u.rank_sum (contained z.cap lo tiny rank fix) sub
  have f : finrank ℝ P + finrank ℝ (extra P C) = finrank ℝ C :=
    finrank_add_inf_finrank_orthogonal z.le
  exact (Nat.mul_le_mul_left N (by omega : finrank ℝ T ≤ finrank ℝ (extra P C))).trans z.added

end

/-! A finite rank schedule for the scalar block. The logarithmic error growth is smaller than one full tolerance step. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {i t d : ℕ}

def rankStep (t : ℕ) := tower t 100000

def rankTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  η * (tower t 26789110)^k * (rankStep t ^ 32)^i

theorem rank_width (a : 120000000 ≤ t) :
    80000 ≤ rankStep t ∧ ((t^74650000:ℕ):ℝ) ≤ rankStep t ∧
    (rankStep t ^ 32)^(t^26570000) ≤ tower t 26789110 := by
  have b : 6000001 ≤ t := by omega
  have p : 0 < t := by omega
  refine ⟨tower_big b _ (by decide),?_,?_⟩
  · have e : t^74650000 ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    unfold rankStep tower
    exact_mod_cast e.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right p (by decide : 2 ≤ (100000:ℕ))))
  unfold rankStep tower
  rw [← pow_mul,← pow_mul,← mul_assoc,mul_right_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ (by omega : 32 ≤ t)).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right p (by decide))))

theorem rank_range (a : 120000000 ≤ t) (ep : 0 ≤ η) (fit : i ≤ t^26570000) :
    η*(tower t 26789110)^k ≤ rankTime t k η i ∧
      rankTime t k η i ≤ η*(tower t 26789110)^(k+1) := by
  have p := tower_one t 100000
  have m := mul_nonneg ep (pow_nonneg (tower_pos t 26789110).le k)
  refine ⟨le_mul_of_one_le_right m (one_le_pow₀ (one_le_pow₀ p)),?_⟩
  rw [pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (one_le_pow₀ p) fit).trans
    (rank_width a).2.2) m

end

/-! Parameter bounds for each rank step and both types of label restrictions. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem rank_adjacent (a : 120000000 ≤ t) (ep : 0 ≤ η) (fit : i < t^26570000)
    (stop : k+1 ≤ t) :
    0 ≤ rankTime t k η i ∧
    rankTime t k η i ≤ rankStep t * rankTime t k η i ∧
    9*(rankStep t ^ 30*(rankStep t * rankTime t k η i)) ≤ rankTime t k η (i+1) ∧
    rankTime t k η (i+1) ≤ η*tower t 26799110 := by
  have p := (rank_width a).1
  have q : 0 ≤ rankTime t k η i := by
    unfold rankTime
    have := tower_pos t 26789110
    positivity
  refine ⟨q,le_mul_of_one_le_left q (by linarith),?_,?_⟩
  · have z := mul_le_mul_of_nonneg_right (show 9 ≤ rankStep t by linarith)
      (show 0 ≤ rankStep t ^ 30*(rankStep t * rankTime t k η i) by positivity)
    refine z.trans_eq ?_
    simp only [rankTime,pow_succ _ i]
    ring
  exact (rank_range a ep fit).2.trans
    (mul_le_mul_of_nonneg_left (tower_raise (by omega) (by decide) stop) ep)

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem rank_labels (tp : 0 < t) (cap : b ≤ t^74892700) (fit : i ≤ t^26570000) :
    i*b ≤ t^101462800 :=
  (Nat.mul_le_mul fit cap).trans
    ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))

theorem FieldData.room (z : FieldData t p s B J K η) :
    0 < t ∧ 0 < η ∧ 5*t^74275000 ≤ finrank ℝ E ∧ (finrank ℝ E:ℝ) ≤ rankStep t := by
  have a := z.big
  have b : 0 < t := by omega
  refine ⟨b,(inv_pos.mpr (tower_pos _ _)).trans_le z.low,?_,
    (Nat.cast_le.mpr z.dim).trans (rank_width a).2.1⟩
  exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right b (by decide)).trans z.high.le))

end

/-! Choosing a stable subspace with or without a change of labels. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

abbrev Selected (t k b : ℕ) (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (η : ℝ) (i : ℕ) (u : Finset I) (P : Submodule ℝ E) :=
  WindowAt s B J K (t^74275000) b (t^26570000) (rankTime t k η) i u P

theorem FieldData.rank_choice (z : FieldData t p s B J K η) (k b : ℕ) :
    ∃ i u P, Selected t k b s B J K η i u P := by
  have h := z.room.1
  have d := z.room.2.1
  have c := tower_pos t 26789110
  apply select_window z.ne (by positivity)
  unfold rankTime
  rw [pow_zero]
  positivity

theorem FieldData.rank_fixed (z : FieldData t p s B J K η) (k : ℕ) :
    ∃ i P, Selected t k 0 s B J K η i s P := by
  obtain ⟨i,u,P,a⟩ := z.rank_choice k 0
  have c := a.sub.2.2
  rw [mul_zero,pow_zero,one_mul] at c
  have r := eq_of_subset_of_card_le a.sub.1 c
  subst u
  exact ⟨i,P,a⟩

theorem Selected.keep (d : Selected t k b s B J K η i u P)
    (tp : 0 < t) (cap : b ≤ t^74892700) (sub : Shrink u v (2^b)) :
    Shrink s v (2^(t^101462800)) := by
  have g := add_cost d.sub sub
  rw [← Nat.succ_mul] at g
  exact raise_cost g (rank_labels tp cap d.step)

end

/-! Extending a chosen field projection on every affordable subfamily. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

def localError (t : ℕ) := 3*((rankStep t)⁻¹+(rankStep t)⁻¹)

theorem Selected.extension (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) :
    ∃ C, Extension J K (relatives v B) P C (t^74275000) (t^26570000)
      (rankStep t * rankTime t k η i) (rankTime t k η (i+1)) (localError t) := by
  obtain ⟨tp,ep,room,dim⟩ := z.room
  obtain ⟨a,l,h,r⟩ := rank_adjacent z.big ep.le d.step stop
  have big := (rank_width z.big).1
  have x : ((2^(t^100000):ℕ):ℝ) = rankStep t := by
    rw [rankStep,tower,Nat.cast_pow,Nat.cast_ofNat]
  have y := d.capture sub z.units z.left z.right (z.rigid _ (d.keep tp cap sub)) room
    (m:=2^(t^100000)) (by rw [x]; exact big) (by rw [x]; exact dim)
    (a.trans l) l (by rw [x]; exact h) r
  rw [x] at y
  exact y

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem local_small (big : 120000000 ≤ t) :
    0 ≤ localError t ∧ localError t ≤ 1/4 := by
  have a := (rank_width big).1
  have b := inv_small a (by decide : 1 ≤ (1:ℕ))
  rw [pow_one] at b
  unfold localError
  exact ⟨by positivity,by linarith only [b]⟩

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem extra_count (tp : 0 < t) (h : t^26570000*n ≤ t^74275000) :
    n ≤ t^47705000 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos tp 26570000)
  rw [← pow_add]
  exact h

end

/-! The selected space adds at most t^47705000 directions after a restriction, even for real tests. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

theorem Selected.additional (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) :
    ∃ C, Extension J K (relatives v B) P C (t^74275000) (t^26570000)
      (rankStep t * rankTime t k η i) (rankTime t k η (i+1)) (localError t) ∧
      finrank ℝ C ≤ finrank ℝ P + t^47705000 := by
  obtain ⟨C,c⟩ := d.extension z cap stop sub
  have x := extra_count z.room.1 c.added
  exact ⟨C,c,(finrank_add_inf_finrank_orthogonal c.le).symm.le.trans
    (Nat.add_le_add_left x _)⟩

theorem Selected.small (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (orth : T ≤ Pᗮ) (half : 2*finrank ℝ T ≤ finrank ℝ E)
    (fix : Fixed (relatives v B) id T.starProjection (rankStep t*rankTime t k η i)) :
    finrank ℝ T ≤ t^47705000 := by
  obtain ⟨C,c⟩ := d.extension z cap stop sub
  obtain ⟨a,f⟩ := local_small z.big
  obtain ⟨tp,ep,_,_⟩ := z.room
  obtain ⟨l,g,h,r⟩ := rank_adjacent z.big ep.le d.step stop
  have w := (rank_width z.big).1
  have x := le_mul_of_one_le_left (l.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have fee : rankStep t*rankTime t k η i ≤ η*tower t 26799110 := by
    linarith only [x,l,g,h,r]
  have e := small_fixed (z.rigid _ (d.keep tp cap sub)) fee half fix
  exact extra_count tp (c.residual_rank a f orth e fix)

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthResidualRank -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The spectral cut of StableCut.lean with an exact range constraint and explicit rank bound. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem support_cut {θ : ℝ} (q : Below W Q θ)
    (symm : W.toLinearMap.IsSymmetric)
    (support : ∀ x, W x ∈ Pᗮ)
    (moves : Fixed D id W ε)
    (gp : 0 < g) (tp : 0 ≤ θ) :
    ∃ R : Submodule ℝ E, R ≤ Pᗮ ∧ finrank ℝ R ≤ finrank ℝ Q ∧
      Below W R (θ+(finrank ℝ E:ℝ)*g) ∧
      Fixed D id R.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*ε)) := by
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => a i-θ) gp
  let u : Finset (Fin (finrank ℝ E)) := {i | θ+x < a i}
  have low (i) (hi : i ∉ u) : a i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ a i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  have sep : Separated u a g := fun i hi j hj =>
    le_trans (by linarith [high i hi,low j hj] : g ≤ a i-a j) (le_abs_self _)
  have small := rayleigh_rank (P := axis b u)
    (fun _ hy => high_quad d (fun i hi => by linarith [high i hi]) hy) q gp
  rw [Fintype.card_fin] at bound

  refine ⟨axis b u,?_,small,(fun _ hy => low_quad d (fun i hi => by linarith [low i hi]) hy),?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    have y := support (b i)
    rw [d.eval] at y
    have z : a i ≠ 0 := by linarith [high i hi]
    have f := Pᗮ.smul_mem (a i)⁻¹ y
    rwa [inv_smul_smul₀ z] at f
  intro V hv
  have h := d.cut (X:=op V) sep gp (moves V hv)
  rwa [Fintype.card_fin] at h

end

/-! A singular-value bound on the complement of an approximate low-rank operator. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem left_gram (W : E →L[ℝ] E) (x : E) :
    ⟪(W*adjoint W) x,x⟫ = ‖adjoint W x‖^2 := by
  change ⟪W (adjoint W x),x⟫ = _
  rw [← adjoint_inner_right,real_inner_self_eq_norm_sq]

theorem restricted_zero (image : ∀ x, Z x ∈ Q) (hx : x ∈ Qᗮ) :
    adjoint Z x = 0 := by
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [adjoint_inner_left]
  exact (mem_orthogonal' _ _).mp hx _ (image _)

theorem gram_low (h : RankError W r δ) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ r ∧ Below (W*adjoint W) Q (δ^2) := by
  obtain ⟨Q,Z,k,f,z⟩ := h
  refine ⟨Q,k,?_⟩
  intro x hx
  have m := ((adjoint (W-Z)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((adjoint.norm_map _).le.trans z) (norm_nonneg _))
  rw [map_sub,sub_apply,restricted_zero f hx,sub_zero] at m
  rw [left_gram,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) m 2

theorem gram_residual (p : 0 ≤ ε) (small : δ ≤ ε^2)
    (low : Below (W*adjoint W) Q δ) : ‖Qᗮ.starProjection*W‖ ≤ ε := by
  rw [← adjoint.norm_map,transpose_mul,proj_adj]
  apply opNorm_le_bound _ p
  intro x
  have h := (low _ (proj_mem Qᗮ x)).trans
    (mul_le_mul_of_nonneg_right small (sq_nonneg _))
  rw [left_gram,← mul_pow] at h
  exact (le_of_sq_le_sq h (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Qᗮ.norm_starProjection_apply_le x) p)

end

/-! An almost invariant low-rank image inside the exact support. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem gram_projection (a : RankError W r δ) (norm : ‖W‖ ≤ 7)
    (support : ∀ x, W x ∈ Pᗮ) (move : Fixed D id W η) (pos : 0 < g)
    (ep : 0 ≤ ε) (tiny : δ^2+(finrank ℝ E:ℝ)*g ≤ ε^2) :
    ∃ Q : Submodule ℝ E, Q ≤ Pᗮ ∧ finrank ℝ Q ≤ r ∧
      Fixed D id Q.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*(14*η))) ∧
      ‖Qᗮ.starProjection * W‖ ≤ ε := by
  obtain ⟨S,s,u⟩ := gram_low a
  have sym : (W*adjoint W).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪W (adjoint W x),y⟫ = ⟪x,W (adjoint W y)⟫
    rw [← W.adjoint_inner_right,← W.adjoint_inner_left]
  have mov : Fixed D id (W*adjoint W) (14*η) := by
    intro X hx
    exact (commError_mul (move _ hx) ((commError_adjoint W _).le.trans (move _ hx))
      norm ((adjoint.norm_map _).le.trans norm)).trans_eq (by ring)
  obtain ⟨T,v,h,l,f⟩ := support_cut u sym (fun x => support (adjoint W x))
    mov pos (sq_nonneg _)
  exact ⟨T,v,h.trans s,f,gram_residual ep tiny l⟩

theorem rank_left (a : RankError W r δ) (small : ‖Z‖ ≤ 1) :
    RankError (Z*W) r δ := by
  obtain ⟨Q,V,rk,h,n⟩ := a
  refine ⟨Q.map Z.toLinearMap,Z*V,(finrank_map_le _ _).trans rk,
    fun x => ⟨V x,h x,rfl⟩,?_⟩
  rw [← mul_sub]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) small).trans n)

end

/-! The scalar term is bounded by the original norm and the rank deficiency. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem residual_norm (a : RankError (W-M) r δ) (m : Scaled M)
    (dim : 4*r ≤ finrank ℝ E) (wn : ‖vec W‖ ≤ 1) (small : √(finrank ℝ E:ℝ)*δ ≤ 1) :
    ‖vec M‖ ≤ 6 ∧ ‖M‖ ≤ 6 ∧ ‖W-M‖ ≤ 7 := by
  obtain ⟨Q,Z,k,range,f⟩ := a
  have e := (vec_small f).trans small
  rw [vec_sub,vec_sub,sub_sub,add_comm (vec M),norm_sub_rev] at e
  have u : ‖vec (Z+M)‖ ≤ 2 := by
    rw [vec_add]
    linarith only [e,wn,norm_sub_norm_le (vec Z + vec M) (vec W)]
  have z := low_hs m range (by omega) u
  have b := norm_sub_le (vec (Z+M)) (vec Z)
  rw [vec_add,add_sub_cancel_left] at b
  rw [vec_add] at u
  have ml : ‖vec M‖ ≤ 6 := by linarith only [b,z,u]
  have h := (norm_lt_vec M).trans ml
  have v := (norm_lt_vec W).trans wn
  exact ⟨ml,h,(norm_sub_le _ _).trans (by linarith)⟩

end

/-! After removing a fixed subspace, the matrix error has an almost fixed image orthogonal to that subspace. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem residual_cut (h : RankError (W-M) r δ) (m : Scaled M)
    (dim : 4*r ≤ finrank ℝ E) (wn : ‖vec W‖ ≤ 1) (small : √(finrank ℝ E:ℝ)*δ ≤ 1)
    (field : ∀ X ∈ D, M*op X = op X*M) (move : Fixed D id W η)
    (fixed : Fixed D id P.starProjection η)
    (pos : 0 < g) (ep : 0 ≤ ε) (tiny : δ^2+(finrank ℝ E:ℝ)*g ≤ ε^2) :
    ∃ Q : Submodule ℝ E, Q ≤ Pᗮ ∧ finrank ℝ Q ≤ r ∧
      Fixed D id Q.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*(14*(8*η)))) ∧
      ‖Qᗮ.starProjection * (Pᗮ.starProjection * (W-M))‖ ≤ ε := by
  have wf := (residual_norm h m dim wn small).2.2
  refine gram_projection (rank_left h Pᗮ.starProjection_norm_le)
    ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) Pᗮ.starProjection_norm_le).trans wf))
    (fun x => proj_mem Pᗮ ((W-M) x)) ?_ pos ep tiny
  intro X hx
  have f : commError Pᗮ.starProjection X ≤ η := by
    rw [commError,opposite,norm_sub_rev]
    exact fixed _ hx
  have e : commError (W-M) X ≤ η := by
    rw [commError,sub_mul,mul_sub,field X hx,sub_sub_sub_cancel_right]
    exact move _ hx
  exact (commError_mul f e Pᗮ.starProjection_norm_le wf).trans_eq (by ring)

end

/-! Choosing the gap and allowance for the range cut. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {a d : ℝ}

theorem residual_scale (big : 80000 ≤ a) (dp : 0 ≤ d) (dim : d ≤ a)
    (pos : 0 ≤ δ) (b : δ ≤ (a^12)⁻¹) (ep : 0 ≤ η) :
    √d * δ ≤ 1 ∧ δ^2 + d*(a^8)⁻¹ ≤ ((a^3)⁻¹)^2 ∧
    d^2 * (((a^8)⁻¹)⁻¹ * (14*(8*(a*η)))) ≤ a^12*η := by
  have one : 1 ≤ a := by linarith
  have ap : 0 < a := by linarith
  refine ⟨?_,?_,?_⟩
  · have s : √d ≤ a := Real.sqrt_le_iff.mpr
      ⟨ap.le,dim.trans (le_self_pow₀ one (by decide))⟩
    exact (mul_le_mul (s.trans (le_self_pow₀ one (by decide : 12 ≠ (0:ℕ)))) b pos
      (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  · refine (add_le_add (pow_le_pow_left₀ pos b 2)
      (mul_le_mul_of_nonneg_right dim (by positivity))).trans ?_
    field_simp
    have z := mul_le_mul_of_nonneg_left (by linarith : 2 ≤ a)
      (by positivity : 0 ≤ a^17)
    linarith only [z,one_le_pow₀ (n:=17) one]
  · rw [inv_inv]
    calc
      _ ≤ a^2*(a^8*(14*(8*(a*η)))) := by gcongr
      _ = 112*(a^11*η) := by ring
      _ ≤ a*(a^11*η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end

/-! The amount of time between cuts dominates the changes of all the reduced matrices. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

def testScale (t : ℕ) := tower t 1000

theorem FieldData.test_room (z : FieldData t p s B J K η) :
    80000 ≤ testScale t ∧ (finrank ℝ E:ℝ) ≤ testScale t ∧
      (testScale t)^12 ≤ rankStep t ∧
      4*(tower t 26789110)⁻¹ ≤ (testScale t ^ 12)⁻¹ ∧
      4*(8*t^74275000) ≤ finrank ℝ E := by
  have a := z.big
  have b : 6000001 ≤ t := by omega
  have tp := z.room.1
  have big : 80000 ≤ testScale t := tower_big b _ (by decide)
  have ap : 1 ≤ testScale t := by linarith
  refine ⟨big,?_,tower_raise b (by decide) (by omega),?_,?_⟩
  · have e : t^74650000 ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    unfold testScale tower
    exact_mod_cast z.dim.trans (e.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (1000:ℕ)))))
  · have e : testScale t ^ 13 ≤ tower t 26789110 := tower_raise b (by decide) (by omega)
    have x : 4 ≤ testScale t ^ 1 := by rw [pow_one]; linarith
    have f := one_div_le_one_div_of_le (show 0 < testScale t ^ 13 by positivity) e
    rw [one_div,one_div] at f
    exact (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 4)).trans
      (pay_inv ap x (by decide))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 4*8 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right tp (by decide)).trans z.high.le))

end

/-! A rank improvement on the large complement for every almost scalar operator. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

theorem Selected.rank_error (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i))
    (m : Scaled M) (field : ∀ X ∈ relatives v B, M*op X = op X*M)
    (a : RankError (W-M) (8*t^74275000) (4*(tower t 26789110)⁻¹)) :
    RankError (Pᗮ.starProjection*(W-M)) (t^47705000) ((testScale t)^3)⁻¹ := by
  obtain ⟨big,dim,step,small,room⟩ := z.test_room
  have p := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  have pos := tower_pos t 26789110
  obtain ⟨root,gap,fee⟩ := residual_scale big (Nat.cast_nonneg _) dim
    (by positivity) small p
  have fp : Fixed (relatives v B) id P.starProjection (testScale t * rankTime t k η i) :=
    fun _ h => (d.fixed _ (rel_sub sub.1 h)).trans (le_mul_of_one_le_left p (by linarith))
  obtain ⟨Q,h,r,f,w⟩ := residual_cut a m room n root field move fp
    (by positivity) (by positivity) gap
  have e := fee.trans (mul_le_mul_of_nonneg_right step p)
  exact rankError_proj (d.small z cap stop sub h (by omega) (fun _ x => (f _ x).trans e)) w

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthHarmonic -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The field terms commute with all relatives. The chosen test precision is smaller than the scalar tolerance. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem scalar_term (j : J*W = W*J) (k : K*W = W*K) (a b c d : ℝ) :
    (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K))*W =
      W*(((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K)) := by
  have h : J*K*W = W*(J*K) := by rw [mul_assoc,k,← mul_assoc,j,mul_assoc]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h,j,k]

theorem FieldData.controls (z : FieldData t p s B J K η) (sub : Shrink s v (2^(t^101462800)))
    (n : ‖vec W‖ ≤ 1) (small : σ ≤ η*tower t 26799110)
    (move : Fixed (relatives v B) id W σ) :
    Fits W J K (t^74275000) (tower t 26789110)⁻¹ := by
  obtain ⟨b,hb⟩ := sub.2.1
  refine z.scalar _ sub b hb W ⟨(norm_lt_vec W).trans n,?_⟩
  exact fun _ h => (move _ (rel_pair hb h)).trans small

theorem Selected.precision (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    testScale t * rankTime t k η i ≤ η*tower t 26799110 := by
  obtain ⟨a,g,h,l⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have r := (rank_width z.big).1
  have w := le_mul_of_one_le_left (a.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have e : testScale t ≤ rankStep t := tower_mono (by have := z.big; omega) (by decide)
  exact (mul_le_mul_of_nonneg_right e a).trans (by linarith only [a,g,h,l,w])

end

/-! The selected complement has uniformly improved scalar approximation for all permitted tests. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

theorem Selected.scalar (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i)) :
    ∃ a b c d : ℝ, RankError (Pᗮ.starProjection *
      (W - (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K))))
      (t^47705000) ((testScale t)^3)⁻¹ := by
  have keep := d.keep z.room.1 cap sub
  obtain ⟨a,e,f,g,h⟩ := z.controls keep n (d.precision z stop) move
  refine ⟨a,e,f,g,d.rank_error z cap stop sub n move (z.units.scaled a e f g) ?_ h⟩
  intro U hx
  have q := rel_sub keep.1 hx
  exact scalar_term (central_rel z.left q) (central_rel z.right q) _ _ _ _

end

/-! The full scalar component retains at least half its squared norm on the large complement. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem left_hs (P : Submodule ℝ E) (M : E →L[ℝ] E) :
    ‖vec (P.starProjection*M)‖ ≤ ‖vec M‖ := by
  have h := first_norm (vec M) P.starProjection
  rw [firstOp,mat_vec] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le)

theorem remaining_angle (s : Scaled M) (small : 4*finrank ℝ P ≤ finrank ℝ E) :
    ‖vec M‖^2 ≤ 2*⟪vec (Pᗮ.starProjection*M),vec M⟫ := by
  have h := s.angle (Z:=P.starProjection*M) (fun x => proj_mem P (M x)) small
  have k := mul_le_mul_of_nonneg_right (left_hs P M) (norm_nonneg (vec M))
  have a : Pᗮ.starProjection = 1 - P.starProjection := P.starProjection_orthogonal
  rw [a,sub_mul,one_mul,vec_sub,inner_sub_left,real_inner_self_eq_norm_sq]
  linarith only [h,k,le_abs_self ⟪vec (P.starProjection*M),vec M⟫]

theorem relative_rows (m : Scaled M) (image : ∀ x, Z x ∈ C)
    (dim : √(finrank ℝ C:ℝ) ≤ α*√(finrank ℝ E:ℝ)) (pos : 0 ≤ α) :
    |⟪vec Z,vec M⟫| ≤ ‖vec Z‖*(α*‖vec M‖) := by
  refine (rows_test image M).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right dim (norm_nonneg _)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left m.hs pos))

end

/-! Removal of the scalar part on a compressed harmonic matrix. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem scalar_small (a : Scaled M) (small : 4*finrank ℝ P ≤ finrank ℝ E)
    (kill : ⟪vec M,vec W⟫ = 0) (w : ‖vec W‖ ≤ 1)
    (image : ∀ x, Z x ∈ C) (dim : √(finrank ℝ C:ℝ) ≤ α*√(finrank ℝ E:ℝ))
    (fit : ‖vec (W-Pᗮ.starProjection*M-Z)‖ ≤ α) (tiny : α ≤ 1/8) :
    ‖vec M‖ ≤ 8*α := by
  have p := (norm_nonneg _).trans fit
  have u := remaining_angle a small
  have v := relative_rows a image dim p
  have n := norm_inner_le_norm (𝕜:=ℝ) (vec (W-Pᗮ.starProjection*M-Z)) (vec M)
  rw [Real.norm_eq_abs] at n
  have lower := (neg_le_abs _).trans
    (n.trans (mul_le_mul_of_nonneg_right fit (norm_nonneg _)))
  rw [vec_sub,vec_sub,inner_sub_left,inner_sub_left,real_inner_comm (vec M) (vec W),kill] at lower
  have t : ‖vec M‖^2 ≤ 2*(α*‖vec M‖ + ‖vec Z‖*(α*‖vec M‖)) := by
    linarith only [lower,u,(neg_le_abs _).trans v]
  have bound : ‖vec Z‖ ≤ 2+‖vec M‖ := by
    rw [vec_sub,vec_sub,norm_sub_rev] at fit
    have h := norm_sub_norm_le (vec Z) (vec W-vec (Pᗮ.starProjection*M))
    linarith only [h,fit,w,tiny,norm_sub_le (vec W) (vec (Pᗮ.starProjection*M)),left_hs Pᗮ M]
  by_cases z : ‖vec M‖ = 0
  · rw [z]; positivity
  have tv : ‖vec M‖ ≤ 2*(α+‖vec Z‖*α) := by
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
    linarith only [t]
  linarith only [tv,mul_le_mul_of_nonneg_right bound p,
    mul_le_mul_of_nonneg_left tiny (norm_nonneg (vec M))]

end

/-! An explicit Hilbert–Schmidt approximation for harmonic matrices supported on the selected complement. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

def ApproxRank (W : E →L[ℝ] E) (r : ℕ) (δ : ℝ) :=
  ∃ (C : Submodule ℝ E) (Z : E →L[ℝ] E), finrank ℝ C ≤ r ∧
    (∀ x, Z x ∈ C) ∧ ‖vec (W-Z)‖ ≤ δ

theorem harmonic_rank (a : Scaled M) (small : 4*finrank ℝ P ≤ finrank ℝ E)
    (kill : ⟪vec M,vec W⟫ = 0) (w : ‖vec W‖ ≤ 1) (support : Pᗮ.starProjection * W = W)
    (h : RankError (Pᗮ.starProjection * (W-M)) r δ)
    (dim : √(r:ℝ) ≤ α*√(finrank ℝ E:ℝ))
    (fit : √(finrank ℝ E:ℝ)*δ ≤ α) (tiny : α ≤ 1/8) :
    ApproxRank W r (9*α) := by
  rw [mul_sub,support] at h
  obtain ⟨Q,Z,k,f,u⟩ := h
  have lower := (Real.sqrt_le_sqrt (Nat.cast_le.mpr k)).trans dim
  have n := (vec_small u).trans fit
  have m := scalar_small a small kill w f lower n tiny
  refine ⟨Q,Z,k,f,?_⟩
  rw [vec_sub,vec_sub,sub_right_comm] at n
  rw [vec_sub]
  linarith only [n,m,left_hs Pᗮ M,norm_sub_norm_le (vec W-vec Z) (vec (Pᗮ.starProjection*M))]

end

/-! The square-root loss from the extra rank is at most one over t^12100000. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

theorem FieldData.mass_scale (z : FieldData t p s B J K η) :
    √(power t 47705000) ≤ (power t 12100000)⁻¹*√(finrank ℝ E:ℝ) ∧
    √(finrank ℝ E:ℝ)*((testScale t)^3)⁻¹ ≤ (power t 12100000)⁻¹ ∧
    (power t 12100000)⁻¹ ≤ 1/8 := by
  have t₀ := z.big
  have high : 6000001 ≤ t := by omega
  have a : 8 ≤ power t 12100000 := by
    unfold power
    exact_mod_cast (by omega : 8 ≤ t).trans (Nat.le_self_pow (by decide) _)
  have b : 0 < power t 12100000 := by linarith
  have h : power t 74349000 ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr z.high.le
  have d := (power_mono high (by decide : 12100000 ≤ (74349000:ℕ))).trans h
  obtain ⟨m,dim,_⟩ := z.test_room
  have s : 1 ≤ testScale t := by linarith
  refine ⟨?_,?_,by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) a⟩
  · rw [le_inv_mul_iff₀ b]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (power_pos high _).le,sq,power_mul,power_mul]
    exact (power_mono high (by decide : 71905000 ≤ (74349000:ℕ))).trans h
  · have k := Real.sqrt_le_iff.mpr
      ⟨le_trans zero_le_one s,dim.trans (le_self_pow₀ s (by decide))⟩
    refine (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ ((testScale t)^3)⁻¹)).trans ?_
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) b,one_mul]
    exact (mul_le_mul_of_nonneg_left (d.trans dim) (by positivity)).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ s (by decide)))

end

/-! A harmonic matrix supported on the large complement is uniformly near a low-rank matrix. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

theorem Selected.harmonic (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i))
    (harm : PairHarmonic J K (vec W)) (supp : Pᗮ.starProjection*W = W) :
    ApproxRank W (t^47705000) (9*(power t 12100000)⁻¹) := by
  obtain ⟨a,e,f,g,h⟩ := d.scalar z cap stop sub n move
  obtain ⟨dim,fit,tiny⟩ := z.mass_scale
  have l := z.room.2.2.1
  have r := d.rank
  exact harmonic_rank (z.units.scaled a e f g) (by omega) (harm a e f g)
    n supp h dim fit tiny

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthFourthMass -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A single projected column can be fixed to high precision by a small restriction of the labels. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open ContinuousLinearMap TensorProduct InnerProductSpace
variable [Finite I] [FiniteDimensional ℝ F] [DecidableEq (Rot E)]
  {b : ℕ} {V₀ : Submodule ℝ F} {ε : ℝ}

theorem shrink_record (R : Rot E → Rot F)
    (near : Fixed (relatives s B) R V₀.starProjection δ)
    (d : 0 ≤ δ) (ne : s.Nonempty) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ V₀ ≤ b) {y : F} (hy : y ∈ V₀) (norm : ‖y‖ ≤ 1) :
    ∃ z ∈ s, ∃ v, Shrink s v (2^b) ∧ ∀ i ∈ v, ∀ j ∈ v,
      ‖R ((B z)⁻¹*B i) y-R ((B z)⁻¹*B j) y‖ ≤ ε := by
  obtain ⟨z,hz⟩ := ne
  have f : Fixed s (fun i => R ((B z)⁻¹*B i)) V₀.starProjection δ :=
    fun _ h => near _ (rel_pair hz h)
  obtain ⟨g,c,h⟩ := record_one f d fit room ⟨y,hy⟩ norm
  obtain ⟨v,sub,_,p,same⟩ := select_color g s (fun i => op (B i)) (-1) ⟨z,hz⟩
  refine ⟨z,hz,v,labels_keep ⟨z,hz⟩ sub (B:=B) (p.trans (Nat.mul_le_mul_right _ c)),?_⟩
  exact fun i hi j hj => h i (sub hi) j (sub hj) (same _ hi _ hj)

variable [FiniteDimensional ℝ E] {H : Submodule ℝ (E ⊗[ℝ] E)}

omit [FiniteDimensional ℝ F] in
theorem fix_matrix (near : Fixed (relatives s B) (fun U => congrIsometry U U) H.starProjection δ)
    (d : 0 ≤ δ) (ne : s.Nonempty) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ H ≤ b) {Y : E ⊗[ℝ] E} (hy : Y ∈ H) (norm : ‖Y‖ ≤ 1) :
    ∃ v, Shrink s v (2^b) ∧ Fixed (relatives v B) id (mat Y) ε := by
  obtain ⟨z,_,v,c,h⟩ := shrink_record _ near d ne fit room hy norm
  refine ⟨v,c,?_⟩
  intro X hx
  obtain ⟨i,hi,j,hj,rfl⟩ := unpack hx
  rw [id_eq,← act_rebase (B z),← mat_act,← mat_act,← map_sub]
  exact (mat_op _).trans (h i hi j hj)

end

/-! Every unit vector of a small supported harmonic pair space has a short rank approximation. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable [Finite I] {L₀ : Submodule ℝ (E ⊗[ℝ] E)}

omit [Finite I] [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem matrix_fee (a : 120000000 ≤ t) (size : n ≤ t^47704700) :
    (t^27187998+3)*n ≤ t^74892700 := by
  have tp : 0 < t := by omega
  have c := pow_pos tp 27187998
  have h : t^27187998+3 ≤ t^27187999 := by
    rw [pow_succ' _ 27187998]
    have l := Nat.mul_le_mul_right (t^27187998) (by omega : 4 ≤ t)
    omega
  rw [show 74892700 = 27187999 + 47704700 + 1 by decide, pow_succ]
  exact ((Nat.mul_le_mul h size).trans (pow_add _ _ _).symm.le).trans
    (Nat.le_mul_of_pos_right _ tp)

theorem Selected.matrix_space (d : Selected t k (t^74892700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (small : finrank ℝ L₀ ≤ t^47704700)
    (near : Fixed (relatives u B) (fun U => congrIsometry U U) L₀.starProjection σ)
    (sp : 0 ≤ σ) (fee : 4*σ ≤ testScale t * rankTime t k η i)
    (x : E ⊗[ℝ] E) (hx : x ∈ L₀) (n : ‖x‖ ≤ 1)
    (harm : PairHarmonic J K x) (supp : Pᗮ.starProjection * mat x = mat x) :
    ApproxRank (mat x) (t^47705000) (9*(power t 12100000)⁻¹) := by
  have h := z.room.2.1
  have a := (rank_range (k:=k) z.big h.le d.step.le).1
  have b := le_mul_of_one_le_right h.le (one_le_pow₀ (tower_one t 26789110) (n:=k))
  have r := b.trans a
  have g := mul_le_mul_of_nonneg_right (z.test_room.1) (h.le.trans r)
  have chance : ((2:ℝ)^(t^27187998))⁻¹+2*σ ≤ testScale t*rankTime t k η i := by
    have l := z.low
    unfold tower at l
    linarith only [l, r, h, g, fee]
  obtain ⟨v,sub,m⟩ := fix_matrix near sp d.sub.2.1 chance (matrix_fee z.big small) hx n
  exact d.harmonic z le_rfl stop sub (by rwa [vec_mat]) m (by rwa [vec_mat]) supp

end

/-! Finite matrix moments. The crossed term is charged to the right Gram matrix. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

def lg (W : E →L[ℝ] E) := W * adjoint W

def rg (W : E →L[ℝ] E) := adjoint W * W

theorem lg_adjoint (W : E →L[ℝ] E) : adjoint (lg W) = lg W := by
  rw [lg,transpose_mul,adjoint_adjoint]

theorem rg_adjoint (W : E →L[ℝ] E) : adjoint (rg W) = rg W := by
  rw [rg,transpose_mul,adjoint_adjoint]

theorem crossed (W Z : E →L[ℝ] E) :
    ‖vec (W*adjoint Z)‖^2 = ⟪vec (rg W),vec (rg Z)⟫ := by
  rw [vec_square,vec_trace,rg_adjoint,transpose_mul,adjoint_adjoint,rg,rg,
    mul_assoc,← mul_assoc (adjoint W),realTr_comm Z, mul_assoc]

theorem crossed_sum (W Z : E →L[ℝ] E) :
    ‖vec (W*adjoint Z + Z*adjoint W)‖^2 ≤ 4*⟪vec (rg W),vec (rg Z)⟫ := by
  rw [vec_add]
  refine (norm_pair_sq _ _).trans ?_
  rw [crossed,crossed,real_inner_comm (vec (rg Z))]
  linarith

theorem lg_add (W Z : E →L[ℝ] E) :
    lg (W+Z) = lg W+lg Z + (W*adjoint Z+Z*adjoint W) := by
  rw [lg,lg,lg,map_add,add_mul,mul_add,mul_add]
  abel

theorem lg_sub (W Z : E →L[ℝ] E) :
    lg (W-Z) = lg W+lg Z - (W*adjoint Z+Z*adjoint W) := by
  rw [lg,lg,lg,map_sub,sub_mul,mul_sub,mul_sub]
  abel

theorem rg_sum (W Z : E →L[ℝ] E) :
    rg (W+Z)+rg (W-Z) = (rg W+rg Z) + (rg W+rg Z) := by
  simp only [rg,map_add,map_sub,add_mul,mul_add,sub_mul,mul_sub]
  abel

end

/-! A deterministic two-sign inequality with two accumulated Gram matrices. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

def potential (W Z T : E →L[ℝ] E) : ℝ :=
  ‖vec (lg T + W)‖^2 + 2*‖vec Z‖^2 + 4*⟪vec Z,vec (rg T)⟫

omit [FiniteDimensional ℝ E] in
theorem sign_square (x y : F) : ‖x+y‖^2+‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

theorem left_step (W Z T : E →L[ℝ] E) :
    ‖vec (lg (T+Z) + W)‖^2 + ‖vec (lg (T-Z) + W)‖^2 ≤
      2*‖vec (lg T + (lg Z + W))‖^2 + 8*⟪vec (rg Z),vec (rg T)⟫ := by
  rw [lg_add,lg_sub,add_right_comm _ (T*adjoint Z+Z*adjoint T),
    sub_add_eq_add_sub,add_assoc (lg T) (lg Z),vec_add _ (T*adjoint Z+Z*adjoint T),
    vec_sub,sign_square,real_inner_comm (vec (rg T)) (vec (rg Z))]
  linarith only [crossed_sum T Z]

theorem right_step (W Z T : E →L[ℝ] E) :
    ⟪vec W,vec (rg (T+Z))⟫ + ⟪vec W,vec (rg (T-Z))⟫ =
       2*(⟪vec W,vec (rg T)⟫+⟪vec W,vec (rg Z)⟫) := by
  have h := congrArg (fun X => ⟪vec W,vec X⟫) (rg_sum T Z)
  simp only [vec_add,inner_add_right] at h
  rw [two_mul]
  exact h

theorem potential_step (W M Z T : E →L[ℝ] E) :
    potential W M (T+Z) + potential W M (T-Z) ≤
      2*potential (lg Z+W) (rg Z+M) T := by
  unfold potential
  rw [vec_add (rg Z) M,norm_add_sq_real,inner_add_left,real_inner_comm (vec M) (vec (rg Z))]
  linarith only [left_step W Z T,right_step M Z T,sq_nonneg ‖vec (rg Z)‖]

end

/-! A pointwise rank inequality implies a bound on aggregate mass. Eliminate one sign at a time. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)} {x : I → F}

theorem zero_vec : vec (0 : E →L[ℝ] E) = 0 := by
  simp [vec]

theorem fourth_sum_shift (line : ∀ y ∈ D, a*‖vec (f y)‖^2 ≤ b*‖y‖^2+μ+‖vec (lg (f y))‖^2)
    (mem : ∀ i ∈ s, x i ∈ D) (u : F) (h : u ∈ D) :
    a*(‖vec (f u)‖^2+∑ i ∈ s, ‖vec (f (x i))‖^2) ≤
      b*(‖u‖^2+∑ i ∈ s, ‖x i‖^2)+μ +
        potential (∑ i ∈ s, lg (f (x i))) (∑ i ∈ s, rg (f (x i))) (f u) := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    simpa only [sum_empty,add_zero,potential,zero_vec,norm_zero,inner_zero_left,
      zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using line u h
  | @insert i s hi ih =>
    have sub : ∀ j ∈ s, x j ∈ D := fun j hj => mem j (mem_insert_of_mem hj)
    have e := mem i (mem_insert_self _ _)
    have l := ih sub _ (D.add_mem h e)
    have r := ih sub _ (D.sub_mem h e)
    rw [map_add,vec_add] at l
    rw [map_sub,vec_sub] at r
    simp only [sum_insert hi]
    linarith only [l,r,potential_step (∑ j ∈ s, lg (f (x j))) (∑ j ∈ s, rg (f (x j)))
      (f (x i)) (f u),congrArg (a*·) (sign_square (vec (f u)) (vec (f (x i)))),
      congrArg (b*·) (sign_square u (x i))]

theorem fourth_sum (line : ∀ y ∈ D, a*‖vec (f y)‖^2 ≤ b*‖y‖^2+μ+‖vec (lg (f y))‖^2)
    (mem : ∀ i ∈ s, x i ∈ D) :
    a*(∑ i ∈ s, ‖vec (f (x i))‖^2) ≤
      b*(∑ i ∈ s, ‖x i‖^2)+μ +
      (‖vec (∑ i ∈ s, lg (f (x i)))‖^2 + 2*‖vec (∑ i ∈ s, rg (f (x i)))‖^2) := by
  simpa only [map_zero,zero_vec,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,
    potential,lg,rg,mul_zero,zero_mul,inner_zero_right,add_zero]
    using fourth_sum_shift line mem 0 D.zero_mem

end

/-! Quadratic estimates for both sums of marginal Gram matrices. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem lg_inner (W T : E →L[ℝ] E) :
    ⟪vec (lg W),vec T⟫ = ⟪vec W,vec (T*W)⟫ := by
  rw [vec_trace,lg_adjoint,vec_trace,lg,mul_assoc,realTr_comm W,mul_assoc]

theorem lg_bound (W T : E →L[ℝ] E) :
    ⟪vec (lg W),vec T⟫ ≤ ‖T‖*‖vec W‖^2 := by
  have b := first_norm (vec W) T
  rw [firstOp,mat_vec] at b
  rw [lg_inner]
  exact ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left b (norm_nonneg _))).trans_eq (by ring)

theorem rg_bound (W T : E →L[ℝ] E) :
    ⟪vec (rg W),vec T⟫ ≤ ‖T‖*‖vec W‖^2 := by
  have b := lg_bound (adjoint W) T
  rw [lg,adjoint_adjoint,vec_adjoint] at b
  exact b

theorem vec_total (s : Finset I) (w : I → (E →L[ℝ] E)) :
    vec (∑ i ∈ s, w i) = ∑ i ∈ s, vec (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_vec]
  | @insert i s h ih => rw [sum_insert h,vec_add,ih,sum_insert h]

theorem gram_sum (w : I → (E →L[ℝ] E)) (f : (E →L[ℝ] E) → E →L[ℝ] E)
    (b : ∀ X T, ⟪vec (f X),vec T⟫ ≤ ‖T‖*‖vec X‖^2)
    (cap : ‖∑ i ∈ s, f (w i)‖ ≤ α) :
    ‖vec (∑ i ∈ s, f (w i))‖^2 ≤ α*(∑ i ∈ s, ‖vec (w i)‖^2) := by
  rw [← real_inner_self_eq_norm_sq,mul_sum]
  conv => lhs; lhs; rw [vec_total]
  rw [sum_inner]
  exact sum_le_sum fun i _ => (b _ _).trans
    (mul_le_mul_of_nonneg_right cap (sq_nonneg _))

end

/-! Projecting onto the approximating image turns rank control into a pointwise fourth moment inequality. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem proj_sq (P : Submodule ℝ E) : P.starProjection * P.starProjection = P.starProjection := by
  ext x
  exact starProjection_eq_self_iff.mpr (proj_mem P x)

theorem proj_hs (P : Submodule ℝ E) : ‖vec P.starProjection‖ ≤ √(finrank ℝ P:ℝ) := by
  have a := rows_bound P P.starProjection
  rw [proj_sq] at a
  exact a.trans (mul_le_of_le_one_right (by positivity) P.starProjection_norm_le)

theorem gproject (P : Submodule ℝ E) (W : E →L[ℝ] E) :
    ⟪vec (lg W),vec P.starProjection⟫ = ‖vec (P.starProjection*W)‖^2 := by
  rw [lg_inner,vec_trace,vec_square,transpose_mul,proj_adj,mul_assoc,
    ← mul_assoc P.starProjection,proj_sq]

theorem proj_decomp (P : Submodule ℝ E) (W : E →L[ℝ] E) :
    ‖vec W‖^2 = ‖vec (P.starProjection*W)‖^2 + ‖vec (Pᗮ.starProjection*W)‖^2 := by
  rw [← gproject,← gproject,lg_inner,lg_inner,
    show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
    sub_mul,one_mul,vec_sub,inner_sub_right,real_inner_self_eq_norm_sq]
  ring

theorem ApproxRank.quadratic (h : ApproxRank W r δ) :
    ‖vec W‖^2 ≤ √(r:ℝ)*‖vec (lg W)‖ + δ^2 := by
  obtain ⟨P,Z,rank,mem,n⟩ := h
  have e : Pᗮ.starProjection*Z = 0 := by
    ext x
    exact proj_zero (mem _)
  have m := left_hs Pᗮ (W-Z)
  rw [mul_sub,e,sub_zero] at m
  rw [proj_decomp P W,← gproject,mul_comm]
  exact add_le_add ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((proj_hs P).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr rank))) (norm_nonneg _)))
    (pow_le_pow_left₀ (norm_nonneg _) (m.trans n) _)

end

/-! Scale and compress matrix approximants in Hilbert–Schmidt norm. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem ApproxRank.rescale (h : ApproxRank W r δ) (p : 0 ≤ a) :
    ApproxRank (a • W) r (δ*a) := by
  obtain ⟨P,Z,rank,mem,n⟩ := h
  refine ⟨P,a • Z,rank,fun v => P.smul_mem a (mem v),?_⟩
  rw [← smul_sub,vec_smul,norm_smul,Real.norm_of_nonneg p,mul_comm]
  exact mul_le_mul_of_nonneg_right n p

theorem ApproxRank.shrink (h : ApproxRank W r δ) (l : ‖Z‖ ≤ 1) (g : ‖T‖ ≤ 1) :
    ApproxRank (Z*W*T) r δ := by
  obtain ⟨P,O,rank,mem,n⟩ := h
  refine ⟨P.map Z.toLinearMap,Z*O*T,(Submodule.finrank_map_le _ _).trans rank,
    fun v => Submodule.mem_map.mpr ⟨_,mem (T v),rfl⟩,?_⟩
  rw [← sub_mul,← mul_sub]
  exact (vec_right_contraction _ g).trans ((vec_left_contraction l _).trans n)

def squash (Q : Submodule ℝ E) : (E ⊗[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) where
  toFun x := Q.starProjection * mat x * Q.starProjection
  map_add' _ _ := by rw [map_add,mul_add,add_mul]
  map_smul' _ _ := by rw [map_smul,mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

theorem rank_all {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)}
    (h : ∀ x ∈ D, ‖x‖ ≤ 1 → ApproxRank (f x) r δ) (y : F) (hy : y ∈ D) :
    ApproxRank (f y) r (δ*‖y‖) := by
  have p : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases e : ‖y‖ = 0
    · simp [e]
    rw [inv_mul_cancel₀ e]
  have q := (h _ (D.smul_mem ‖y‖⁻¹ hy) p).rescale (norm_nonneg y)
  rw [← map_smul] at q
  by_cases e : y = 0
  · simpa only [e,smul_zero] using q
  rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr e)] at q

end

/-! A fourth-moment bound for the total energy of any family in a subspace of approximately small rank. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem rank_line (h : ApproxRank W r (δ*b)) (ap : 0 ≤ α) :
    6*α*‖vec W‖^2 ≤ 6*α*δ^2*b^2 + 9*α^2*r + ‖vec (lg W)‖^2 := by
  have u := mul_le_mul_of_nonneg_left h.quadratic ap
  have v := sq_nonneg (3*α*√(r:ℝ)-‖vec (lg W)‖)
  have d := congrArg ((α^2)*·) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) r))
  linarith only [u,v,d]

variable {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)} {x : I → F}

theorem rank_mass (h : ∀ y ∈ D, ‖y‖ ≤ 1 → ApproxRank (f y) r δ)
    (mem : ∀ i ∈ s, x i ∈ D) (ap : 0 < α)
    (left : ‖∑ i ∈ s, lg (f (x i))‖ ≤ α) (right : ‖∑ i ∈ s, rg (f (x i))‖ ≤ α) :
    ∑ i ∈ s, ‖vec (f (x i))‖^2 ≤ 2*δ^2*(∑ i ∈ s, ‖x i‖^2)+3*α*r := by
  have t := fourth_sum (f:=f) (fun y hy => rank_line (rank_all h y hy) ap.le) mem
  have l := gram_sum (fun i => f (x i)) lg lg_bound left
  have q := gram_sum (fun i => f (x i)) rg rg_bound right
  apply le_of_mul_le_mul_left _ ap
  linarith only [t,l,q]

end

/-! Use a common positive mass ceiling. This also covers an empty spectral sum. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)} {x : I → F}

theorem fourth_mass (h : ∀ y ∈ D, ‖y‖ ≤ 1 → ApproxRank (f y) r (9*δ))
    (mem : ∀ i ∈ s, x i ∈ D) (size : ∑ i ∈ s, ‖x i‖^2 ≤ μ)
    (pos : 0 < a) (small : √(r:ℝ) ≤ δ*√a) (mp : 0 < μ)
    (left : a*‖∑ i ∈ s, lg (f (x i))‖ ≤ 3*μ)
    (right : a*‖∑ i ∈ s, rg (f (x i))‖ ≤ 3*μ) :
    ∑ i ∈ s, ‖vec (f (x i))‖^2 ≤ 171*δ^2*μ := by
  have bounds := rank_mass h mem (show 0 < 3*μ/a by positivity)
    ((le_div_iff₀' pos).mpr left) ((le_div_iff₀' pos).mpr right)
  have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) small 2
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt pos.le] at q
  have b : 3*(3*μ/a)*r ≤ 9*δ^2*μ := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_right q mp.le]
  linarith only [bounds,b,mul_le_mul_of_nonneg_left size (sq_nonneg δ)]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthOneSlot -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Bound the compressed mass of any family in the supported harmonic space by two one-slot estimates. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable [Finite I] {L₀ : Submodule ℝ (E ⊗[ℝ] E)}
    {Ω : Type} {T₀ : Finset Ω} {y : Ω → (E ⊗[ℝ] E)} {μ : ℝ}

theorem Selected.pair_mass (d : Selected t k (t^74892700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (small : finrank ℝ L₀ ≤ t^47704700)
    (near : Fixed (relatives u B) (fun U => congrIsometry U U) L₀.starProjection σ)
    (sp : 0 ≤ σ) (fee : 4*σ ≤ testScale t * rankTime t k η i)
    (harm : ∀ x ∈ L₀, PairHarmonic J K x)
    (supp : ∀ x ∈ L₀, Pᗮ.starProjection * mat x = mat x)
    (mem : ∀ j ∈ T₀, y j ∈ L₀) (size : ∑ j ∈ T₀, ‖y j‖^2 ≤ μ) (mp : 0 < μ)
    (Q : Submodule ℝ E)
    (left : (finrank ℝ E:ℝ)*‖∑ j ∈ T₀, lg (squash Q (y j))‖ ≤ 3*μ)
    (right : (finrank ℝ E:ℝ)*‖∑ j ∈ T₀, rg (squash Q (y j))‖ ≤ 3*μ) :
    ∑ j ∈ T₀, ‖vec (squash Q (y j))‖^2 ≤ 171*((power t 12100000)⁻¹)^2*μ := by
  have p : (0:ℝ) < finrank ℝ E := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  refine fourth_mass (r:=t^47705000) ?_ mem size p z.mass_scale.1 mp left right
  intro x hx nx
  exact (d.matrix_space z stop small near sp fee x hx nx (harm x hx) (supp x hx)).shrink
    Q.starProjection_norm_le Q.starProjection_norm_le

end

/-! A spectral cut bounds the quadratic form in terms of the leakage into its high space. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

omit [FiniteDimensional ℝ E] in
theorem diag_entry (diag : Diagonal f W w₀) (i : ι) :
    ⟪W (f i),f i⟫ = w₀ i := by
  rw [diag.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,f.orthonormal.norm_eq_one,
    one_pow,mul_one]

omit [FiniteDimensional ℝ E] in
theorem diag_data {f₀ : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E}
    {a : Fin (finrank ℝ E) → ℝ} (c : Covariance W) (diag : Diagonal f₀ W a) :
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i ≤ 1) ∧ ∀ i, a i ≤ 1 := by
  have nn (i) := (c.positive _).trans_eq (diag_entry diag i)
  have tr := c.trace f₀
  simp only [diag_entry diag] at tr
  exact ⟨nn,tr,fun i => (single_le_sum (f:=a) (fun j _ => nn j) (mem_univ i)).trans tr⟩

theorem cut_bound (diag : Diagonal f W w₀) (lo : ∀ i ∉ u, w₀ i ≤ θ)
    (tp : 0 ≤ θ) (bound : ∀ i, w₀ i ≤ 1) (x : E) :
    ⟪W x,x⟫ ≤ θ*‖x‖^2 + ‖(axis f u).starProjection x‖^2 := by
  classical
  rw [eval_quad diag,norm_quad f,← one_mul (‖(axis f u).starProjection x‖^2),
    norm_quad f,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ u
  · have e := inner_starProjection_left_eq_right (axis f u) (f i) x
    rw [axis_proj,ite_eq_left hi,one_smul] at e
    rw [← e,one_mul]
    linarith only [mul_le_mul_of_nonneg_right (bound i) (sq_nonneg ⟪f i,x⟫),
      mul_nonneg tp (sq_nonneg ⟪f i,x⟫)]
  exact (mul_le_mul_of_nonneg_right (lo i hi) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity))

end

/-! Control every vector outside a common exceptional space by an approximately preserved marginal. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

theorem peak_control (c : Covariance W) (fixed : Fixed s A₀ W ε)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ τ)
    (capture : ∀ H : Submodule ℝ E, finrank ℝ H ≤ n → Fixed s A₀ H.starProjection τ →
      ∀ y ∈ Cᗮ, ‖H.starProjection y‖ ≤ δ*‖y‖) (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ (θ+(finrank ℝ E:ℝ)*g+δ^2)*‖x‖^2 := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,bd⟩ := diag_data c d
  obtain ⟨u,sz,sep,lo⟩ := cut_top gp pos pay nn tr
  rw [Fintype.card_fin] at lo
  have stable : Fixed s A₀ (axis f u).starProjection τ := by
    intro i hi
    have h := d.cut (X:=op (A₀ i)) sep gp (fixed i hi)
    rw [Fintype.card_fin] at h
    exact h.trans fit
  have e := capture (axis f u) ((axis_rank _ _).le.trans sz) stable _ hx
  refine (cut_bound d lo (by positivity) bd x).trans ?_
  rw [add_mul (_+_) (δ^2),← mul_pow]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) e _)

end

/-! Parameters for the marginal cut and the compression error. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {d a m : ℝ}

theorem peak_half (big : 5 ≤ n) :
    1 ≤ (↑(n/2:ℕ):ℝ)*(5/(2*(n:ℝ))) := by
  have e : 0 < n := by omega
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (by omega : 2*n ≤ (n/2)*5)

theorem peak_budget (big : 80000 ≤ a) (pos : 0 < d) (dim : d ≤ a)
    (price : a^12 ≤ m) (ep : 0 ≤ η) :
    d^2*(((a^4)⁻¹)⁻¹*(a^4*η)) ≤ m*η ∧
    5/(2*d)+d*(a^4)⁻¹+(3*(m⁻¹+m⁻¹))^2 ≤ 3/d := by
  have ap : 0 < a := by linarith
  have one : 1 ≤ a := by linarith
  have am := (le_self_pow₀ one (by decide : (12:ℕ) ≠ 0)).trans price
  have mp := ap.trans_le am
  have inv : m⁻¹ ≤ a⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le ap am
  constructor
  · rw [inv_inv]
    calc
      _ ≤ a^2*(a^4*(a^4*η)) := by gcongr
      _ = a^10*η := by ring
      _ ≤ m*η := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ one (by decide : 10 ≤ (12:ℕ))).trans price) ep
  have b : d*(a^4)⁻¹+(3*(m⁻¹+m⁻¹))^2 ≤ 1/(2*d) := by
    calc
      _ ≤ a*(a^4)⁻¹+(3*(a⁻¹+a⁻¹))^2 := by gcongr
      _ ≤ 1/(2*a) := by
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right big ap.le,big]
      _ ≤ 1/(2*d) := by gcongr
  rw [add_assoc]
  refine (add_le_add le_rfl b).trans_eq ?_
  field_simp
  ring

end

/-! A single enlarged projection handles all one-slot tests on the unchanged label set. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

abbrev RetainedX (t k i : ℕ) (u : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (η : ℝ) (P C : Submodule ℝ E) :=
  Extension J K (relatives u B) P C (t^74275000) (t^26570000)
    (rankStep t*rankTime t k η i) (rankTime t k η (i+1)) (localError t)

theorem Selected.same (d : Selected t k b s B J K η i u P) :
    Shrink u u (2^b) :=
  ⟨Subset.rfl,d.sub.2.1,Nat.le_mul_of_pos_left _ (by positivity)⟩

theorem Selected.enlarge (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t) :
    ∃ C, RetainedX t k i u B J K η P C ∧
      finrank ℝ C ≤ finrank ℝ P + t^47705000 :=
  d.additional z cap stop d.same

theorem Selected.captured (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C) (T : Submodule ℝ E)
    (size : finrank ℝ T ≤ finrank ℝ E / 2)
    (fix : Fixed (relatives u B) id T.starProjection (rankStep t*rankTime t k η i))
    (x : E) (hx : x ∈ Cᗮ) :
    ‖T.starProjection x‖ ≤ localError t*‖x‖ := by
  obtain ⟨l,g,h,r⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have p := (rank_width z.big).1
  have m := le_mul_of_one_le_left (l.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have fee : rankStep t*rankTime t k η i ≤ η*tower t 26799110 := by
    linarith only [m,l,g,h,r]
  have rank := small_fixed (z.rigid _ (d.keep z.room.1 cap d.same)) fee
    (by omega : 2*finrank ℝ T ≤ finrank ℝ E) fix
  exact ext.cap.unit rank fix hx

end

/-! Every sufficiently stable covariance is flat on the complement of the chosen extension. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

theorem Selected.one_slot (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C) (c : Covariance W)
    (fix : Fixed (relatives u B) id W ((testScale t)^4*rankTime t k η i))
    (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ 3/(finrank ℝ E:ℝ)*‖x‖^2 := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 74275000)).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  obtain ⟨a,dim,step,_⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  have lo := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  obtain ⟨budget,pay⟩ := peak_budget a pos dim step lo
  have w := peak_control (θ:=5/(2*(finrank ℝ E:ℝ))) (g:=((testScale t)^4)⁻¹) c fix (by positivity) (by positivity) (peak_half big) budget
    (d.captured z cap stop ext) x hx
  exact w.trans (mul_le_mul_of_nonneg_right pay (sq_nonneg _))

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthPairSlots -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A family of rectangular matrices gives a one-slot covariance by summing its right Gram matrices. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable [FiniteDimensional ℝ F] {Ω : Type}
    {w : Ω → (E →L[ℝ] F)} {u v : Finset Ω} {x y : E}

def slotCov (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) : E →L[ℝ] E :=
  ∑ i ∈ u, (adjoint (w i)).comp (w i)

theorem slot_inner (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) (x y : E) :
    ⟪slotCov u w x,y⟫ = ∑ i ∈ u, ⟪w i x,w i y⟫ := by
  rw [slotCov,_root_.sum_apply,sum_inner]
  exact sum_congr rfl fun i _ => adjoint_inner_left _ _ _

theorem slot_sq (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) (x : E) :
    ⟪slotCov u w x,x⟫ = ∑ i ∈ u, ‖w i x‖^2 := by
  rw [slot_inner]
  simp only [real_inner_self_eq_norm_sq]

theorem slot_symm (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) :
    (slotCov u w).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪slotCov u w x,y⟫ = ⟪x,slotCov u w y⟫
  rw [real_inner_comm (slotCov u w y) x,slot_inner,slot_inner]
  exact sum_congr rfl fun _ _ => real_inner_comm _ _

theorem slot_cov (h : ∑ i ∈ u, ‖vec (w i)‖^2 ≤ 1) : Covariance (slotCov u w) := by
  refine ⟨slot_symm u w,?_,?_⟩
  · intro x
    rw [slot_sq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  intro b
  simp only [slot_sq]
  rw [sum_comm]
  simp only [vec_norm b] at h
  exact h

end

/-! One-slot partial traces for arbitrary finite decompositions, in any basis of the remaining slots. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable [FiniteDimensional ℝ F] {Ω : Type}
    {w : Ω → (E →L[ℝ] F)} {u v : Finset Ω} {x y : E}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {S : G →L[ℝ] G} {h : Ω → G} {j : E → F → G}

def Decomposes (S : G →L[ℝ] G) (u : Finset Ω) (h : Ω → G) :=
  ∀ x y, ⟪S x,y⟫ = ∑ i ∈ u, ⟪h i,x⟫*⟪h i,y⟫

def Factors (j : E → F → G) (h : Ω → G) (w : Ω → (E →L[ℝ] F)) :=
  ∀ i x y, ⟪h i,j x y⟫ = ⟪w i x,y⟫

theorem Decomposes.partial_trace {ι : Type} [Fintype ι] (d : Decomposes S u h)
    (link : Factors j h w) (b : OrthonormalBasis ι ℝ F) (x y : E) :
    ⟪slotCov u w x,y⟫ = ∑ r, ⟪S (j x (b r)),j y (b r)⟫ := by
  simp only [slot_inner,d _ _,link _ _ _]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← b.sum_inner_mul_inner (w i x) (w i y)]
  exact sum_congr rfl fun _ _ => by rw [real_inner_comm (w i y)]

end

/-! Operator commutation is equivalent to stability of all bilinear coefficients. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open ContinuousLinearMap
variable {W : E →L[ℝ] E}

theorem move_formula (W : E →L[ℝ] E) (X : Rot E) (x y : E) :
    ⟪W (X x),X y⟫-⟪W x,y⟫ = ⟪(W*op X-op X*W) x,X y⟫ := by
  change _ = ⟪W (X x)-X (W x),X y⟫
  rw [inner_sub_left,X.inner_map_map]

theorem move_test (fix : commError W X ≤ η) (x y : E) :
    |⟪W (X x),X y⟫-⟪W x,y⟫| ≤ η*‖x‖*‖y‖ := by
  rw [move_formula,← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [X.norm_map]
  exact mul_le_mul_of_nonneg_right (((W*op X-op X*W).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right fix (norm_nonneg x))) (norm_nonneg _)

theorem move_of_test (p : 0 ≤ η)
    (fix : ∀ x y, |⟪W (X x),X y⟫-⟪W x,y⟫| ≤ η*‖x‖*‖y‖) : commError W X ≤ η := by
  apply opNorm_le_bound _ p
  intro x
  by_cases h : (W*op X-op X*W) x = 0
  · rw [h,norm_zero]
    positivity
  have u := fix x (X.symm ((W*op X-op X*W) x))
  rw [move_formula,X.apply_symm_apply,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),X.symm.norm_map,sq] at u
  exact le_of_mul_le_mul_right u (norm_pos_iff.mpr h)

end

/-! Taking a partial trace costs at most the dimension of the remaining slots in operator norm. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable [FiniteDimensional ℝ F] {Ω : Type}
    {w : Ω → (E →L[ℝ] F)} {u v : Finset Ω} {x y : E}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {S : G →L[ℝ] G} {h : Ω → G} {j : E → F → G}

theorem Decomposes.slot_fixed (d : Decomposes S u h) (link : Factors j h w)
    (length : ∀ x y, ‖j x y‖ = ‖x‖*‖y‖) (U : Rot E) (V : Rot F) (L : Rot G)
    (action : ∀ x y, j (U x) (V y) = L (j x y)) (fix : commError S L ≤ ε) :
    commError (slotCov u w) U ≤ (finrank ℝ F:ℝ)*ε := by
  let b := stdOrthonormalBasis ℝ F
  have ep := (commError_nonneg _ _).trans fix
  apply move_of_test (by positivity)
  intro x y
  rw [d.partial_trace link (b.map V),d.partial_trace link b x y,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (finrank ℝ F), ε*‖x‖*‖y‖ := by
      apply sum_le_sum
      intro i _
      rw [OrthonormalBasis.map_apply,action,action]
      refine (move_test fix _ _).trans_eq ?_
      rw [length,length,b.orthonormal.norm_eq_one,mul_one,mul_one]
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end

/-! Domination for the compressed Gram sum over any subfamily. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable [FiniteDimensional ℝ F] {Ω : Type}
    {w : Ω → (E →L[ℝ] F)} {u v : Finset Ω} {x y : E}

theorem slot_norm (p : 0 ≤ a) (bound : ∀ x, ⟪slotCov u w x,x⟫ ≤ a*‖x‖^2) :
    ‖slotCov u w‖ ≤ a := by
  obtain ⟨b,l,d⟩ := exists_diagonal (slot_symm u w)
  apply diagonal_bound b b _ l d.eval p
  intro i
  rw [← diag_entry d]
  refine ⟨?_,?_⟩
  · rw [slot_sq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  simpa only [b.orthonormal.norm_eq_one,one_pow,mul_one] using bound (b i)

theorem slot_dominate {z : Ω → (E →L[ℝ] F)}
    (p : 0 ≤ a) (sub : v ⊆ u)
    (bound : ∀ x ∈ Q, ⟪slotCov u w x,x⟫ ≤ a*‖x‖^2)
    (le : ∀ i ∈ v, ∀ x, ‖z i x‖ ≤ ‖w i (Q.starProjection x)‖) :
    ‖slotCov v z‖ ≤ a := by
  apply slot_norm p
  intro x
  have f := bound _ (proj_mem Q x)
  rw [slot_sq] at f ⊢
  have l := sum_le_sum (s:=v) (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (le i hi x) 2)
  exact l.trans ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
    (f.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
       (Q.norm_starProjection_apply_le _) 2) p)))

theorem slot_rg (v : Finset Ω) (z : Ω → (E →L[ℝ] E)) :
    slotCov v z = ∑ i ∈ v, rg (z i) := rfl

theorem slot_lg (v : Finset Ω) (z : Ω → (E →L[ℝ] E)) :
    slotCov v (fun i => adjoint (z i)) = ∑ i ∈ v, lg (z i) := by
  rw [slot_rg]
  simp only [rg,lg,adjoint_adjoint]

end

/-! A marginal estimate under one common projection chosen independently of the covariance and of its decomposition. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

theorem Selected.slot (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {H : G →L[ℝ] G} {D₀ : Rot E → Rot G} {j : E → F → G} {h : Ω → G}
    {w g : Ω → (E →L[ℝ] F)}
    (decomp : Decomposes H o h) (link : Factors j h w) (size : ∑ l ∈ o, ‖vec (w l)‖^2 ≤ 1)
    (length : ∀ x y, ‖j x y‖ = ‖x‖*‖y‖)
    (action : ∀ U : Rot E, ∃ V : Rot F, ∀ x y, j (U x) (V y) = D₀ U (j x y))
    (fix : Fixed (relatives u B) D₀ H ε)
    (fee : (finrank ℝ F:ℝ)*ε ≤ (testScale t)^4*rankTime t k η i)
    (sub : q₀ ⊆ o)
    (le : ∀ l ∈ q₀, ∀ x, ‖g l x‖ ≤ ‖w l (Cᗮ.starProjection x)‖) :
    (finrank ℝ E:ℝ)*‖slotCov q₀ g‖ ≤ 3 := by
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  have r : Fixed (relatives u B) id (slotCov o w) ((testScale t)^4*rankTime t k η i) := by
    intro U hu
    obtain ⟨V,act⟩ := action U
    exact (decomp.slot_fixed link length U V _ act (fix U hu)).trans fee
  exact (le_div_iff₀' pos).mp (slot_dominate (by positivity) sub
    (d.one_slot z cap stop ext (slot_cov size) r) le)

end

/-! Apply the common one-slot estimate in both orientations, even for subfamilies chosen after compression. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

theorem Selected.pair_slots (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (decomp : Decomposes S o y) (size : ∑ l ∈ o, ‖y l‖^2 ≤ 1)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S ε)
    (fee : (finrank ℝ E:ℝ)*ε ≤ (testScale t)^4*rankTime t k η i)
    (sub : q₀ ⊆ o) :
    (finrank ℝ E:ℝ)*‖∑ l ∈ q₀, lg (squash Cᗮ (y l))‖ ≤ 3 ∧
    (finrank ℝ E:ℝ)*‖∑ l ∈ q₀, rg (squash Cᗮ (y l))‖ ≤ 3 := by
  constructor
  · rw [← slot_lg q₀ (fun l => squash Cᗮ (y l))]
    have a : Factors (fun x y : E => x ⊗ₜ[ℝ] y) y (fun l => adjoint (mat (y l))) := by
      intro l x w
      rw [← vec_inner,vec_mat]
    refine d.slot z cap stop ext decomp a ?_ (fun _ _ => norm_tmul _ _)
      (fun U => ⟨U,fun _ _ => rfl⟩) fix fee sub ?_
    · simpa only [vec_adjoint,vec_mat] using size
    intro l _ x
    change ‖adjoint (Cᗮ.starProjection*mat (y l)*Cᗮ.starProjection) x‖ ≤ _
    rw [transpose_mul,transpose_mul,proj_adj]
    exact Cᗮ.norm_starProjection_apply_le _
  rw [← slot_rg q₀ (fun l => squash Cᗮ (y l))]
  have a : Factors (fun x y : E => y ⊗ₜ[ℝ] x) y (fun l => mat (y l)) :=
    fun l _ _ => (mat_inner (y l) _ _).symm
  refine d.slot z cap stop ext decomp a ?_ (fun x y => by rw [norm_tmul,mul_comm])
    (fun U => ⟨U,fun _ _ => rfl⟩) fix fee sub ?_
  · simpa only [vec_mat] using size
  intro l _ x
  exact Cᗮ.norm_starProjection_apply_le _

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthPairPurity -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Weighted spectral vectors give the covariance and every partial sum exactly. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

def weighted (f : OrthonormalBasis ι ℝ E) (w : ι → ℝ) (i : ι) := √(w i) • f i

def packet (u : Finset ι) (y : ι → E) : E →L[ℝ] E :=
  ∑ i ∈ u, rankOne ℝ (y i) (y i)

omit [FiniteDimensional ℝ E] in
theorem weighted_norm (f : OrthonormalBasis ι ℝ E) (nn : ∀ i, 0 ≤ w₀ i) (i : ι) :
    ‖weighted f w₀ i‖^2 = w₀ i := by
  rw [weighted,norm_smul,f.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (nn i)]

omit [FiniteDimensional ℝ E] in
theorem weighted_at [DecidableEq ι] (f : OrthonormalBasis ι ℝ E)
    (nn : ∀ i, 0 ≤ w₀ i) (u : Finset ι) (i : ι) :
    packet u (weighted f w₀) (f i) = if i ∈ u then w₀ i • f i else 0 := by
  rw [packet,_root_.sum_apply]
  have off (j : ι) (_ : j ∈ u) (ne : j ≠ i) :
      rankOne ℝ (weighted f w₀ j) (weighted f w₀ j) (f i) = 0 := by
    rw [weighted,rankOne_apply,real_inner_smul_left,f.orthonormal.inner_eq_zero ne,
      mul_zero,zero_smul]
  by_cases h : i ∈ u
  · rw [ite_eq_left h,sum_eq_single_of_mem i h off,weighted,rankOne_apply,
      real_inner_smul_left,real_inner_self_eq_norm_sq,f.orthonormal.norm_eq_one,
      one_pow,mul_one,smul_smul,← sq,Real.sq_sqrt (nn i)]
  rw [ite_eq_right h]
  exact sum_eq_zero fun j hj => off j hj (by rintro rfl; contradiction)

end

/-! Second moment of the lower spectral piece and mass of the compressed upper piece. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

omit [FiniteDimensional ℝ E] in
theorem decomp_diag (diag : Diagonal f W w₀) (nn : ∀ i, 0 ≤ w₀ i) :
    Decomposes W univ (weighted f w₀) := by
  classical
  have e : W = packet univ (weighted f w₀) := by
    apply basis_ext f
    intro i
    rw [diag.eval,weighted_at f nn,ite_eq_left (mem_univ _)]
  rw [e]
  intro x y
  rw [packet,_root_.sum_apply,sum_inner]
  exact sum_congr rfl fun i _ => by rw [rankOne_apply,real_inner_smul_left]

theorem packet_low (diag : Diagonal f W w₀) (nn : ∀ i, 0 ≤ w₀ i)
    (lo : ∀ i ∉ u, w₀ i ≤ θ) (tp : 0 ≤ θ) (tr : ∑ i, w₀ i ≤ 1) :
    ‖vec (W-packet u (weighted f w₀))‖^2 ≤ θ := by
  classical
  rw [vec_norm f]
  refine le_trans ?_ (mul_le_of_le_one_right tp tr)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sub_apply,diag.eval,weighted_at f nn]
  by_cases h : i ∈ u
  · rw [ite_eq_left h,sub_self,norm_zero]
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg tp (nn i)
  rw [ite_eq_right h,sub_zero,norm_smul,f.orthonormal.norm_eq_one,mul_one,
    Real.norm_eq_abs,sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (lo i h) (nn i)

theorem vec_dyad (x : E) : ‖vec (rankOne ℝ x x)‖ = ‖x‖^2 := by
  rw [← mat_pure,vec_mat,norm_tmul,sq]

omit [Fintype ι] in
theorem packet_upper (u : Finset ι) (y : ι → E) :
    ‖vec (packet u y)‖ ≤ ∑ i ∈ u, ‖y i‖^2 := by
  rw [packet,vec_total]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => vec_dyad _)

end

/-! Contraction of spectral packets on both sides. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

omit [Fintype ι] in
theorem packet_image (T : E →L[ℝ] E) (u : Finset ι) (y : ι → E) :
    T * packet u y * adjoint T = packet u (fun i => T (y i)) := by
  rw [packet,packet,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  ext x
  change T (rankOne ℝ (y i) (y i) (adjoint T x)) =
    rankOne ℝ (T (y i)) (T (y i)) x
  rw [rankOne_apply,rankOne_apply,adjoint_inner_right,map_smul]

omit [Fintype ι] in
theorem compress_packet {y : ι → E} (con : ‖T‖ ≤ 1)
    (lo : ‖vec (W-packet u y)‖^2 ≤ θ)
    (mass : ∑ i ∈ u, ‖T (y i)‖^2 ≤ μ) :
    ‖vec (T*W*adjoint T)‖^2 ≤ 2*μ^2 + 2*θ := by
  have k := packet_image T u y
  have h : T*W*adjoint T = packet u (fun i => T (y i)) + T*(W-packet u y)*adjoint T := by
    rw [mul_sub,sub_mul,k]
    abel
  have l := (vec_right_contraction (T*(W-packet u y)) ((adjoint.norm_map T).le.trans con)).trans
    (vec_left_contraction con _)
  rw [h,vec_add]
  refine (norm_pair_sq _ _).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((packet_upper u _).trans mass) _) (by norm_num)) (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) l 2).trans lo) (by norm_num))

end

/-! The spectral cut used for a covariance, retaining the positive lower bound on the selected eigenvalues. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

-- Refine PowerGap.SpectralPeak.cut_top with a lower endpoint, so its range lies in that of W.
omit [FiniteDimensional ℝ E] in
theorem cut_positive (gp : 0 < g) (p : 0 < θ) (pay : 1 ≤ n*θ)
    (nn : ∀ i, 0 ≤ w₀ i) (trace : ∑ i, w₀ i ≤ 1) :
    ∃ u : Finset ι, u.card ≤ n ∧ Separated u w₀ g ∧ (∀ i ∈ u, θ < w₀ i) ∧
      ∀ i ∉ u, w₀ i ≤ θ+(Fintype.card ι:ℝ)*g := by
  classical
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => w₀ i-θ) gp
  let u : Finset ι := {i | θ+x < w₀ i}
  have low (i) (hi : i ∉ u) : w₀ i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ w₀ i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  refine ⟨u,?_,?_,fun i hi => by linarith [high i hi],fun i hi => (low _ hi).trans (by linarith)⟩
  · have c : u.card*θ ≤ n*θ := by
      calc
        _ = ∑ _ ∈ u, θ := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ i ∈ u, w₀ i := sum_le_sum fun i hi => by linarith [high _ hi]
        _ ≤ ∑ i, w₀ i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)
        _ ≤ _ := trace.trans pay
    exact_mod_cast (le_of_mul_le_mul_right c p)
  intro i hi j hj
  exact le_trans (by linarith [high i hi,low j hj] : g ≤ w₀ i-w₀ j) (le_abs_self _)

end

/-! Cut a positive covariance into a low-mass remainder and a small nearly invariant subspace of its range. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

theorem packet_cut (c : Covariance W) (fixed : Fixed s A₀ W ε)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ σ) :
    ∃ (L : Submodule ℝ E) (u : Finset (Fin (finrank ℝ E))) (y : Fin (finrank ℝ E) → E),
      finrank ℝ L ≤ n ∧ L ≤ W.toLinearMap.range ∧ Fixed s A₀ L.starProjection σ ∧
      Decomposes W univ y ∧ (∑ i, ‖y i‖^2 ≤ 1) ∧ (∀ i ∈ u, y i ∈ L) ∧
      ‖vec (W-packet u y)‖^2 ≤ θ+(finrank ℝ E:ℝ)*g := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,_⟩ := diag_data c d
  obtain ⟨u,sz,sep,hi,lo⟩ := cut_positive gp pos pay nn tr
  rw [Fintype.card_fin] at lo
  refine ⟨axis f u,u,weighted f l,(axis_rank _ _).le.trans sz,?_,?_,decomp_diag d nn,
    ?_,?_,packet_low d nn lo (by positivity) tr⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi'⟩,rfl⟩
    refine ⟨(l i)⁻¹ • f i,?_⟩
    change W _ = f i
    rw [map_smul,d.eval,inv_smul_smul₀ (pos.trans (hi _ hi')).ne']
  · intro i hi'
    have h := d.cut (X:=op (A₀ i)) sep gp (fixed i hi')
    rw [Fintype.card_fin] at h
    exact h.trans fit
  · simp only [weighted_norm f nn]
    exact tr
  intro i h
  exact (axis f u).smul_mem _ (subset_span ⟨(⟨i,h⟩:u),rfl⟩)

end

/-! Orthogonal compression of both slots as a single contraction on the tensor product. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

def clip (Q : Submodule ℝ E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  (show (E ⊗[ℝ] E) →ₗ[ℝ] (E ⊗[ℝ] E) from
    { toFun := fun x => vec (squash Q x)
      map_add' := fun _ _ => by rw [map_add,vec_add]
      map_smul' := fun _ _ => by rw [map_smul,vec_smul,RingHom.id_apply] }).toContinuousLinearMap

theorem clip_apply (Q : Submodule ℝ E) (x : E ⊗[ℝ] E) :
    clip Q x = vec (squash Q x) := rfl

theorem clip_norm (Q : Submodule ℝ E) : ‖clip Q‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,clip_apply]
  change ‖vec (Q.starProjection*mat x*Q.starProjection)‖ ≤ _
  exact (vec_right_contraction _ Q.starProjection_norm_le).trans
    ((left_hs Q _).trans_eq (by rw [vec_mat]))

theorem clip_adjoint (Q : Submodule ℝ E) : adjoint (clip Q) = clip Q := by
  apply isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪clip Q x,y⟫ = ⟪x,clip Q y⟫
  rw [clip_apply,clip_apply]
  conv => lhs; rhs; rw [← vec_mat y]
  conv => rhs; lhs; rw [← vec_mat x]
  rw [vec_trace,vec_trace]
  change realTr (adjoint (Q.starProjection*mat x*Q.starProjection)*mat y) =
    realTr (adjoint (mat x)*(Q.starProjection*mat y*Q.starProjection))
  rw [transpose_mul,transpose_mul,proj_adj,mul_assoc,realTr_comm Q.starProjection]
  simp only [mul_assoc]

end

/-! Compression of a supported harmonic covariance. No assumptions about its partial traces are needed. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

variable [Finite I] {g θ : ℝ}

theorem Selected.compress_pair (d : Selected t k (t^74892700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (cov : Covariance S)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S ε)
    (harm : ∀ y, PairHarmonic J K (S y))
    (supp : ∀ y, Pᗮ.starProjection * mat (S y) = mat (S y))
    (fee : (finrank ℝ E:ℝ)*ε ≤ (testScale t)^4*rankTime t k η i)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (↑(t^47704700:ℕ):ℝ)*θ)
    (fit : ((finrank ℝ E:ℝ)^2)^2*(g⁻¹*ε) ≤ σ)
    (sp : 0 ≤ σ) (small : 4*σ ≤ testScale t * rankTime t k η i) :
    ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤
      2*(171*((power t 12100000)⁻¹)^2)^2 + 2*(θ+(finrank ℝ E:ℝ)^2*g) := by
  have dim : (finrank ℝ (E ⊗[ℝ] E):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [finrank_tensorProduct,Nat.cast_mul,sq]
  obtain ⟨L,q,y,rk,ran,near,dec,size,mem,low⟩ :=
    packet_cut cov fix pos gp pay (σ:=σ) (by rwa [dim])
  have h : ∀ x ∈ L, PairHarmonic J K x := by
    intro x hx
    obtain ⟨w,rfl⟩ := ran hx
    exact harm w
  have m : ∀ x ∈ L, Pᗮ.starProjection * mat x = mat x := by
    intro x hx
    obtain ⟨w,rfl⟩ := ran hx
    exact supp w
  have price : ∑ i ∈ q, ‖y i‖^2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ q) (fun _ _ _ => sq_nonneg _)).trans size
  obtain ⟨left,right⟩ := d.pair_slots z le_rfl stop ext dec size fix fee (subset_univ q)
  rw [dim] at low
  have u₀ := d.pair_mass z stop rk near sp small h m mem price zero_lt_one Cᗮ
    (by rwa [mul_one]) (by rwa [mul_one])
  rw [mul_one] at u₀
  have w := compress_packet (clip_norm Cᗮ) low u₀
  rwa [clip_adjoint] at w

end

/-! The exponential tolerance for the two-slot covariance leaves room for the spectral cut. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t : ℕ} {d a m h θ : ℝ}

def pairScale (t : ℕ) := tower t 100

theorem pair_room (big : 120000000 ≤ t) :
    80000 ≤ pairScale t ∧ power t 74650000 ≤ pairScale t ∧
      (pairScale t)^11 ≤ testScale t := by
  have b : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  refine ⟨tower_big b _ (by decide),?_,tower_raise b (by decide) (by omega)⟩
  have e : t^74650000 ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  unfold power pairScale tower
  exact_mod_cast e.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (100:ℕ))))

theorem pair_budget (big : 80000 ≤ a) (dim : d ≤ a) (hi : a^11 ≤ m)
    (price : 0 < h) (room : h ≤ d) (time : 0 ≤ θ) :
    d*(a*θ) ≤ m^4*θ ∧ (d^2)^2*(((a^5)⁻¹)⁻¹*(a*θ)) ≤ a^10*θ ∧
      4*(a^10*θ) ≤ m*θ ∧ d^2*(a^5)⁻¹ ≤ h⁻¹ := by
  have one : 1 ≤ a := by linarith
  have ap : 0 < a := by linarith
  have low : a ≤ m := (le_self_pow₀ one (by decide : 11 ≠ (0:ℕ))).trans hi
  have p := price.trans_le room
  have am := room.trans dim
  rw [inv_inv]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ time
    exact (mul_le_mul dim low ap.le (by linarith)).trans
      ((mul_le_mul_of_nonneg_right low (by linarith)).trans
        ((sq m).symm.le.trans (pow_le_pow_right₀ (one.trans low) (by decide))))
  · calc
      _ ≤ (a^2)^2*(a^5*(a*θ)) := by gcongr
      _ = _ := by ring
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (by linarith : 4 ≤ a)
      (by positivity : 0 ≤ a^10)).trans ((pow_succ' a 10).symm.le.trans hi)) time
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) price,one_mul]
  calc
    _ ≤ a^2*a := by gcongr
    _ = a^3 := by ring
    _ ≤ a^5 := pow_le_pow_right₀ one (by decide)

end

/-! Comparison of the fourth-moment loss with the spectral threshold. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t : ℕ}

theorem pair_save (big : 120000000 ≤ t) :
    2*(171*((power t 12100000)⁻¹)^2)^2 +
      2*((power t 47704700)⁻¹ + (power t 47704700)⁻¹) ≤ (power t 47704699)⁻¹ := by
  have b : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have low := power_pos b 47704699
  have p := power_pos b 47704700
  have z : (2*(171:ℝ)^2) * power t 47704700 ≤ (power t 12100000)^4 := by
    have fit : (2*(171:ℝ)^2) ≤ t := by exact_mod_cast (by omega : 2*171^2 ≤ t)
    refine (mul_le_mul_of_nonneg_right fit p.le).trans ?_
    unfold power
    rw [← Nat.cast_mul,← Nat.cast_pow,← pow_mul,← pow_succ']
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right tp (by decide))
  have q : 5*power t 47704699 ≤ power t 47704700 := by
    unfold power
    rw [pow_succ' _ 47704699,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 5 ≤ t)) low.le
  have a : 2*(171*((power t 12100000)⁻¹)^2)^2 ≤ (power t 47704700)⁻¹ := by
    rw [mul_pow,← pow_mul,inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (pow_pos (power_pos b _) _) p,one_mul]
    exact z
  have c : 5*(power t 47704700)⁻¹ ≤ (power t 47704699)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ p low,one_mul]
    exact q
  linarith only [a,c]

end

/-! Uniform two-slot purity from the scalar data. One projection serves every eligible harmonic covariance. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

variable [Finite I]

theorem Selected.pair_purity (d : Selected t k (t^74892700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (cov : Covariance S)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S
      (pairScale t * rankTime t k η i))
    (harm : ∀ y, PairHarmonic J K (S y))
    (supp : ∀ y, Pᗮ.starProjection * mat (S y) = mat (S y)) :
    ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤ (power t 47704699)⁻¹ := by
  obtain ⟨big,dim,hi⟩ := pair_room z.big
  have h := z.big
  have b : 6000001 ≤ t := by omega
  have p := power_pos b 47704700
  have ap : 0 < pairScale t := by linarith
  have room := (power_mono b (by decide : 47704700 ≤ (74349000:ℕ))).trans
    (show power t 74349000 ≤ (finrank ℝ E:ℝ) from Nat.cast_le.mpr z.high.le)
  have time := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  obtain ⟨fee,fit,small,le⟩ := pair_budget big
    ((Nat.cast_le.mpr z.dim).trans dim) hi p room time
  have r := d.compress_pair z stop ext cov fix harm supp fee (inv_pos.mpr p)
    (inv_pos.mpr (pow_pos ap 5)) (mul_inv_cancel₀ p.ne').ge fit (by positivity) small
  exact r.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl le)
    (by norm_num : (0:ℝ) ≤ 2))).trans (pair_save z.big))

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthPairProjection -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Selection and the two-slot bound in a single statement with only the scalar data as input. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

variable [Finite I]

theorem FieldData.pair_projection (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    ∃ u P C i, Shrink s u (2^(t^101462800)) ∧
      Selected t k (t^74892700) s B J K η i u P ∧ RetainedX t k i u B J K η P C ∧
      finrank ℝ C ≤ finrank ℝ P + t^47705000 ∧
      Fixed (relatives u B) id P.starProjection (η*(tower t 26789110)^(k+1)) ∧
      Fixed (relatives u B) id C.starProjection (η*(tower t 26789110)^(k+1)) ∧
      ∀ S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E), Covariance S →
      Fixed (relatives u B) (fun U => congrIsometry U U) S
        (pairScale t * (η*(tower t 26789110)^k)) →
      (∀ y, PairHarmonic J K (S y)) →
      (∀ y, Pᗮ.starProjection * mat (S y) = mat (S y)) →
      ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤ (power t 47704699)⁻¹ := by
  obtain ⟨i,u,P,d⟩ := z.rank_choice k (t^74892700)
  obtain ⟨C,a,w⟩ := d.enlarge z le_rfl stop
  obtain ⟨lo,hi⟩ := rank_range (k:=k) z.big z.room.2.1.le d.step.le
  have e := (rank_range (k:=k) z.big z.room.2.1.le (Nat.succ_le_of_lt d.step)).2
  refine ⟨u,P,C,i,d.keep z.room.1 le_rfl d.same,d,a,w,
      fun _ h => (d.fixed _ h).trans hi,fun _ h => (a.fixed _ h).trans e,?_⟩
  intro S c fix h s₀
  exact d.pair_purity z stop a c (fun _ hv => (fix _ hv).trans
    (mul_le_mul_of_nonneg_left lo (tower_pos t 100).le)) h s₀

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthTiltFit -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The normalized mean of the conjugates of a low-rank projection is a covariance. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

def normalizedTilt (law : Law E) (P : Submodule ℝ E) (μ : ℝ) :=
  μ⁻¹ • law.mean (tilted P)

theorem trace_tilt (P : Submodule ℝ E) (U : Rot E) :
    realTr (tilted P U) ≤ (finrank ℝ P:ℝ) := by
  have h := tilted_test P U 1
  rw [mul_one,vec_trace,adjoint_one,one_mul] at h
  exact h.le.trans (tilted_rank P U)

theorem trace_tilt_mean (P : Submodule ℝ E) (law : Law E) :
    realTr (law.mean (tilted P)) ≤ (finrank ℝ P:ℝ) := by
  rw [Law.mean,map_sum]
  calc
    _ ≤ ∑ i ∈ law.atoms, law.mass i*(finrank ℝ P:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (trace_tilt _ _) (law.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,law.total,one_mul]

theorem tilt_cov (law : Law E) (mp : 0 < μ) (rk : (finrank ℝ P:ℝ) ≤ μ) :
    Covariance (normalizedTilt law P μ) := by
  constructor
  · intro x y
    have e : ⟪law.mean (tilted P) x,y⟫ = ⟪x,law.mean (tilted P) y⟫ :=
      tilted_symmetric law P x y
    change ⟪normalizedTilt law P μ x,y⟫ = ⟪x,normalizedTilt law P μ y⟫
    rw [normalizedTilt,smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right,e]
  · intro x
    rw [real_inner_comm,normalizedTilt,smul_apply,real_inner_smul_right]
    apply mul_nonneg (by positivity)
    simp only [Law.mean,_root_.sum_apply,smul_apply,inner_sum,real_inner_smul_right,
      tilted_inner]
    exact sum_nonneg fun i hi => mul_nonneg (law.pos i hi) (sq_nonneg _)
  intro b
  rw [← realTr_basis b,normalizedTilt,map_smul,smul_eq_mul,inv_mul_le_iff₀ mp,mul_one]
  exact (trace_tilt_mean P law).trans rk

end

/-! Move each current error into a position with small mean square outside a common projection. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

theorem tilt_shrink (law : Law E) (ap : 0 ≤ a)
    (q : ∀ x ∈ Qᗮ, ⟪law.mean (tilted P) x,x⟫ ≤ a*‖x‖^2)
    (T : E →L[ℝ] E) :
    law.mean (fun U => ‖vec (tilted P U * Qᗮ.starProjection * T)‖^2) ≤ a*‖vec T‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  simp only [mul_assoc]
  rw [← tilted_average,pair_inner b,mat_vec,mat_vec,vec_norm b,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [real_inner_comm]
  exact (q _ (proj_mem Qᗮ (T (b i)))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (Qᗮ.norm_starProjection_apply_le _) 2) ap)

theorem mean_limit (mp : 0 < μ) (pay : μ*a*b ≤ 1) (bp : 0 < b)
    {x : E} (u : ⟪normalizedTilt law P μ x,x⟫ ≤ a*‖x‖^2) :
    ⟪law.mean (tilted P) x,x⟫ ≤ b⁻¹*‖x‖^2 := by
  rw [normalizedTilt,smul_apply,real_inner_smul_left,inv_mul_le_iff₀ mp,← mul_assoc] at u
  rw [← one_div]
  exact u.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ bp).mpr pay) (sq_nonneg _))

variable [DecidableEq (Rot E)]

theorem turn_pick (one : 1 ∈ D) (word : law.Short D n) (bp : 0 < b)
    (q : ∀ x ∈ Qᗮ, ⟪law.mean (tilted P) x,x⟫ ≤ b⁻¹*‖x‖^2)
    (T : E →L[ℝ] E) :
    ∃ U ∈ D^n, ‖vec (tilted P U * Qᗮ.starProjection * T)‖^2*b ≤ ‖vec T‖^2 := by
  obtain ⟨U,h,e⟩ := short_min one word (fun V => ‖vec (tilted P V * Qᗮ.starProjection * T)‖^2)
  refine ⟨U,h,?_⟩
  rw [mul_comm]
  exact (le_inv_mul_iff₀ bp).mp (e.trans (tilt_shrink law (by positivity) q T))

end

/-! Short averaging of conjugated projections with room for transporting the tests. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

omit [FiniteDimensional ℝ E] in
theorem orient_length (big : 80000 ≤ a) (dp : 0 < δ) (size : (n:ℝ) ≤ a)
    (bound : (j:ℝ)*(δ*a^4) ≤ 2) :
    (↑(j*n:ℕ):ℝ)*δ ≤ a⁻¹ := by
  have one : 1 ≤ a := by linarith
  have p : 0 < a := by linarith
  rw [← one_div,le_div_iff₀ p,Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  calc
    _ = j*(δ*a^4)*n/a := by field_simp
    _ ≤ 2*n/a := by gcongr
    _ ≤ 1*a^2 := by
      rw [div_le_iff₀ p,one_mul]
      exact (mul_le_mul (by nlinarith : 2 ≤ a^2) size (by positivity)
        (by positivity)).trans_eq rfl

variable [DecidableEq (Rot E)]

theorem orient_law (D : Finset (Rot E)) (big : 80000 ≤ a) (dp : 0 < δ)
    (size : (↑(l*(finrank ℝ E)^2+0+1:ℕ):ℝ) ≤ a)
    (sm : δ*a^4 ≤ 1) (box : 2+δ ≤ 2^l*δ) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧ (q:ℝ)*δ ≤ a⁻¹ ∧
      ∀ P : Submodule ℝ E, Fixed D id (law.mean (tilted P)) (δ*a^5) := by
  have p : 0 < a := by linarith
  have ep : 0 < δ*a^4 := by positivity
  obtain ⟨j,lo,hi⟩ := turn_integer ep sm
  obtain ⟨law,w,fix⟩ := short_law (a:=0) D ep dp box lo le_rfl
  rw [pow_zero,inv_one,mul_one] at fix
  refine ⟨law,_,w,orient_length big dp size hi,?_⟩
  intro P V hv
  have m := tilted_fix P fix dp.le ep.le V hv
  have l := le_mul_of_one_le_right dp.le (one_le_pow₀ (show 1 ≤ a by linarith) (n:=4))
  have u : 8*(δ*a^4) ≤ δ*a^5 := by
    rw [pow_succ _ 4,← mul_assoc δ,mul_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) ep.le
  exact m.trans (by linarith only [l,u,mul_le_of_le_one_right dp.le sm])

end

/-! The covering cost for a finite projection law is below the scalar mesh. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t d : ℕ} {a b : ℝ}

theorem orient_count (big : 120000000 ≤ t) (dim : d ≤ t^74650000) :
    (↑(t^27187999*d^2+0+1:ℕ):ℝ) ≤ tower t 26789110 := by
  have h : 6000001 ≤ t := by omega
  obtain ⟨p,m,_⟩ := pair_room big
  have one : 2 ≤ pairScale t := by linarith
  have a := (show (d:ℝ) ≤ power t 74650000 from Nat.cast_le.mpr dim).trans m
  have c := ((power_mono h (by decide : 27187999 ≤ (74650000:ℕ)))).trans m
  have q : 1 ≤ pairScale t := by linarith
  rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow d]
  calc
    _ ≤ pairScale t*(pairScale t)^2+1 :=
      add_le_add (mul_le_mul c (pow_le_pow_left₀ (by positivity) a _) (by positivity)
        (zero_le_one.trans q)) le_rfl
    _ ≤ pairScale t ^ 4 := by
      rw [← pow_succ' _ 2,show (2:ℕ)+1=3 by decide,pow_succ' _ 3]
      linarith only [one_le_pow₀ q (n:=3),
        mul_le_mul_of_nonneg_right one (show 0 ≤ pairScale t^3 by positivity)]
    _ ≤ _ := tower_raise h (by decide) (by omega)

theorem orient_box (big : 120000000 ≤ t) (low : (tower t 27187998)⁻¹ ≤ δ) (tiny : δ ≤ 1) :
    2+δ ≤ 2^(t^27187999)*δ := by
  have b : 6000001 ≤ t := by omega
  have p := tower_pos t 27187998
  have a : 3 ≤ tower t 27187998 := le_trans (by norm_num) (tower_big b _ (by decide))
  have r : (tower t 27187998)^2 ≤ tower t 27187999 := tower_raise b (by decide) (by omega)
  have l : 3*tower t 27187998 ≤ tower t 27187999 :=
    (mul_le_mul_of_nonneg_right a p.le).trans ((sq _).symm.le.trans r)
  refine (by linarith : 2+δ ≤ 3).trans ?_
  exact ((le_mul_inv_iff₀ p).mpr l).trans
    (mul_le_mul_of_nonneg_left low (tower_pos _ _).le)

end

/-! Time available after reserving a fixed number of powers of the scalar mesh. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

def clockAt (t : ℕ) (η : ℝ) (k : ℕ) := η*(tower t 26789110)^k

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem clock_add : clockAt t η (k+l) = clockAt t η k*(tower t 26789110)^l := by
  rw [clockAt,clockAt,pow_add,mul_assoc]

theorem FieldData.later (z : FieldData t p s B J K η) (stop : k ≤ t) :
    (tower t 27187998)⁻¹ ≤ clockAt t η k ∧
    clockAt t η k ≤ η*tower t 26799110 ∧ clockAt t η k ≤ ((p:ℝ)^24)⁻¹ ∧
    clockAt t η k ≤ 1 := by
  have hi := z.big
  have m := z.room.2.1.le
  have a : clockAt t η k ≤ η*tower t 26799110 :=
    mul_le_mul_of_nonneg_left (tower_raise (by omega) (by decide) stop) m
  have b := a.trans z.small
  exact ⟨z.low.trans (le_mul_of_one_le_right m (one_le_pow₀ (tower_one _ _))),
    a,b,b.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ((tower_one _ _).trans z.large)))⟩

theorem FieldData.positive (z : FieldData t p s B J K η) (k : ℕ) :
    0 < clockAt t η k := mul_pos z.room.2.1 (pow_pos (tower_pos _ _) _)

theorem FieldData.orient (z : FieldData t p s B J K η) (D : Finset (Rot E))
    (stop : k+4 ≤ t) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧
      (q:ℝ)*clockAt t η k ≤ (tower t 26789110)⁻¹ ∧
      ∀ P : Submodule ℝ E, Fixed D id (law.mean (tilted P)) (clockAt t η (k+5)) := by
  have hi := z.big
  have l := (z.later stop).2.2.2
  rw [clock_add] at l ⊢
  have m := z.later (by omega : k ≤ t)
  exact orient_law D (tower_big (by omega) _ (by decide)) (z.positive k)
    (orient_count z.big z.dim) l (orient_box z.big m.1 m.2.2.2)

end

/-! The exceptional space fixed by the common words controls every covariance at the preceding level. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

theorem FieldData.clock_slot (z : FieldData t p s B J K η)
    (stop : k+1 ≤ t) (hard : Rigid D (fun U => op U) (t^74275000) (η*tower t 26799110))
    (cap : Captures D id (t^74275000) (clockAt t η (k+1))
      ((tower t 26789110)⁻¹+(tower t 26789110)⁻¹) C)
    (cov : Covariance W) (fix : Fixed D id W (clockAt t η k))
    (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ 3/(finrank ℝ E:ℝ)*‖x‖^2 := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 74275000)).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  have t₀ := z.big
  have w := z.positive k
  have l := tower_pos t 26789110
  obtain ⟨a,dim,_⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  have e : testScale t ^12 ≤ tower t 26789110 := tower_raise (by omega) (by decide) (by omega)
  obtain ⟨budget,pay⟩ := peak_budget a pos dim e w.le
  have q : Fixed D id W (testScale t ^4*clockAt t η k) :=
    fun _ hv => (fix _ hv).trans (le_mul_of_one_le_left w.le
      (one_le_pow₀ (show 1 ≤ testScale t by linarith)))
  rw [mul_comm (tower t 26789110),← pow_one (tower t 26789110),← clock_add] at budget
  have h := peak_control (C:=C) (θ:=5/(2*(finrank ℝ E:ℝ))) (g:=((testScale t)^4)⁻¹)
    (δ:=3*((tower t 26789110)⁻¹+(tower t 26789110)⁻¹))
    cov q (by positivity) (by positivity) (peak_half big) budget
  refine (h ?_ x hx).trans (mul_le_mul_of_nonneg_right pay (sq_nonneg _))
  intro T cost moves v hv
  have sz := small_fixed hard (z.later stop).2.1
    (by omega : 2*finrank ℝ T ≤ finrank ℝ E) moves
  exact (cap.unit sz moves hv).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num)) (norm_nonneg _))

end

/-! Normalize by one plus the rank so the zero-dimensional defect is allowed. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

variable {d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem tilt_fit (big : 120000000 ≤ t) (high : t^74349000 < d)
    (small : r*t^2 ≤ d) :
    ((r:ℝ)+1)*(3/(d:ℝ))*t ≤ 1 := by
  have tp : 0 < t := by omega
  have dp : 0 < d := by omega
  have u := (Nat.pow_le_pow_right tp (by decide : 2 ≤ (74349000:ℕ))).trans high.le
  have v : 6*t ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have a := Nat.mul_le_mul_left r v
  have w : (r+1)*3*t ≤ d := by
    have z : (r+1)*3*t + (r+1)*3*t = r*(6*t)+6*t := by ring
    omega
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast w

theorem normalize_fix (h : Fixed D id (law.mean (tilted P)) δ) :
    Fixed D id (normalizedTilt law P ((finrank ℝ P:ℝ)+1)) δ := by
  intro U hu
  rw [normalizedTilt,commError_smul,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (commError_nonneg _ _)
    (inv_le_one_of_one_le₀ (by simp))).trans (h _ hu)

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthTurnBad -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! One common exceptional subspace permits iterated reductions of every small defect. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

structure Turning (t p q : ℕ) (D T : Finset (Rot E)) (C : Submodule ℝ E)
    (δ : ℝ) : Prop where
  budget : (q:ℝ)*δ ≤ (tower t 26789110)⁻¹
  inWords : T ⊆ D^(p^4)
  apart : UDSeparated T (1/20000)
  many : 2^(finrank ℝ E*t^27187900) < T.card
  quiet : ∀ X ∈ T, ∀ v ∈ C, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖
  free : ∀ Q : Submodule ℝ E, 2*finrank ℝ Q ≤ finrank ℝ E →
    Fixed D id Q.starProjection δ →
      ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*(tower t 26789110)⁻¹*‖v‖
  drop : ∀ P : Submodule ℝ E, finrank ℝ P*t^2 ≤ finrank ℝ E →
    ∀ W : E →L[ℝ] E, ∃ U ∈ D^q,
      ‖vec (tilted P U * Cᗮ.starProjection * W)‖^2*t ≤ ‖vec W‖^2

theorem FieldData.turning (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^101462800))) (stop : k+36 ≤ t) :
    ∃ q T C, Turning t p q (relatives u B) T C (clockAt t η k) := by
  obtain ⟨law,q,short,bound,fixed⟩ := z.orient (relatives u B) (by omega : k+4 ≤ t)
  obtain ⟨C,T,_,_,_,cap,sub,sep,card,h,e⟩ := z.words _ keep (k+5+1) (by omega)
  have m : clockAt t η k ≤ clockAt t η (k+5+1) := by
    rw [clock_add (k:=k) (l:=6)]
    exact le_mul_of_one_le_right (z.positive k).le (one_le_pow₀ (tower_one _ _))
  refine ⟨q,T,C,bound,sub,sep,card,h,
    fun Q rq fq => e Q rq (fun _ hh => (fq _ hh).trans m),?_⟩
  intro P rk W
  have cov := tilt_cov law (by positivity : (0:ℝ) < (finrank ℝ P:ℝ)+1)
    (by simp : (finrank ℝ P:ℝ) ≤ (finrank ℝ P:ℝ)+1)
  have tp : (0:ℝ) < t := by exact_mod_cast z.room.1
  have a := z.clock_slot (by omega : k+5+1 ≤ t) (z.rigid _ keep) cap cov
    (normalize_fix (fixed P))
  exact turn_pick (rel_one keep.2.1) short tp
    (fun x hx => mean_limit (by positivity) (tilt_fit z.big z.high rk) tp (a x hx)) W

end

/-! Combine quietness on the common subspace with one rotated record. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

omit [DecidableEq (Rot E)] in
theorem quiet_pair (hx : ∀ v ∈ C, ‖X v-v‖ ≤ ε*‖v‖)
    (hy : ∀ v ∈ C, ‖Y v-v‖ ≤ ε*‖v‖) (p : 0 ≤ ε) :
    ‖(op X-op Y)*C.starProjection‖ ≤ 2*ε := by
  refine opNorm_le_bound _ (by positivity) (fun v => ?_)
  let w := C.starProjection v
  change ‖X w-Y w‖ ≤ _
  rw [← sub_sub_sub_cancel_right (X w) (Y w) w]
  have h := proj_mem C v
  exact (norm_sub_le _ _).trans ((add_le_add (hx w h) (hy w h)).trans (by
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (C.norm_starProjection_apply_le _) (by positivity)))

omit [DecidableEq (Rot E)] in
theorem end_record (r : ‖W-W*M‖ ≤ δ) (q : ‖W*C.starProjection‖ ≤ ε) :
    ‖W-W*(M*Cᗮ.starProjection)‖ ≤ δ+ε := by
  have e : W-W*(M*Cᗮ.starProjection) = (W-W*M)*Cᗮ.starProjection + W*C.starProjection := by
    rw [sub_mul,← mul_assoc,show Cᗮ.starProjection = 1-C.starProjection from
      C.starProjection_orthogonal, mul_sub W 1,mul_one]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) Cᗮ.starProjection_norm_le).trans r)) q)

end

/-! Repeated rotated records leave a small common right factor. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

def Records (D : Finset (Rot E)) (q : ℕ) (P : Submodule ℝ E) (s : Finset I)
    (B : I → Rot E) (l : ℕ) (ε : ℝ) : Prop :=
  ∀ V ∈ D^q, ∀ u ⊆ s, u.Nonempty →
    ∃ r, Shrink u r (2^l) ∧ ∀ x ∈ r, ∀ y ∈ r,
      ‖(op (B x)-op (B y))-(op (B x)-op (B y))*tilted P V‖ ≤ ε

theorem Turning.repeat (h : Turning t p q D R C δ)
    (inc : ∀ x ∈ s, B x ∈ R) (ne : s.Nonempty)
    (rk : finrank ℝ P*t^2 ≤ finrank ℝ E) (take : Records D q P s B l ε) (j : ℕ) :
    ∃ r, Shrink s r (2^(j*l)) ∧
      ∃ X : E →L[ℝ] E, ‖X‖ ≤ 1 ∧ ‖vec X‖^2*(t:ℝ)^j ≤ (finrank ℝ E:ℝ) ∧
      ∀ x ∈ r, ∀ y ∈ r, ‖(op (B x)-op (B y))-(op (B x)-op (B y))*X‖ ≤
        j*(ε+2*((p:ℝ)^6)⁻¹) := by
  induction j with
  | zero =>
    refine ⟨s,⟨Subset.rfl,ne,by simp⟩,1,opNorm_le_bound _ zero_le_one (fun x => by simp),
      by rw [vec_id_sq,pow_zero,mul_one],?_⟩
    intros
    simp
  | succ j ih =>
    obtain ⟨u,us,X,xp,xm,xe⟩ := ih
    obtain ⟨V,hV,y⟩ := h.drop P rk X
    obtain ⟨r,ru,re⟩ := take V hV u us.1 us.2.1
    have rs := us.trans ru
    refine ⟨r,by rw [Nat.succ_mul,pow_add]; exact rs,tilted P V*Cᗮ.starProjection*X,?_,?_,?_⟩
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) xp).trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          Cᗮ.starProjection_norm_le).trans (tilted_bound _ _))))
    · rw [pow_succ' (t:ℝ) j,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right y (by positivity)).trans xm
    intro x hx w hw
    rw [Nat.cast_succ,add_mul,one_mul]
    exact turn_triangle xp (xe x (ru.1 hx) w (ru.1 hw)) (end_record (re x hx w hw)
      (quiet_pair (h.quiet _ (inc _ (rs.1 hx))) (h.quiet _ (inc _ (rs.1 hw))) (by positivity)))

end

/-! Numerics for a fixed number of rotations. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t d : ℕ}

theorem turn_small (big : 120000000 ≤ t) (dim : d ≤ t^74650000) :
    4*(d:ℝ) ≤ (t:ℝ)^75000000 := by
  suffices 4*d ≤ t^75000000 by exact_mod_cast this
  have h := Nat.mul_le_mul (show 4 ≤ t by omega) dim
  rw [← pow_succ'] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem turn_fee_fit (big : 120000000 ≤ t) (fee : l ≤ d*t^27187899) :
    75000000*l ≤ d*t^27187900 := by
  have h := Nat.mul_le_mul (show 75000000 ≤ t by omega) fee
  rwa [mul_left_comm t,← pow_succ'] at h

theorem turn_close (big : 120000000 ≤ t) (m : (t:ℝ) ≤ p) :
    2*((↑(75000000:ℕ):ℝ)*(((t:ℝ)^2)⁻¹+2*((p:ℝ)^6)⁻¹)) ≤ 1/20000 := by
  have g : (120000000:ℝ) ≤ t := by exact_mod_cast big
  have tp : 0 < (t:ℝ) := by linarith
  have l : ((p:ℝ)^6)⁻¹ ≤ ((t:ℝ)^2)⁻¹ :=
    inv_anti₀ (by positivity) ((pow_le_pow_left₀ tp.le m 2).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  calc
    _ ≤ 2*((t:ℝ)*(((t:ℝ)^2)⁻¹+2*((t:ℝ)^2)⁻¹)) := by
      have h : (↑(75000000:ℕ):ℝ) ≤ t := by norm_num; linarith
      gcongr
    _ = 6/(t:ℝ) := by field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ tp]; linarith

end

/-! An inexpensive record for each rotation contradicts separation. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

omit [DecidableEq (Rot E)] in
theorem factor_close (tp : 0 < t)
    (size : 4*(finrank ℝ E:ℝ) ≤ (t:ℝ)^j)
    (drop : ‖vec M‖^2*(t:ℝ)^j ≤ (finrank ℝ E:ℝ))
    (rec : ‖W-W*M‖ ≤ ε) : ‖W‖ ≤ 2*ε := by
  have sm : ‖vec M‖^2 ≤ 1/4 := by
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (t:ℝ)^j)]
    linarith only [drop,size]
  have m : ‖M‖ ≤ 1/2 := (norm_lt_vec M).trans (by nlinarith only [sm])
  have h := (norm_mul_le W M).trans (mul_le_mul_of_nonneg_left m (norm_nonneg _))
  linarith only [rec,h,norm_sub_norm_le W (W*M)]

theorem Turning.no_records (h : Turning t p q D R C δ)
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74650000) (m : (t:ℝ) ≤ p)
    (rk : finrank ℝ P*t^2 ≤ finrank ℝ E) (fee : l ≤ finrank ℝ E*t^27187899)
    (take : Records D q P R.attach Subtype.val l (((t:ℝ)^2)⁻¹)) : False := by
  have many := h.many
  have ne : R.attach.Nonempty := Finset.card_pos.mp (by rw [card_attach]; exact (Nat.zero_le _).trans_lt many)
  obtain ⟨r,kp,M,_,drop,rec⟩ := h.repeat (fun x _ => x.property) ne rk take 75000000
  have one : r.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    apply Subtype.ext
    by_contra e
    exact (h.apart x x.property y y.property e).not_ge
      ((factor_close (by omega) (turn_small big dim) drop (rec _ hx _ hy)).trans (turn_close big m))
  have small := kp.2.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (turn_fee_fit big fee)))
  rw [card_attach] at small
  exact many.not_ge (small.trans (mul_le_of_le_one_right (Nat.zero_le _) one))

end

/-! Letters in a common cell already agree on the bad part of a rotated probe. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E}

theorem Turning.rotated (h : Turning t p q D R C δ)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (f : Fixed D id P.starProjection δ)
    (w : Z ∈ D^q) (x : X ∈ R) (y : Y ∈ R) (v : E) (hv : v ∈ P) :
    ‖((X*Z)⁻¹*(Y*Z)) v-v‖ ≤ 14*(tower t 26789110)⁻¹*‖v‖ := by
  have c : commError P.starProjection Z ≤ (tower t 26789110)⁻¹ := by
    rw [commError_as_conjugate]
    exact (stable_word f w).trans h.budget
  have a := proj_motion c hv
  have b := quiet_pair (h.free _ rk f _ y) (h.free _ rk f _ x)
    (show 0 ≤ 5*(tower t 26789110)⁻¹ from mul_nonneg (by norm_num)
      (inv_nonneg.mpr (tower_pos _ _).le))
  let W := op Y-op X
  have g : ‖W‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have s := ((W*P.starProjection).le_opNorm (Z v)).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [Z.norm_map] at s
  have l := (W.le_opNorm (Pᗮ.starProjection (Z v))).trans
    (mul_le_mul g a (norm_nonneg _) (by norm_num))
  rw [← (X*Z).norm_map,map_sub]
  change ‖(X*Z) ((X*Z).symm ((Y*Z) v))-(X*Z) v‖ ≤ _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change ‖W (Z v)‖ ≤ _
  rw [← starProjection_add_starProjection_orthogonal (K:=P) (Z v),map_add]
  exact (norm_add_le _ _).trans ((add_le_add s l).trans (by
    have z := mul_nonneg (inv_nonneg.mpr (tower_pos t 26789110).le) (norm_nonneg v)
    linarith only [z]))

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthNoSample -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Rescale the padded probe estimate, preserving the cost of a linear record. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t d : ℕ}

theorem probe_large (big : 120000000 ≤ t) : 6000001 ≤ t^25 :=
  (by omega : 6000001 ≤ t).trans (Nat.le_self_pow (by decide) _)

theorem probe_power (big : 120000000 ≤ t) (dim : d ≤ t^74650000) :
    d ≤ (t^25)^3000001 := by
  rw [← pow_mul]
  exact dim.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem probe_fee (big : 120000000 ≤ t) (fee : n ≤ t^27187000) (d : ℕ) :
    ((t^25)^9+3)*(n*d) ≤ d*t^27187899 := by
  have h : 3 ≤ t^225 := (by omega : 3 ≤ t).trans (Nat.le_self_pow (by decide) _)
  have c : (t^25)^9+3 ≤ t^226 := by
    rw [← pow_mul,show (25:ℕ)*9=225 by decide,pow_succ' t 225]
    exact (Nat.add_le_add_left h _).trans ((two_mul _).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega)))
  rw [mul_comm n,mul_left_comm _ d]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul c fee).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem probe_margin (big : 120000000 ≤ t) :
    14*(tower t 26789110)⁻¹ ≤ (tower (t^25) 758433)⁻¹ ∧
    (tower (t^25) 758433)⁻¹ ≤ (tower (t^25) 9)⁻¹ := by
  refine ⟨?_,inv_anti₀ (tower_pos _ _) (tower_mono (probe_large big) (by decide))⟩
  have b : 6000001 ≤ t := by omega
  have h : tower (t^25) 758433 = tower t 18960825 := by rw [tower,tower,← pow_mul]
  rw [h,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_right ((by norm_num : (14:ℝ) ≤ 80000).trans
    (tower_big b 18960825 (by decide))) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise b (by decide) (by omega)

end

/-! Account for both occurrences of each word in a test of a conjugated difference. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probes_short (large : tower t 26789110 ≤ (p:ℝ))
    (small : δ ≤ ((p:ℝ)^24)⁻¹) :
    (↑(p^4:ℕ):ℝ)*δ ≤ (tower t 26789110)⁻¹ := by
  have a := (tower_one _ _).trans large
  have b := (tower_pos _ _).trans_le large
  rw [Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left small (by positivity)).trans ?_
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ (p:ℝ)^4)).trans
    ((pow_succ _ _).symm.le.trans (pow_le_pow_right₀ a (by decide)))

variable [DecidableEq Ω]

theorem Turning.tracks (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (large : tower t 26789110 ≤ (p:ℝ)) (small : δ ≤ ((p:ℝ)^24)⁻¹)
    (test : ∀ U ∈ D, TracksTest b₀ x U δ) (w : Z ∈ D^q) (l : X ∈ R) (r : Y ∈ R) :
    TracksTest b₀ x ((X*Z)⁻¹*(Y*Z)) ((tower (t^25) 758433)⁻¹) := by
  have v := test_power test w
  have s := probes_short large small
  have a := (test_power test (h.inWords l)).product v
  have b := (test_power test (h.inWords r)).product v
  intro u hu
  refine (a.inverse.product b u hu).trans (mul_le_mul_of_nonneg_right
    (le_trans ?_ (probe_margin big).1) (by positivity))
  linarith only [s,h.budget,tower_pos t 26789110,inv_pos.mpr (tower_pos t 26789110)]

end

/-! Pay only for the untagged probes on good coordinates. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

theorem Turning.probe_cell (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (fix : Fixed D id P.starProjection δ)
    (b₀ : OrthonormalBasis D₀ ℝ E) (tag : GoodTag z₀ f)
    (bad : ∀ x ∉ z₀, b₀ x ∈ P) (u₀ : Ω → Table M₀ D₀)
    (w : Z ∈ D^q) {r : Finset ↥R} (ne : r.Nonempty) :
    ∃ s, Shrink r s (2^(((t^25)^9+3)*(Fintype.card (Ω × M₀)*finrank ℝ E))) ∧
      ∀ a ∈ s, ∀ c ∈ s, ∀ i j,
        ‖((a.val*Z)⁻¹*(c.val*Z)) (probe b₀ (tagged f (u₀ i)) j)-
          probe b₀ (tagged f (u₀ i)) j‖ ≤ 2*(tower (t^25) 9)⁻¹ := by
  let T := Ω × M₀
  let e := Fintype.equivFin T
  let v : T → E := fun p => goodProbe b₀ z₀ (u₀ p.1) p.2
  have vn (p : T) : ‖v p‖ ≤ 1 := good_probe_norm _ _ _ _
  obtain ⟨s,sub,_,keep,rec⟩ := fix_tuple ne Subtype.val (fun x => Z (v (e.symm x)))
    (fun x => (Z.norm_map _).le.trans (vn _)) ((t^25)^9) (-1)
  refine ⟨s,labels_keep ne sub keep,fun a ha c hc i j => ?_⟩
  have m (p : T) : ‖((a.val*Z)⁻¹*(c.val*Z)) (v p)-v p‖ ≤ (tower (t^25) 9)⁻¹ := by
    have d := rec c hc a ha (e p)
    rw [e.symm_apply_apply] at d
    rw [← (a.val*Z).norm_map,map_sub]
    change ‖(a.val*Z) ((a.val*Z).symm ((c.val*Z) (v p)))-(a.val*Z) (v p)‖ ≤ _
    rwa [LinearIsometryEquiv.apply_symm_apply]
  refine tagged_probe_change b₀ _ tag (inv_nonneg.mpr (tower_pos _ _).le)
    j.1 j.2 (m (i,j.1)) (fun x hx => ?_)
  have l := h.rotated rk fix w a.property c.property _ (bad _ (mem_compl.mp hx))
  rw [b₀.orthonormal.norm_eq_one,mul_one] at l
  exact l.trans ((probe_margin big).1.trans (probe_margin big).2)

end

/-! From fixed padded probes to a common output covariance. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

variable [Nonempty M₀] [DecidableEq M₀] [DecidableEq Ω]

omit [DecidableEq (Rot E)] in
theorem probe_output (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74650000)
    (ord : Fintype.card Ω ≤ t^13343000) (sz : Fintype.card M₀ ≤ t^27187000)
    (tr : TracksTest b₀ x X ((tower (t^25) 758433)⁻¹))
    (fix : ∀ i j, ‖X (probe b₀ (tagged f (u₀ i)) j)-
          probe b₀ (tagged f (u₀ i)) j‖ ≤ 2*(tower (t^25) 9)⁻¹)
    (energy : padEnergy (taggedRows f u₀) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool))) :
    ‖op X * mat (sampled (taggedRows f u₀) x)-mat (sampled (taggedRows f u₀) x)‖ ≤
      (tower (t^25) 4)⁻¹ := by
  have tp : 0 < t := by omega
  have b := probe_large big
  have d : Fintype.card D₀ ≤ (t^25)^3000001 :=
    (Module.finrank_eq_card_basis b₀.toBasis).ge.trans (probe_power big dim)
  have o : Fintype.card Ω ≤ (t^25)^758421 := by
    rw [← pow_mul]
    exact ord.trans (Nat.pow_le_pow_right tp (by decide))
  have jo := o.trans (Nat.pow_le_pow_right (by omega : 0 < t^25) (by decide : 758421 ≤ (3000001:ℕ)))
  have m := probe_power big (sz.trans (Nat.pow_le_pow_right tp (by decide)))
  have all := walsh_card _ _ d m
  have ds : Fintype.card D₀ ≤ (t^25)^3000001 * (2*(t^25)^3000001) :=
    d.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have e := padded_motion (u:=taggedRows f u₀) b₀ (inv_nonneg.mpr (tower_pos _ _).le)
    tr fix (walsh_cost b ds d) (walsh_cost b all d)
    (inv_nonneg.mpr (tower_pos _ _).le) (pad_fit b jo) energy
  exact e.trans (pad_total b jo (pad_test b (by decide : 6 ≤ 758427)
    (by decide : 758427 < 758433) le_rfl (by positivity) (array_size b d o)))

end

/-! The image of any well-conditioned restriction provides a common recovery projection. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

def Visible (t : ℕ) (W : E →L[ℝ] E) : Prop :=
  ∃ G : Submodule ℝ E, finrank ℝ Gᗮ*t^2 ≤ finrank ℝ E ∧
    ∀ x ∈ G, ‖x‖ ≤ tower (t^25) 3 * ‖W x‖

omit [DecidableEq (Rot E)] in
theorem Visible.image (v : Visible t W) :
    ∃ P : Submodule ℝ E, finrank ℝ P*t^2 ≤ finrank ℝ E ∧
      ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ tower (t^25) 3 * ‖x‖ := by
  obtain ⟨G,n,g⟩ := v
  let L := G.map W.toLinearMap
  let f : G →ₗ[ℝ] L := LinearMap.codRestrict L (W.toLinearMap.comp G.subtype)
    (fun x => ⟨x,x.property,rfl⟩)
  have inj : Function.Injective f := by
    intro x y e
    have a : W (x:E) = W (y:E) := congrArg Subtype.val e
    have b := g ((x:E)-(y:E)) (G.sub_mem x.property y.property)
    rw [map_sub,a,sub_self,norm_zero,mul_zero] at b
    exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp b))
  have r : finrank ℝ G ≤ finrank ℝ L := LinearMap.finrank_le_finrank_of_injective inj
  refine ⟨Lᗮ,(Nat.mul_le_mul_right _ ?_).trans n,?_⟩
  · have := L.finrank_add_finrank_orthogonal
    have := G.finrank_add_finrank_orthogonal
    omega
  rw [orthogonal_orthogonal]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨y,rfl,g _ hy⟩

omit [DecidableEq (Rot E)] in
theorem image_record (h : ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ ε*‖x‖)
    (a : ‖M*W‖ ≤ δ) (p : 0 ≤ δ) (e : δ*ε ≤ σ) (s : 0 ≤ σ) :
    ‖M*Pᗮ.starProjection‖ ≤ σ := by
  refine opNorm_le_bound _ s (fun x => ?_)
  obtain ⟨y,g,b⟩ := h _ (proj_mem Pᗮ x)
  change ‖M (Pᗮ.starProjection x)‖ ≤ _
  rw [← g]
  exact ((M*W).le_opNorm y).trans ((mul_le_mul a b (norm_nonneg _) p).trans
    (by rw [← mul_assoc]; exact mul_le_mul e (Pᗮ.norm_starProjection_apply_le x) (norm_nonneg _) s))

end

/-! Recover the letter difference on the rotated image of a sample. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_resolution (big : 120000000 ≤ t) :
    (tower (t^25) 4)⁻¹*tower (t^25) 3 ≤ ((t:ℝ)^2)⁻¹ := by
  have h := probe_large big
  have tp : 0 < t := by omega
  have l : (t:ℝ)^2 ≤ tower (t^25) 3 := by
    rw [← Nat.cast_pow]
    apply strong_dim h _ _ (by decide)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right tp (by decide)
  rw [mul_comm,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left l (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))

variable {Z : Rot E}

omit [DecidableEq (Rot E)] in
theorem probe_factor (big : 120000000 ≤ t)
    (pre : ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ tower (t^25) 3 * ‖x‖)
    (near : ‖(op (X*Z)-op (Y*Z))*W‖ ≤ (tower (t^25) 4)⁻¹) :
    ‖(op X-op Y)-(op X-op Y)*tilted P Z‖ ≤ ((t:ℝ)^2)⁻¹ := by
  have h := image_record pre near (inv_nonneg.mpr (tower_pos _ _).le)
    (probe_resolution big) (by positivity)
  rw [← op_right Z,sub_mul,mul_assoc _ (tilted P Z),tilted,mul_assoc _ (op Z⁻¹),← map_mul,
    inv_mul_cancel,map_one,mul_one,← mul_assoc]
  rw [map_mul,map_mul,← sub_mul,show Pᗮ.starProjection = 1-P.starProjection from
    P.starProjection_orthogonal,mul_sub,mul_one] at h
  exact h

end

/-! A single successful inexpensive sample is incompatible with the separated words. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

variable [Nonempty M₀] [DecidableEq M₀] [DecidableEq Ω]

theorem Turning.no_sample (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (dim : finrank ℝ E ≤ t^74650000) (large : tower t 26789110 ≤ (p:ℝ))
    (small : δ ≤ ((p:ℝ)^24)⁻¹)
    (ord : Fintype.card Ω ≤ t^13343000) (sz : Fintype.card M₀ ≤ t^27187000)
    (fee : Fintype.card Ω * Fintype.card M₀ ≤ t^27187000)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (fix : Fixed D id P.starProjection δ)
    (b₀ : OrthonormalBasis D₀ ℝ E) (tag : GoodTag z₀ f)
    (bad : ∀ x ∉ z₀, b₀ x ∈ P) (test : ∀ U ∈ D, TracksTest b₀ x U δ)
    (energy : padEnergy (taggedRows f u₀) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool))) :
    ¬ Visible t (mat (sampled (taggedRows f u₀) x)) := by
  intro v
  obtain ⟨H,r,pre⟩ := v.image
  have m : (t:ℝ) ≤ p :=
    (strong_dim (t:=t) (by omega) (Nat.le_self_pow (by decide) t) 26789110 (by decide)).trans large
  rw [← Fintype.card_prod] at fee
  refine h.no_records big dim m r (probe_fee big fee _) ?_
  intro W w r₀ _ ne
  obtain ⟨s,k,rec⟩ := h.probe_cell big rk fix b₀ tag bad u₀ w ne
  refine ⟨s,k,fun a ha c hc => probe_factor big pre ?_⟩
  have tr := h.tracks big large small test w c.property a.property
  have near := probe_output big dim ord sz tr (rec _ hc _ ha) energy
  rw [← op_left (c.val*W)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,
    inv_mul_cancel,map_one,sub_mul,one_mul]
  exact near

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSampleError -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A lower trace outside small spaces forces a lower spectral edge by rigidity. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

def Spread (r : ℕ) (W : E →L[ℝ] E) : Prop :=
  ∀ f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E, ∀ u : Finset (Fin (finrank ℝ E)),
    u.card ≤ r → 1/8 ≤ ∑ i ∈ uᶜ, ⟪W (f i),f i⟫

variable {g θ τ : ℝ}

theorem Spread.lower (h : Spread r W) (c : Covariance W)
    (hard : Rigid s (fun i => op (B i)) r τ)
    (fix : Fixed s B W ε) (p : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (small : (finrank ℝ E:ℝ)*(θ+(finrank ℝ E:ℝ)*g) < 1/8)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ Pᗮ < r ∧ ∀ x ∈ P, θ*‖x‖^2 ≤ ⟪W x,x⟫ := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,_⟩ := diag_data c d
  obtain ⟨u,_,sep,hi,lo⟩ := cut_positive gp p pay nn tr
  refine ⟨axis f u,?_,fun _ hx => high_quad d (fun i hi' => (hi i hi').le) hx⟩
  have stable : Fixed s B (axis f u).starProjection τ := by
    intro i hi'
    have j := d.cut (X:=op (B i)) sep gp (fix i hi')
    rw [Fintype.card_fin] at j
    exact j.trans fit
  rcases hard (axis f u) stable with a|b
  · rw [axis_rank] at a
    rw [Fintype.card_fin] at lo
    have z := h f u a.le
    simp only [diag_entry d] at z
    have e := z.trans (sum_le_sum (fun i hi' => lo i (mem_compl.mp hi')))
    rw [sum_const,nsmul_eq_mul] at e
    have k := card_le_univ uᶜ
    rw [Fintype.card_fin] at k
    exact False.elim (small.not_ge (e.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr k) (by positivity))))
  exact b

end

/-! The projection gap uses a single reserved interval of the clock. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

theorem FieldData.spectral_room (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    (finrank ℝ E:ℝ)^2 * ((1/(32*(finrank ℝ E:ℝ)^2))⁻¹*clockAt t η k) ≤
      η*tower t 26799110 := by
  obtain ⟨a,b,_⟩ := z.test_room
  have j := z.big
  have h : 32*(finrank ℝ E:ℝ)^4 ≤ tower t 26789110 := by
    have m : 32 ≤ testScale t := by linarith
    refine (mul_le_mul m (pow_le_pow_left₀ (by positivity) b 4)
      (by positivity) (by linarith)).trans ?_
    rw [← pow_succ']
    exact tower_raise (by omega) (by decide) (by omega)
  have q := (z.later stop).2.1
  rw [clock_add,pow_one] at q
  refine le_trans ?_ q
  rw [one_div,inv_inv]
  linarith only [mul_le_mul_of_nonneg_left h (z.positive k).le]

theorem FieldData.spread_lower (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^101462800))) (stop : k+1 ≤ t)
    (c : Covariance W) (h : Spread (t^74275000) W)
    (fix : Fixed (relatives u B) id W (clockAt t η k)) :
    ∃ H : Submodule ℝ E, finrank ℝ Hᗮ < t^74275000 ∧
      ∀ x ∈ H, 1/(32*(finrank ℝ E:ℝ))*‖x‖^2 ≤ ⟪W x,x⟫ := by
  have p : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  refine h.lower (n:=32*finrank ℝ E) c (z.rigid _ keep) fix (by positivity)
    (by positivity) ?_ ?_ (z.spectral_room stop)
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_one_div_cancel (by positivity : (32:ℝ)*finrank ℝ E ≠ 0)).ge
  field_simp
  linarith

end

/-! Three exceptional spaces still leave room for the rotated probes. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {d m h : ℕ}

theorem sample_fit (big : 120000000 ≤ t) (high : t^74349000 < d)
    (a : n ≤ t^74275000) (b : m ≤ t^74275000) (c : h*t^488 ≤ d) :
    (n+m+h)*t^2 ≤ d := by
  have p : 0 < t := by omega
  have l : t^74275000*t^3 ≤ d := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right p (by decide)).trans high.le
  have u := (Nat.mul_le_mul_right _ a).trans l
  have v := (Nat.mul_le_mul_right _ b).trans l
  have w := (Nat.mul_le_mul_left h (Nat.pow_le_pow_right p (by decide : 3 ≤ (488:ℕ)))).trans c
  rw [pow_succ t 2,← mul_assoc] at u v w
  have u' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans u
  have v' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans v
  have w' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans w
  rw [add_mul,add_mul]
  omega

theorem probe_headroom (big : 120000000 ≤ t) (dim : d ≤ t^74650000) :
    64*(d:ℝ) ≤ tower (t^25) 3 := by
  rw [← Nat.cast_ofNat (n:=64) (R:=ℝ),← Nat.cast_mul]
  refine strong_dim (probe_large big) ?_ _ (by decide)
  rw [← pow_mul]
  exact (Nat.mul_le_mul (show 64 ≤ t by omega) dim).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))

end

/-! On the intersection of three large subspaces the sample has a quantitative lower bound. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {x : E}

omit [FiniteDimensional ℝ E] in
theorem lower_displacement {d : ℝ} (p : 0 < d)
    (lo : 1/(32*d)*‖x‖^2 ≤ ⟪W x,x⟫)
    (err : ⟪O x,x⟫ = d*(⟪W x,x⟫-⟪M x,x⟫))
    (h : ‖O x‖ ≤ 1/100000*‖x‖) :
    ‖x‖ ≤ 64*d*‖M x‖ := by
  by_cases nz : x = 0
  · simp [nz]
  have f := (real_inner_le_norm (O x) x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have g := mul_le_mul_of_nonneg_left (real_inner_le_norm (M x) x) p.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at lo
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr nz)
  linarith only [lo,f,g,err,sq_nonneg ‖x‖]

theorem sample_lower {d : ℝ} (p : 0 < d)
    (lo : 1/(32*d)*‖x‖^2 ≤ ⟪W x,x⟫)
    (hx : x ∈ Q) (hc : x ∈ Cᗮ)
    (h : ‖O*Cᗮ.starProjection‖ ≤ 1/100000)
    (e : O = d • (Q.starProjection*(W-M)*Q.starProjection)) :
    ‖x‖ ≤ 64*d*‖M x‖ := by
  have l := ((O*Cᗮ.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr hc] at l
  refine lower_displacement p lo ?_ l
  rw [e,smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,starProjection_eq_self_iff.mpr hx,
    real_inner_smul_left,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hx,
    sub_apply,inner_sub_left]

end

/-! Control the codimension of the space on which a sample is visible. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {O : E →L[ℝ] E}

theorem FieldData.visible (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^101462800))) (stop : k+1 ≤ t)
    (c : Covariance W) (h : Spread (t^74275000) W)
    (fix : Fixed (relatives u B) id W (clockAt t η k))
    (rk : finrank ℝ P ≤ t^74275000)
    (sym : O.toLinearMap.IsSymmetric)
    (sm : ‖vec O‖^2 * power t 516 ≤ (finrank ℝ E:ℝ))
    (eq : O = (finrank ℝ E:ℝ) • (Pᗮ.starProjection*(W-M)*Pᗮ.starProjection)) :
    Visible t M := by
  have b := z.big
  have p : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  obtain ⟨H,dim,lo⟩ := z.spread_lower keep stop c h fix
  obtain ⟨C,a,g⟩ := discarded (by omega : 6000001 ≤ t) sym sm
  let F := Hᗮ ⊔ P ⊔ C
  refine ⟨Fᗮ,?_,fun x hx => ?_⟩
  · rw [orthogonal_orthogonal]
    have m := (add_rank_bound (Hᗮ ⊔ P) C).trans
      (Nat.add_le_add_right (add_rank_bound Hᗮ P) _)
    exact (Nat.mul_le_mul_right _ m).trans (sample_fit b z.high dim.le rk a)
  have le : Hᗮ ≤ F := le_sup_left.trans le_sup_left
  have hl := orthogonal_le le hx
  rw [orthogonal_orthogonal] at hl
  have hp := orthogonal_le (show P ≤ F from le_sup_right.trans le_sup_left) hx
  have hc := orthogonal_le (show C ≤ F from le_sup_right) hx
  exact (sample_lower p (lo _ hl) hp hc g eq).trans
    (mul_le_mul_of_nonneg_right (probe_headroom b z.dim) (norm_nonneg _))

end

/-! Only the error after compressing the output slot is charged to the sample. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [DecidableEq Ω]

omit [DecidableEq (Rot E)] in
theorem sample_error (P : Submodule ℝ E) (u₀ : Ω → Table M₀ D₀)
    (x : (Ω → D₀) → E) (dp : 0 < (finrank ℝ E:ℝ)) (tp : 6000001 ≤ t)
    (small : ‖sampled u₀ (Pᗮ.starProjection ∘ x) - raw (Pᗮ.starProjection ∘ x)‖^2 ≤
      ((finrank ℝ E:ℝ)*power t 516)⁻¹) :
    ∃ O : E →L[ℝ] E, O.toLinearMap.IsSymmetric ∧
      ‖vec O‖^2 * power t 516 ≤ (finrank ℝ E:ℝ) ∧
      O = (finrank ℝ E:ℝ) • (Pᗮ.starProjection*(mat (raw x)-mat (sampled u₀ x))*Pᗮ.starProjection) := by
  let y := Pᗮ.starProjection ∘ x
  refine ⟨(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y),?_,?_,?_⟩
  · intro z w
    have a : ⟪mat (raw y) z,w⟫ = ⟪z,mat (raw y) w⟫ := raw_symm _ z w
    have b : ⟪mat (sampled u₀ y) z,w⟫ = ⟪z,mat (sampled u₀ y) w⟫ := sample_symm _ _ z w
    change ⟪(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y) z,w⟫ =
      ⟪z,(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y) w⟫
    rw [real_inner_smul_left,real_inner_smul_right,map_sub,sub_apply,sub_apply,
      inner_sub_left,inner_sub_right,a,b]
  · rw [vec_smul,vec_mat,norm_smul,Real.norm_of_nonneg dp.le,norm_sub_rev,mul_pow]
    have h := power_pos tp 516
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small (sq_nonneg _)) h.le).trans ?_
    exact le_of_eq (by field_simp)
  dsimp only [y]
  rw [← neg_sub, map_neg,projected_sample,map_sub,← neg_sub (mat (sampled u₀ x))
    (mat (raw x)),mul_neg,neg_mul]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end
