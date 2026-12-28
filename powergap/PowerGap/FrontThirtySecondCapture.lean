/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtySecondStage

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySecond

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
    (finrank ℝ E:ℝ) ≤ tower t 26982020 ∧
    80000 ≤ tower t 26992020 := by
  have big := st.big
  have h : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have index := st.index
  refine ⟨h,tp,?_,?_,tower_big h _ (by decide)⟩
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_big h _ (by omega)
  have e : t^73407600 ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  unfold tower
  exact_mod_cast st.dim.trans (e.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (26982020:ℕ)))))

theorem Stage.room :
    0 < δ ∧ δ*(tower t 26992020)^24 ≤ ρ ∧ ρ ≤ 1 := by
  obtain ⟨big,_,p,_,_⟩ := st.powers
  have d := lt_of_lt_of_le (inv_pos.mpr (tower_pos _ _)) st.base
  refine ⟨d,?_,(quiet_scale p st.top).1.le⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (tower_raise big (by decide) (by omega)) d.le).trans st.ratio

def Stage.frames : Stages (finrank ℝ E) (t^73225000) ρ :=
  scaleStages (pow_pos st.powers.2.1 _) (tower_one t 26982020) st.powers.2.2.2.1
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
    3*t^73225000 ≤ finrank ℝ E ∧ 3*t^100412800 ≤ t^73225000*t^27187900 ∧
    3*t^73225000 + t^73299000 ≤ t^73300000 := by
  have big := st.big
  have tp : 0 < t := by omega
  have a : 3*t^73225000 ≤ t^73299000 :=
    (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))
  have b : 3*t^73225000+t^73299000 ≤ t^73300000 :=
    (Nat.add_le_add_right a _).trans (power_add (by omega) (by decide) (by decide))
  refine ⟨(Nat.le_add_right _ _).trans (b.trans st.large.le),?_,b⟩
  rw [← pow_add]
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))

theorem Stage.stable : NoSplitAfter s₀ B₀ (t^73225000) (3*t^100412800) (-1) ρ :=
  st.test.1.stable st.labels st.money.2.1

theorem Stage.scalar :
    HasScalarBlock s₀ B₀ (t^100412800) (-1) st.frames :=
  scalar_block st.stable st.money.1 st.frames

theorem Stage.margin (low : h ≤ 2) :
    δ ≤ st.frames.track h ∧
    20*(tower t 26992020)^6*st.frames.track h ≤ ρ := by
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
  ScalarBlock s₀ B₀ (t^100412800) (-1) st.frames h v₁ D₁ M N J₁ K₁

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

theorem Chosen.remain : Shrink s₀ v₁ (2^(h*t^100412800)) :=
  labels_keep st.labels cut.sub cut.price_ok

theorem Chosen.cost (u : Shrink v₁ v₂ (2^(t^100412800))) :
    Shrink s₀ v₂ (2^(t^73225000*t^27187900)) := by
  apply raise_cost (add_cost cut.remain u)
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ cut.stage)).trans st.money.2.1

theorem Chosen.size :
    t^73299000 < finrank ℝ E' ∧ finrank ℝ E' ≤ finrank ℝ E ∧
      finrank ℝ E ≤ finrank ℝ E' + 2*t^73225000 := by
  have part := cut.rank
  have l := st.large
  have m := st.money.2.2
  have k := Nat.mul_le_mul_right (t^73225000) cut.stage
  exact ⟨by omega,LinearMap.finrank_le_finrank_of_injective (f:=M.toLinearMap)
    M.injective,by omega⟩

theorem Chosen.cells_all (u : Shrink v₁ v₂ (2^(t^100412800))) (b : ↥G) (hb : b ∈ v₂) :
    Rigid v₂ (fun i => op ((D₁ b)⁻¹*D₁ i)) (t^73225000) (ρ-4*st.frames.track h) ∧
    ∀ Y, Rotations.Controlled v₂ (fun i => (D₁ b)⁻¹*D₁ i) Y (st.frames.test h) →
      Fits Y J₁ K₁ (t^73225000) st.frames.error := by
  have keep : price v₁ B₀ (-1) ≤ 2^(t^100412800)*price v₂ B₀ (-1) := by
    rw [price_labels,price_labels]
    exact u.2.2
  exact ⟨(cut.toRetained.test st.stable st.money.1 u.1 keep hb).hard,
    cut.scalar _ u.1 keep _ hb⟩

theorem Chosen.cells :
    ScalarCells v₁ D₁ J₁ K₁ (t^73225000) (t^100412800) (ρ-4*st.frames.track h)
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

theorem Chosen.capacity {P : Submodule ℝ E'} (rank : finrank ℝ Pᗮ ≤ t^73299000) :
    finrank ℝ E ≤ finrank ℝ P + t^73300000 := by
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

theorem Chosen.constrained (u : Shrink v₁ v₂ (2^(t^100412800)))
    (rank : finrank ℝ Pᗮ ≤ t^73299000) (b : Preserves v₂ D₁ Z' P (st.frames.test h)) :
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
theorem Chosen.family (u : Shrink v₁ v₂ (2^(t^100412800)))
    (rank : finrank ℝ Pᗮ ≤ t^73299000) (b : Preserves v₂ D₁ Z' P (st.frames.test h)) :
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

end ThirtySecond
end Front
end BGT.Gap.Power.Rotations
