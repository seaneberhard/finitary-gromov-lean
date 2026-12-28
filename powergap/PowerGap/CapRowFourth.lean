/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFourthFieldCase

/-! Projecting an arbitrary cover on the selected summand. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Fourth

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
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

structure CoverStage (t w : ℕ) (G : Finset (Rot F)) (W : Finset (F →L[ℝ] F))
    (s : Finset ↥G) (B : ↥G → Rot E) (L R : E →ₗᵢ[ℝ] F) (δ ρ : ℝ) : Prop where
  big : 120000000 ≤ t
  index : 1500000 ≤ w
  ceiling : w ≤ 1520000
  num : W.card ≤ 2^(t^106700000)
  full : ∀ U ∈ (symmetric G)^(2^(t^27187999)), ∃ Z ∈ W, ‖op U-Z‖ ≤ (((2^(t^27187999):ℕ):ℝ)^100)⁻¹
  labels : s.Nonempty
  large : t^61173000 < finrank ℝ E
  dim : finrank ℝ E ≤ t^62330000
  base : (tower t 27187998)⁻¹ ≤ δ
  ratio : tower t 25949169 * δ ≤ ρ
  top : ρ ≤ ((duration_p t w 18:ℝ)^24)⁻¹
  link : Tracks s (fun i => (i:Rot F)) B L R δ
  test : PairForce s B (t^61173000) (t^61101000) (t^27187900) (duration_p t w 18) ρ

def CoverRemainder (t w : ℕ) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (_ : DecidableEq (Rot F))
    (G : Finset (Rot F)) (W : Finset (F →L[ℝ] F))
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Finset ↥G) (B : ↥G → Rot E)
    (L R : E →ₗᵢ[ℝ] F) (δ ρ : ℝ), CoverStage t w G W s B L R δ ρ

end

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

variable (st : CoverStage t w G W s₀ B₀ L R δ ρ)
include st

theorem CoverStage.powers :
    6000001 ≤ t ∧ 0 < t ∧ 80000 ≤ (duration_p t w 18:ℝ) ∧
    (finrank ℝ E:ℝ) ≤ tower t 25934770 ∧
    80000 ≤ tower t 25944770 := by
  have big := st.big
  have h : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have index := st.index
  refine ⟨h,tp,?_,?_,tower_big h _ (by decide)⟩
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_big h _ (by omega)
  have e : t^62330000 ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  unfold tower
  exact_mod_cast st.dim.trans (e.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (25934770:ℕ)))))

theorem CoverStage.room :
    0 < δ ∧ δ*(tower t 25944770)^24 ≤ ρ ∧ ρ ≤ 1 := by
  obtain ⟨big,_,p,_,_⟩ := st.powers
  have d := lt_of_lt_of_le (inv_pos.mpr (tower_pos _ _)) st.base
  refine ⟨d,?_,(quiet_scale p st.top).1.le⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (tower_raise big (by decide) (by omega)) d.le).trans st.ratio

def CoverStage.frames : Stages (finrank ℝ E) (t^61101000) ρ :=
  scaleStages (pow_pos st.powers.2.1 _) (tower_one t 25934770) st.powers.2.2.2.1
    (le_trans (by norm_num) st.powers.2.2.2.2)
    (tower_raise st.powers.1 (by decide) (by have := st.big; omega)) st.room.1.le
    st.room.2.1 st.room.2.2

end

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

variable (st : CoverStage t w G W s₀ B₀ L R δ ρ)
include st

theorem CoverStage.money :
    3*t^61101000 ≤ finrank ℝ E ∧ 3*t^88288800 ≤ t^61101000*t^27187900 ∧
    3*t^61101000 + t^61172000 ≤ t^61173000 := by
  have big := st.big
  have tp : 0 < t := by omega
  have a : 3*t^61101000 ≤ t^61172000 :=
    (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))
  have b : 3*t^61101000+t^61172000 ≤ t^61173000 :=
    (Nat.add_le_add_right a _).trans (power_add (by omega) (by decide) (by decide))
  refine ⟨(Nat.le_add_right _ _).trans (b.trans st.large.le),?_,b⟩
  rw [← pow_add]
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))

theorem CoverStage.stable : NoSplitAfter s₀ B₀ (t^61101000) (3*t^88288800) (-1) ρ :=
  st.test.1.stable st.labels st.money.2.1

theorem CoverStage.scalar :
    HasScalarBlock s₀ B₀ (t^88288800) (-1) st.frames :=
  scalar_block st.stable st.money.1 st.frames

theorem CoverStage.margin (low : h ≤ 2) :
    δ ≤ st.frames.track h ∧
    20*(tower t 25944770)^6*st.frames.track h ≤ ρ := by
  exact ⟨le_mul_of_one_le_right st.room.1.le (one_le_pow₀ (one_le_pow₀ (tower_one _ _))),
    (stepError_hold (le_trans (by norm_num) st.powers.2.2.2.2) st.room.1.le
      st.room.2.1 low).2⟩

end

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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

abbrev CoverChoice (st : CoverStage t w G W s₀ B₀ L R δ ρ) (h : ℕ)
    (v₁ : Finset ↥G) (D₁ : ↥G → Rot E') (M N : E' →ₗᵢ[ℝ] E) (J₁ K₁ : E' →L[ℝ] E') :=
  ScalarBlock s₀ B₀ (t^88288800) (-1) st.frames h v₁ D₁ M N J₁ K₁

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

theorem CoverChoice.remain : Shrink s₀ v₁ (2^(h*t^88288800)) :=
  labels_keep st.labels cut.sub cut.price_ok

theorem CoverChoice.cost (u : Shrink v₁ v₂ (2^(t^88288800))) :
    Shrink s₀ v₂ (2^(t^61101000*t^27187900)) := by
  apply raise_cost (add_cost cut.remain u)
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ cut.stage)).trans st.money.2.1

theorem CoverChoice.size :
    t^61172000 < finrank ℝ E' ∧ finrank ℝ E' ≤ finrank ℝ E ∧
      finrank ℝ E ≤ finrank ℝ E' + 2*t^61101000 := by
  have part := cut.rank
  have l := st.large
  have m := st.money.2.2
  have k := Nat.mul_le_mul_right (t^61101000) cut.stage
  exact ⟨by omega,LinearMap.finrank_le_finrank_of_injective (f:=M.toLinearMap)
    M.injective,by omega⟩

theorem CoverChoice.cells_all (u : Shrink v₁ v₂ (2^(t^88288800))) (b : ↥G) (hb : b ∈ v₂) :
    Rigid v₂ (fun i => op ((D₁ b)⁻¹*D₁ i)) (t^61101000) (ρ-4*st.frames.track h) ∧
    ∀ Y, Rotations.Controlled v₂ (fun i => (D₁ b)⁻¹*D₁ i) Y (st.frames.test h) →
      Fits Y J₁ K₁ (t^61101000) st.frames.error := by
  have keep : price v₁ B₀ (-1) ≤ 2^(t^88288800)*price v₂ B₀ (-1) := by
    rw [price_labels,price_labels]
    exact u.2.2
  exact ⟨(cut.toRetained.test st.stable st.money.1 u.1 keep hb).hard,
    cut.scalar _ u.1 keep _ hb⟩

theorem CoverChoice.cells :
    ScalarCells v₁ D₁ J₁ K₁ (t^61101000) (t^88288800) (ρ-4*st.frames.track h)
      (st.frames.test h) st.frames.error :=
  ScalarBlock.cells cut st.stable st.money.1 cut.remain.2.1

end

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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

omit cut [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [DecidableEq (Rot F)] in
theorem aux_slack (p : 80000 ≤ α) (d : 0 ≤ δ) (e : η ≤ δ*α)
    (bound : 20*α^6*δ ≤ ρ) : 8*(δ+2*η) ≤ ρ := by
  have le : 1 ≤ α := by linarith
  have k : 2*α ≤ α^6 := (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ α)
    (by linarith : 0 ≤ α)).trans ((sq α).symm.le.trans (pow_le_pow_right₀ le (by decide)))
  have v : 8*(1+2*α) ≤ 20*α^6 := by linarith only [p,k]
  linarith only [mul_le_mul_of_nonneg_right v d,e,bound]

theorem CoverChoice.time :
    0 < st.frames.track h ∧ δ ≤ st.frames.track h ∧
      8*(st.frames.track h+2*st.frames.test h) ≤ ρ := by
  obtain ⟨k,u⟩ := st.margin cut.stage
  have p := st.room.1.trans_le k
  exact ⟨p,k,aux_slack st.powers.2.2.2.2 p.le le_rfl u⟩

theorem CoverChoice.capacity {P : Submodule ℝ E'} (rank : finrank ℝ Pᗮ ≤ t^61172000) :
    finrank ℝ E ≤ finrank ℝ P + t^61173000 := by
  have high := st.money.2.2
  have cap := cut.size.2.2
  have dim := P.finrank_add_finrank_orthogonal
  omega

end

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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

variable [DecidableEq (Rot E')] [DecidableEq (Rot E)] {P : Submodule ℝ E'} {Z' : Rot E'}

theorem CoverChoice.constrained (u : Shrink v₁ v₂ (2^(t^88288800)))
    (rank : finrank ℝ Pᗮ ≤ t^61172000) (b : Preserves v₂ D₁ Z' P (st.frames.test h)) :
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
theorem CoverChoice.family (u : Shrink v₁ v₂ (2^(t^88288800)))
    (rank : finrank ℝ Pᗮ ≤ t^61172000) (b : Preserves v₂ D₁ Z' P (st.frames.test h)) :
    let p := duration_p t w 18
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^27187900) < T.card ∧
        ∀ X ∈ T, ∀ v ∈ Pᗮ, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖ := by
  classical
  obtain ⟨T,s,e,c,g⟩ := cut.constrained u rank b
  exact ⟨T,s,e,(Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ cut.size.2.1)).trans_lt c,
    fun _ x => (g _ x).1⟩

end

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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

variable [DecidableEq (Rot E')] {P : Submodule ℝ E'}

theorem CoverChoice.rigid (u : Shrink v₁ v₂ (2^(t^88288800))) :
    Rigid (relatives v₂ D₁) (fun U => op U) (t^61101000) (ρ-4*st.frames.track h) := by
  obtain ⟨b,hb⟩ := u.2.1
  exact fun P test => (cut.cells_all u b hb).1 P (fun _ hi => test _ (rel_pair hb hi))

theorem CoverChoice.quiet (u : Shrink v₁ v₂ (2^(t^88288800))) (rank : finrank ℝ P ≤ t^61172000)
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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

theorem CoverChoice.limits :
    5*t^61101000 ≤ finrank ℝ E' ∧ (finrank ℝ E':ℝ) ≤ tower t 25934770 ∧
    st.frames.test h ≤ ρ-4*st.frames.track h := by
  obtain ⟨low,up,_⟩ := cut.size
  have a := st.big
  have b := st.powers.2.1
  refine ⟨?_,(Nat.cast_le.mpr up).trans st.powers.2.2.2.1,?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right b (by decide)).trans low.le))
  · linarith only [cut.time.2.2,cut.time.1,st.frames.ep _ cut.stage]

theorem CoverChoice.reserve (small : k ≤ t) :
    st.frames.track h*(tower t 25934770)^k ≤ st.frames.test h :=
  mul_le_mul_of_nonneg_left (tower_raise st.powers.1 (by decide) small) cut.time.1.le

theorem CoverChoice.limit (small : k+30 ≤ t) :
    (tower t 25934770)^30*(st.frames.track h*(tower t 25934770)^k) ≤
      st.frames.track h*(tower t 25934770)^(k+30) ∧
    st.frames.track h*(tower t 25934770)^(k+30) ≤ st.frames.test h := by
  refine ⟨?_,cut.reserve small⟩
  rw [pow_add]
  exact le_of_eq (by ring)

end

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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

variable [DecidableEq (Rot E')]

theorem CoverChoice.capture (u : Shrink v₁ v₂ (2^(t^88288800))) (small : k+30 ≤ t) :
    ∃ P : Submodule ℝ E', finrank ℝ P ≤ t^61101000 ∧ forbidden J₁ K₁ P = P ∧
      Fixed (relatives v₂ D₁) id P.starProjection
        (st.frames.track h*(tower t 25934770)^(k+30)) ∧
      Captures (relatives v₂ D₁) id (t^61101000)
        (st.frames.track h*(tower t 25934770)^k)
        ((tower t 25934770)⁻¹+(tower t 25934770)⁻¹) P := by
  have left : Central v₂ D₁ J₁ := fun _ hi => cut.left _ (u.1 hi)
  have right : Central v₂ D₁ K₁ := fun _ hi => cut.right _ (u.1 hi)
  have cast : ((2^(t^25934770):ℕ):ℝ) = tower t 25934770 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,tower]
  obtain ⟨rk,dim,test⟩ := cut.limits
  obtain ⟨e,f⟩ := cut.limit small
  have z := field_capture cut.units (fun _ v => central_rel left v)
    (fun _ v => central_rel right v) (cut.rigid u) rk
    (m:=2^(t^25934770)) (by rw [cast]; exact tower_big st.powers.1 _ (by decide))
    (by rw [cast]; exact dim) (mul_nonneg cut.time.1.le
      (pow_nonneg (tower_pos _ 25934770).le k)) (by rw [cast]; exact e.trans (f.trans test))
  rw [cast] at z
  obtain ⟨P,a,b,c,d⟩ := z
  exact ⟨P,a,b,fun X hx => (c _ hx).trans e,d⟩

end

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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

theorem CoverChoice.probe :
    st.frames.track h ≤ ρ ∧
    ((duration_p t w 18:ℝ)^6)⁻¹ + 2*((tower t 25934770)⁻¹+(tower t 25934770)⁻¹)
      ≤ 5*(tower t 25934770)⁻¹ := by
  have z := st.index
  have low : tower t 25934770 ≤ (duration_p t w 18:ℝ) := by
    rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  have a : 1 ≤ (duration_p t w 18:ℝ) := (tower_one _ _).trans low
  have b := le_self_pow₀ a (by decide : 6 ≠ (0:ℕ))
  have c := one_div_le_one_div_of_le (tower_pos _ _) (low.trans b)
  rw [one_div,one_div] at c
  exact ⟨by linarith only [cut.time.1,cut.limits.2.2,st.frames.ep _ cut.stage],
    by linarith only [c]⟩

end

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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

variable [DecidableEq (Rot E')]

theorem CoverChoice.simultaneous (u : Shrink v₁ v₂ (2^(t^88288800))) (small : k+30 ≤ t) :
    let p := duration_p t w 18
    let c := tower t 25934770
    let D := relatives v₂ D₁
    ∃ (P : Submodule ℝ E') (T : Finset (Rot E')), finrank ℝ P ≤ t^61101000 ∧
      forbidden J₁ K₁ P = P ∧
      Fixed D id P.starProjection (st.frames.track h*c^(k+30)) ∧
      Captures D id (t^61101000) (st.frames.track h*c^k) (c⁻¹+c⁻¹) P ∧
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
  have pos := tower_pos t 25934770
  exact (Front.Fourth.simultaneous g (by positivity) (by positivity) r f (a _ hx) v hv).trans
    (mul_le_mul_of_nonneg_right cut.probe.2 (norm_nonneg _))

end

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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

theorem CoverChoice.track_all (u : v₂ ⊆ v₁) :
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

theorem CoverChoice.lifted (u : v₂ ⊆ v₁) :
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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

def auxReach (st : CoverStage t w G W s₀ B₀ L R δ ρ) (h : ℕ) :=
  reachField (st.frames.track h) (tower t 25934770)

theorem CoverChoice.long :
    (duration_p t w 18)^4 ≤ auxReach st h := by
  have z := st.index
  apply reach_lower cut.time.1 (tower_pos _ _)
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  · exact le_trans (by norm_num) st.powers.2.2.1
  · exact cut.probe.1.trans st.top

theorem CoverChoice.long_fit (le : (q:ℝ) ≤ tower t 25934770) :
    (q*auxReach st h)*2 ≤ 2^(t^27187999) ∧
    ((q*auxReach st h:ℕ):ℝ)*(4*st.frames.track h)+(tower t 27187999 ^ 100)⁻¹ ≤
      5*(tower t 25934770)⁻¹ := by
  have a := st.powers.1
  have k : ((q*auxReach st h:ℕ):ℝ)*st.frames.track h*tower t 25934770 ≤ 1 :=
    reach_cost cut.time.1 (tower_pos _ _) le
  obtain ⟨b,d⟩ := long_limits (tower_big a 25934770 (by decide))
    (tower_mono (a:=25934770) (b:=27187998) a (by decide)) (tower_raise (k:=27187998) (j:=27187999) a (by decide) (by omega))
    (st.base.trans cut.time.2.1) k
  refine ⟨?_,d⟩
  unfold tower at b
  exact_mod_cast b

end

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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

variable [FiniteDimensional ℝ F] [DecidableEq (Rot E')]

theorem CoverChoice.fine (u : v₂ ⊆ v₁) (le : (q:ℝ) ≤ tower t 25934770) :
    ∃ C : Finset (E' →L[ℝ] E'), C.card ≤ 2^(t^106700000) ∧
      ∀ X ∈ (relatives v₂ D₁)^(q*auxReach st h), ∃ A ∈ C,
        ‖op X-A‖ ≤ 5*(tower t 25934770)⁻¹ := by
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

theorem CoverChoice.long_cover (u : v₂ ⊆ v₁) (ne : v₂.Nonempty)
    {Z : Finset (Rot E')} (sub : Z ⊆ (relatives v₂ D₁)^(auxReach st h))
    (le : (q:ℝ) ≤ tower t 25934770) :
    ∃ C : Finset (E' →L[ℝ] E'), C.card ≤ 2^(t^106700000) ∧
      LongCover Z C q (5*(tower t 25934770)⁻¹) := by
  have g := sym_sub (W:=relatives v₂ D₁) (D:=Z) (a:=auxReach st h)
    (by rw [relative_symmetric ne]; exact sub)
  rw [relative_symmetric ne] at g
  obtain ⟨C,a,b⟩ := cut.fine u le
  rw [Nat.mul_comm, pow_mul] at b
  exact ⟨C,a,fun _ hx => b _ (pow_subset_pow_left g hx)⟩

end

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
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : CoverStage t w G W s₀ B₀ L R δ ρ}

variable (cut : CoverChoice st h v₁ D₁ M N J₁ K₁)
include cut

variable [FiniteDimensional ℝ F] [DecidableEq (Rot E')]

theorem CoverChoice.residual :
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

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem CoverRemainder.scalar (a : CoverRemainder t w) : FieldCase t := by
  obtain ⟨F,f₁,f₂,f₃,f₄,G,W,E,e₁,e₂,e₃,s,B,L,R,δ,ρ,st⟩ := a
  obtain ⟨h,E',g₁,g₂,g₃,v,D,M,N,J,K,cut⟩ := st.scalar
  classical
  exact ⟨duration_p t w 18,↥G,inferInstance,E',g₁,g₂,g₃,inferInstance,
    v,D,J,K,st.frames.track h,CoverChoice.residual cut⟩

end

end Fourth
end Front
end BGT.Gap.Power.Rotations
