/- Growth project. Selection of a block and precision of the two designs. Apache-2.0. -/
module
public import PowerGap.UniformDirect
public import PowerGap.FrontCounting
public import PowerGap.FrontLayerSize
public import PowerGap.FrontPairEvade

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
/-- Integer parameters of a selected block. All bounds concern indices, so the
base can be chosen sufficiently large after the index and the dimension. -/
class Zone (indexDim : outParam ℕ) where
  u : ℕ
  v : ℕ
  shape : 50000 ≤ u ∧ 8*u ≤ v ∧ v ≤ u*u ∧
    604000*v ≤ indexDim ∧ indexDim ≤ 660000*v-220000*u

variable {indexDim : ℕ} [Θ : Zone indexDim]

def innerDuration (t w : ℕ) : ℕ := 2^(t^w)

/-! Upper block selected with an additional test on pairs. -/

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

structure Stage (t w : ℕ) (G : Finset (Rot F)) (W : Finset (F →L[ℝ] F))
    (s : Finset ↥G) (B : ↥G → Rot E) (L R : E →ₗᵢ[ℝ] F) (δ ρ : ℝ) : Prop where
  big : 120000000 ≤ t
  index : 220000*Θ.v-1360*Θ.u ≤ w
  wide : indexDim+1 ≤ t
  num : W.card ≤ 2^(t^(1120000*Θ.v))
  full : ∀ U ∈ (symmetric G)^(2^(t^(220000*Θ.v-1))), ∃ Z ∈ W, ‖op U-Z‖ ≤ (((2^(t^(220000*Θ.v-1)):ℕ):ℝ)^100)⁻¹
  labels : s.Nonempty
  large : t^(indexDim-100*Θ.u) < finrank ℝ E
  dim : finrank ℝ E ≤ t^indexDim
  base : (tower t (220000*Θ.v-2))⁻¹ ≤ δ
  ratio : tower t (220000*Θ.v-1335*Θ.u) * δ ≤ ρ
  top : ρ ≤ ((innerDuration t w:ℝ)^24)⁻¹
  link : BGT.Gap.Power.Rotations.Tracks s (fun i => (i:Rot F)) B L R δ
  test : PairForce s B (t^(indexDim-100*Θ.u)) (t^(indexDim-360*Θ.u)) (t^(220000*Θ.v-4*Θ.u)) (innerDuration t w) ρ

def Remains (t w : ℕ) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (_ : DecidableEq (Rot F))
    (G : Finset (Rot F)) (W : Finset (F →L[ℝ] F))
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Finset ↥G) (B : ↥G → Rot E)
    (L R : E →ₗᵢ[ℝ] F) (δ ρ : ℝ), Stage t w G W s B L R δ ρ

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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
    6000001 ≤ t ∧ 0 < t ∧ 80000 ≤ (innerDuration t w:ℝ) ∧
    (finrank ℝ E:ℝ) ≤ tower t (220000*Θ.v-1360*Θ.u) ∧
    80000 ≤ tower t (220000*Θ.v-1340*Θ.u) := by
  have big := st.big
  have h : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have index := st.index
  have wide := st.wide
  refine ⟨h,tp,?_,?_,tower_big h _ (by have := Θ.shape;omega)⟩
  · rw [innerDuration,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_big h _ (by have := Θ.shape;omega)
  have e : t^indexDim ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  unfold tower
  exact_mod_cast st.dim.trans (e.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by have := Θ.shape;omega : 2 ≤ ((220000*Θ.v-1360*Θ.u):ℕ)))))

theorem Stage.room :
    0 < δ ∧ δ*(tower t (220000*Θ.v-1340*Θ.u))^24 ≤ ρ ∧ ρ ≤ 1 := by
  obtain ⟨big,_,p,_,_⟩ := st.powers
  have d := lt_of_lt_of_le (inv_pos.mpr (tower_pos _ _)) st.base
  refine ⟨d,?_,(quiet_scale p st.top).1.le⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (tower_raise big (by have := Θ.shape;omega) (by omega)) d.le).trans st.ratio

def Stage.frames : Stages (finrank ℝ E) (t^(indexDim-360*Θ.u)) ρ :=
  scaleStages (pow_pos st.powers.2.1 _) (tower_one t (220000*Θ.v-1360*Θ.u)) st.powers.2.2.2.1
    (le_trans (by norm_num) st.powers.2.2.2.2)
    (tower_raise st.powers.1 (by have := Θ.shape;omega) (by have := st.big; omega)) st.room.1.le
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
    3*t^(indexDim-360*Θ.u) ≤ finrank ℝ E ∧ 3*t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u) ≤ t^(indexDim-360*Θ.u)*t^(220000*Θ.v-4*Θ.u) ∧
    3*t^(indexDim-360*Θ.u) + t^(indexDim-160*Θ.u) ≤ t^(indexDim-100*Θ.u) := by
  have big := st.big
  have tp : 0 < t := by omega
  have a : 3*t^(indexDim-360*Θ.u) ≤ t^(indexDim-160*Θ.u) :=
    (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by have := Θ.shape;omega)))
  have b : 3*t^(indexDim-360*Θ.u)+t^(indexDim-160*Θ.u) ≤ t^(indexDim-100*Θ.u) :=
    (Nat.add_le_add_right a _).trans (power_add (by omega) (by have := Θ.shape;omega) (by have := Θ.shape;omega))
  refine ⟨(Nat.le_add_right _ _).trans (b.trans st.large.le),?_,b⟩
  rw [← pow_add]
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by have := Θ.shape;omega)))

theorem Stage.stable : NoSplitAfter s₀ B₀ (t^(indexDim-360*Θ.u)) (3*t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)) (-1) ρ :=
  st.test.1.stable st.labels st.money.2.1

theorem Stage.scalar :
    HasScalarBlock s₀ B₀ (t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)) (-1) st.frames :=
  scalar_block st.stable st.money.1 st.frames

theorem Stage.margin (low : h ≤ 2) :
    δ ≤ st.frames.track h ∧
    20*(tower t (220000*Θ.v-1340*Θ.u))^6*st.frames.track h ≤ ρ := by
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
  ScalarBlock s₀ B₀ (t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)) (-1) st.frames h v₁ D₁ M N J₁ K₁

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

theorem Chosen.remain : Shrink s₀ v₁ (2^(h*t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))) :=
  labels_keep st.labels cut.sub cut.price_ok

theorem Chosen.cost (u : Shrink v₁ v₂ (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) :
    Shrink s₀ v₂ (2^(t^(indexDim-360*Θ.u)*t^(220000*Θ.v-4*Θ.u))) := by
  apply raise_cost (add_cost cut.remain u)
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ cut.stage)).trans st.money.2.1

theorem Chosen.size :
    t^(indexDim-160*Θ.u) < finrank ℝ E' ∧ finrank ℝ E' ≤ finrank ℝ E ∧
      finrank ℝ E ≤ finrank ℝ E' + 2*t^(indexDim-360*Θ.u) := by
  have part := cut.rank
  have l := st.large
  have m := st.money.2.2
  have k := Nat.mul_le_mul_right (t^(indexDim-360*Θ.u)) cut.stage
  exact ⟨by omega,LinearMap.finrank_le_finrank_of_injective (f:=M.toLinearMap)
    M.injective,by omega⟩

theorem Chosen.cells_all (u : Shrink v₁ v₂ (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) (b : ↥G) (hb : b ∈ v₂) :
    Rigid v₂ (fun i => op ((D₁ b)⁻¹*D₁ i)) (t^(indexDim-360*Θ.u)) (ρ-4*st.frames.track h) ∧
    ∀ Y, Rotations.Controlled v₂ (fun i => (D₁ b)⁻¹*D₁ i) Y (st.frames.test h) →
      Fits Y J₁ K₁ (t^(indexDim-360*Θ.u)) st.frames.error := by
  have keep : price v₁ B₀ (-1) ≤ 2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))*price v₂ B₀ (-1) := by
    rw [price_labels,price_labels]
    exact u.2.2
  exact ⟨(cut.toRetained.test st.stable st.money.1 u.1 keep hb).hard,
    cut.scalar _ u.1 keep _ hb⟩

theorem Chosen.cells :
    ScalarCells v₁ D₁ J₁ K₁ (t^(indexDim-360*Θ.u)) (t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)) (ρ-4*st.frames.track h)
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

theorem Chosen.capacity {P : Submodule ℝ E'} (rank : finrank ℝ Pᗮ ≤ t^(indexDim-160*Θ.u)) :
    finrank ℝ E ≤ finrank ℝ P + t^(indexDim-100*Θ.u) := by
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

theorem Chosen.constrained (u : Shrink v₁ v₂ (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))))
    (rank : finrank ℝ Pᗮ ≤ t^(indexDim-160*Θ.u)) (b : Preserves v₂ D₁ Z' P (st.frames.test h)) :
    let p := innerDuration t w
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E*t^(220000*Θ.v-4*Θ.u)) < T.card ∧ ∀ X ∈ T,
        (∀ v ∈ Pᗮ, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
        ∃ U ∈ (relatives v₂ B₀)^(p^4), Shadows M U X ((p:ℝ)^4*(2*st.frames.track h)) ∧
          Quiet (M.comp P.subtypeₗᵢ).toLinearMap.range U (((p:ℝ)^7)⁻¹) := by
  exact st.test.constrained (cut.cost u) st.powers.2.2.1 st.top
    ((Nat.mul_le_mul_right _ (by decide : 2 ≤ (3:ℕ))).trans st.money.1)
    (cut.capacity rank) (fun _ hi => cut.track _ (u.1 hi)) cut.time.1.le
    b (st.frames.ep _ cut.stage) cut.time.2.2

omit [DecidableEq (Rot E)] in
theorem Chosen.family (u : Shrink v₁ v₂ (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))))
    (rank : finrank ℝ Pᗮ ≤ t^(indexDim-160*Θ.u)) (b : Preserves v₂ D₁ Z' P (st.frames.test h)) :
    let p := innerDuration t w
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^(220000*Θ.v-4*Θ.u)) < T.card ∧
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

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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

theorem Chosen.rigid (u : Shrink v₁ v₂ (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) :
    Rigid (relatives v₂ D₁) (fun U => op U) (t^(indexDim-360*Θ.u)) (ρ-4*st.frames.track h) := by
  obtain ⟨b,hb⟩ := u.2.1
  exact fun P test => (cut.cells_all u b hb).1 P (fun _ hi => test _ (rel_pair hb hi))

theorem Chosen.quiet (u : Shrink v₁ v₂ (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) (rank : finrank ℝ P ≤ t^(indexDim-160*Θ.u))
    (a : Fixed (relatives v₂ D₁) id P.starProjection (st.frames.test h)) :
    let p := innerDuration t w
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^(220000*Θ.v-4*Θ.u)) < T.card ∧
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
    5*t^(indexDim-360*Θ.u) ≤ finrank ℝ E' ∧ (finrank ℝ E':ℝ) ≤ tower t (220000*Θ.v-1360*Θ.u) ∧
    st.frames.test h ≤ ρ-4*st.frames.track h := by
  obtain ⟨low,up,_⟩ := cut.size
  have a := st.big
  have b := st.powers.2.1
  refine ⟨?_,(Nat.cast_le.mpr up).trans st.powers.2.2.2.1,?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right b (by have := Θ.shape;omega)).trans low.le))
  · linarith only [cut.time.2.2,cut.time.1,st.frames.ep _ cut.stage]

theorem Chosen.reserve (small : k ≤ t) :
    st.frames.track h*(tower t (220000*Θ.v-1360*Θ.u))^k ≤ st.frames.test h :=
  mul_le_mul_of_nonneg_left (tower_raise st.powers.1 (by have := Θ.shape;omega) small) cut.time.1.le

theorem Chosen.limit (small : k+30 ≤ t) :
    (tower t (220000*Θ.v-1360*Θ.u))^30*(st.frames.track h*(tower t (220000*Θ.v-1360*Θ.u))^k) ≤
      st.frames.track h*(tower t (220000*Θ.v-1360*Θ.u))^(k+30) ∧
    st.frames.track h*(tower t (220000*Θ.v-1360*Θ.u))^(k+30) ≤ st.frames.test h := by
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

theorem Chosen.capture (u : Shrink v₁ v₂ (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) (small : k+30 ≤ t) :
    ∃ P : Submodule ℝ E', finrank ℝ P ≤ t^(indexDim-360*Θ.u) ∧ forbidden J₁ K₁ P = P ∧
      Fixed (relatives v₂ D₁) id P.starProjection
        (st.frames.track h*(tower t (220000*Θ.v-1360*Θ.u))^(k+30)) ∧
      Captures (relatives v₂ D₁) id (t^(indexDim-360*Θ.u))
        (st.frames.track h*(tower t (220000*Θ.v-1360*Θ.u))^k)
        ((tower t (220000*Θ.v-1360*Θ.u))⁻¹+(tower t (220000*Θ.v-1360*Θ.u))⁻¹) P := by
  have left : Central v₂ D₁ J₁ := fun _ hi => cut.left _ (u.1 hi)
  have right : Central v₂ D₁ K₁ := fun _ hi => cut.right _ (u.1 hi)
  have cast : ((2^(t^(220000*Θ.v-1360*Θ.u)):ℕ):ℝ) = tower t (220000*Θ.v-1360*Θ.u) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,tower]
  obtain ⟨rk,dim,test⟩ := cut.limits
  obtain ⟨e,f⟩ := cut.limit small
  have z := field_capture cut.units (fun _ v => central_rel left v)
    (fun _ v => central_rel right v) (cut.rigid u) rk
    (m:=2^(t^(220000*Θ.v-1360*Θ.u))) (by rw [cast]; exact tower_big st.powers.1 _ (by have := Θ.shape;omega))
    (by rw [cast]; exact dim) (mul_nonneg cut.time.1.le
      (pow_nonneg (tower_pos _ (220000*Θ.v-1360*Θ.u)).le k)) (by rw [cast]; exact e.trans (f.trans test))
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
    ((innerDuration t w:ℝ)^6)⁻¹ + 2*((tower t (220000*Θ.v-1360*Θ.u))⁻¹+(tower t (220000*Θ.v-1360*Θ.u))⁻¹)
      ≤ 5*(tower t (220000*Θ.v-1360*Θ.u))⁻¹ := by
  have z := st.index
  have low : tower t (220000*Θ.v-1360*Θ.u) ≤ (innerDuration t w:ℝ) := by
    rw [innerDuration,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  have a : 1 ≤ (innerDuration t w:ℝ) := (tower_one _ _).trans low
  have b := le_self_pow₀ a (by decide : 6 ≠ (0:ℕ))
  have c := one_div_le_one_div_of_le (tower_pos _ _) (low.trans b)
  rw [one_div,one_div] at c
  exact ⟨by linarith only [cut.time.1,cut.limits.2.2,st.frames.ep _ cut.stage],
    by linarith only [c]⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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

theorem Chosen.simultaneous (u : Shrink v₁ v₂ (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) (small : k+30 ≤ t) :
    let p := innerDuration t w
    let c := tower t (220000*Θ.v-1360*Θ.u)
    let D := relatives v₂ D₁
    ∃ (P : Submodule ℝ E') (T : Finset (Rot E')), finrank ℝ P ≤ t^(indexDim-360*Θ.u) ∧
      forbidden J₁ K₁ P = P ∧
      Fixed D id P.starProjection (st.frames.track h*c^(k+30)) ∧
      Captures D id (t^(indexDim-360*Θ.u)) (st.frames.track h*c^k) (c⁻¹+c⁻¹) P ∧
      T ⊆ D^(p^4) ∧ UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^(220000*Θ.v-4*Θ.u)) < T.card ∧
      (∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
      ∀ Q : Submodule ℝ E', 2*finrank ℝ Q ≤ finrank ℝ E' →
        Fixed D id Q.starProjection (st.frames.track h*c^k) →
          ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*c⁻¹*‖v‖ := by
  obtain ⟨P,rk,m,fix,g⟩ := cut.capture u small
  have reserve := cut.reserve small
  obtain ⟨T,e,d,n,a⟩ := cut.quiet u
    (rk.trans (Nat.pow_le_pow_right st.powers.2.1 (by have := Θ.shape;omega)))
    (fun _ hi => (fix _ hi).trans reserve)
  refine ⟨P,T,rk,m,fix,g,e,d,n,a,?_⟩
  intro Q low f X hx v hv
  have r := small_fixed (cut.rigid u) ((cut.reserve (by omega : k ≤ t)).trans cut.limits.2.2) low f
  have pos := tower_pos t (220000*Θ.v-1360*Θ.u)
  exact (Front.Moving.simultaneous g (by positivity) (by positivity) r f (a _ hx) v hv).trans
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
    BGT.Gap.Power.Rotations.Tracks v₂ (fun i => (i:Rot F)) D₁ (L.comp M) (R.comp N) (2*st.frames.track h) := by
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
  reachField (st.frames.track h) (tower t (220000*Θ.v-1360*Θ.u))

theorem Chosen.long :
    (innerDuration t w)^4 ≤ reach st h := by
  have z := st.index
  apply reach_lower cut.time.1 (tower_pos _ _)
  · rw [innerDuration,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  · exact le_trans (by norm_num) st.powers.2.2.1
  · exact cut.probe.1.trans st.top

theorem Chosen.long_fit (le : (q:ℝ) ≤ tower t (220000*Θ.v-1360*Θ.u)) :
    (q*reach st h)*2 ≤ 2^(t^(220000*Θ.v-1)) ∧
    ((q*reach st h:ℕ):ℝ)*(4*st.frames.track h)+(tower t (220000*Θ.v-1) ^ 100)⁻¹ ≤
      5*(tower t (220000*Θ.v-1360*Θ.u))⁻¹ := by
  have a := st.powers.1
  have k : ((q*reach st h:ℕ):ℝ)*st.frames.track h*tower t (220000*Θ.v-1360*Θ.u) ≤ 1 :=
    reach_cost cut.time.1 (tower_pos _ _) le
  obtain ⟨b,d⟩ := long_limits (tower_big a (220000*Θ.v-1360*Θ.u) (by have := Θ.shape;omega))
    (tower_mono (a:=(220000*Θ.v-1360*Θ.u)) (b:=(220000*Θ.v-2)) a (by have := Θ.shape;omega)) (tower_raise (k:=(220000*Θ.v-2)) (j:=(220000*Θ.v-1)) a (by have := Θ.shape;omega) (by omega))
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

theorem Chosen.fine (u : v₂ ⊆ v₁) (le : (q:ℝ) ≤ tower t (220000*Θ.v-1360*Θ.u)) :
    ∃ C : Finset (E' →L[ℝ] E'), C.card ≤ 2^(t^(1120000*Θ.v)) ∧
      ∀ X ∈ (relatives v₂ D₁)^(q*reach st h), ∃ A ∈ C,
        ‖op X-A‖ ≤ 5*(tower t (220000*Θ.v-1360*Θ.u))⁻¹ := by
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
    (le : (q:ℝ) ≤ tower t (220000*Θ.v-1360*Θ.u)) :
    ∃ C : Finset (E' →L[ℝ] E'), C.card ≤ 2^(t^(1120000*Θ.v)) ∧
      LongCover Z C q (5*(tower t (220000*Θ.v-1360*Θ.u))⁻¹) := by
  have g := sym_sub (W:=relatives v₂ D₁) (D:=Z) (a:=reach st h)
    (by rw [relative_symmetric ne]; exact sub)
  rw [relative_symmetric ne] at g
  obtain ⟨C,a,b⟩ := cut.fine u le
  rw [Nat.mul_comm, pow_mul] at b
  exact ⟨C,a,fun _ hx => b _ (pow_subset_pow_left g hx)⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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
    let c := tower t (220000*Θ.v-1360*Θ.u)
    ∃ (P : Submodule ℝ E) (T : Finset (Rot E)), finrank ℝ P ≤ t^(indexDim-360*Θ.u) ∧
      forbidden J K P = P ∧
      Fixed D id P.starProjection (η*c^(k+30)) ∧
      Captures D id (t^(indexDim-360*Θ.u)) (η*c^k) (c⁻¹+c⁻¹) P ∧
      T ⊆ D^(p^4) ∧ UDSeparated T (1/20000) ∧
      2^(finrank ℝ E*t^(220000*Θ.v-4*Θ.u)) < T.card ∧
      (∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
      ∀ Q : Submodule ℝ E, 2*finrank ℝ Q ≤ finrank ℝ E →
        Fixed D id Q.starProjection (η*c^k) →
          ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*c⁻¹*‖v‖

structure FieldData (t p : ℕ) (s : Finset I) (B : I → Rot E)
    (J K : E →L[ℝ] E) (η : ℝ) : Prop where
  big : 120000000 ≤ t
  wide : indexDim+1 ≤ t
  high : t^(indexDim-160*Θ.u) < finrank ℝ E
  dim : finrank ℝ E ≤ t^indexDim
  large : tower t (220000*Θ.v-1360*Θ.u) ≤ (p:ℝ)
  low : (tower t (220000*Θ.v-2))⁻¹ ≤ η
  small : η*tower t (220000*Θ.v-1340*Θ.u) ≤ ((p:ℝ)^24)⁻¹
  ne : s.Nonempty
  units : ScalarList J K
  left : Central s B J
  right : Central s B K
  rigid : ∀ u, Shrink s u (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))) →
    Rigid (relatives u B) (fun U => op U) (t^(indexDim-360*Θ.u)) (η*tower t (220000*Θ.v-1340*Θ.u))
  scalar : ∀ u, Shrink s u (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))) → ∀ b ∈ u, ∀ Y,
    Rotations.Controlled u (fun i => (B b)⁻¹*B i) Y (η*tower t (220000*Θ.v-1340*Θ.u)) →
      Fits Y J K (t^(indexDim-360*Θ.u)) (tower t (220000*Θ.v-1360*Θ.u))⁻¹
  words : ∀ u, Shrink s u (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))) →
    CommonWords t p (relatives u B) J K η
  cover : ∃ C : Finset (E →L[ℝ] E), C.card ≤ 2^(t^(1120000*Θ.v)) ∧
    ∀ X ∈ (relatives s B)^((2^(t^(220000*Θ.v-1360*Θ.u)))*reachField η (tower t (220000*Θ.v-1360*Θ.u))),
      ∃ A ∈ C, ‖op X-A‖ ≤ 5*(tower t (220000*Θ.v-1360*Θ.u))⁻¹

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
    FieldData t (innerDuration t w) v₁ D₁ J₁ K₁ (st.frames.track h) := by
  have a := st.index
  have f := cut.limits.2.2
  refine ⟨st.big,st.wide,cut.size.1,cut.size.2.1.trans st.dim,?_,st.base.trans cut.time.2.1,
    ?_,cut.remain.2.1,cut.units,cut.left,cut.right,?_,?_,?_,?_⟩
  · rw [innerDuration,Nat.cast_pow,Nat.cast_ofNat]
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
  exact ⟨innerDuration t w,↥G,inferInstance,E',g₁,g₂,g₃,inferInstance,
    v,D,J,K,st.frames.track h,Chosen.residual cut⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace Growth.Uniform
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Sketch BGT.Gap.Power.Rotations.Front.Rows
open BGT.Gap.Power.Rotations.Front.Moving
open Finset Module
open scoped Pointwise RealInnerProductSpace

set_option maxHeartbeats 850000
set_option maxRecDepth 3400

variable {u v t i : ℕ}

theorem row_bounds (h : Large u v) (hi : i < 2260) :
    604000*v ≤ row u v (i+1) ∧ row u v (i+1) ≤ 660000*v-220000*u := by
  have := Nat.mul_le_mul_left (100*u) (show i+1 ≤ 2260 from hi)
  obtain ⟨p,r,_⟩ := h
  unfold row free old
  omega

@[instance_reducible] def blockZone (u v i : ℕ) (h : Large u v) (hi : i < 2260) : Zone (row u v (i+1)) :=
  ⟨u,v,h.1,h.2.1,h.2.2,row_bounds h hi⟩

theorem row_eq (u v i : ℕ) :
    row u v (i+1)-100*u=row u v i := by
  unfold row
  rw [Nat.mul_succ]
  omega

def SelectedFields : Prop :=
  ∀ u v, Large u v → ∃ L, ∀ t ≥ L, AllGrids u v t →
    ∀ (d : ℕ) (Θ : Zone d), Θ.u=u → Θ.v=v → ¬ @Moving.FieldCase d Θ t

theorem one_field (q : SelectedFields) : Single := by
  intro u v h
  obtain ⟨L,obs⟩ := q u v h
  refine ⟨max L (nextDim u v + 120000000),?_⟩
  intro t ts grids F _ _ _ _ G W num full i hi data
  have big : 120000000 ≤ t := by omega
  have pos := h.1
  have ratio := h.2.1
  let Θ := blockZone u v i h hi
  apply obs t (by omega) grids _ Θ rfl rfl
  apply Moving.Remains.scalar (Θ:=Θ) (w:=height u v)
  obtain ⟨V,a,b,c,s,B,L₁,R,δ,ρ,_,ne,low,top,base,shift,fee,link,test⟩ := data
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,
    V,a,b,c,s,B,L₁,R,δ,ρ,?_⟩
  have large : row u v (i+1)+1 ≤ t := by
    have bound : row u v (i+1) ≤ nextDim u v := (row_bounds h hi).2
    omega
  have eq := row_eq u v i
  refine ⟨big,?_,large,num,full,ne,?_,top,base,?_,fee,link,?_⟩
  · change 220000*v-1360*u ≤ height u v
    unfold height E
    omega
  · change t^(row u v (i+1)-100*u) < finrank ℝ V
    rwa [eq]
  · have dp : 0 ≤ δ := le_trans (inv_nonneg.mpr (tower_pos _ _).le) base
    apply le_trans _ shift
    refine mul_le_mul_of_nonneg_right (tower_mono (by omega : 6000001 ≤ t) ?_) dp
    change 220000*v-1335*u ≤ splitAt u v (i+1)-1
    unfold splitAt exponent E
    omega
  · rw [← eq] at test
    exact test

universe w
theorem after_field {t₀ : ℕ} (pilot : Pilot t₀) (seed : Covers 27188000 74767000)
    (direct : Direct) (q : SelectedFields) (m : ℕ) :
    Both.{w} (4-1/(8*2^m:ℝ)) :=
  reduction pilot seed direct (one_field q) m

end Growth.Uniform
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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
  η * (tower t (220000*Θ.v-1360*Θ.u))^k * (rankStep t ^ 32)^i

theorem rank_width (a : 120000000 ≤ t) :
    80000 ≤ rankStep t ∧ (indexDim+1 ≤ t → ((t^indexDim:ℕ):ℝ) ≤ rankStep t) ∧
    (rankStep t ^ 32)^(t^(220000*Θ.v-4360*Θ.u)) ≤ tower t (220000*Θ.v-1360*Θ.u) := by
  have b : 6000001 ≤ t := by omega
  have p : 0 < t := by omega
  refine ⟨tower_big b _ (by decide),?_,?_⟩
  · intro wide
    have e : t^indexDim ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    unfold rankStep tower
    exact_mod_cast e.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right p (by decide : 2 ≤ (100000:ℕ))))
  unfold rankStep tower
  rw [← pow_mul,← pow_mul,← mul_assoc,mul_right_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ (by omega : 32 ≤ t)).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right p (by have := Θ.shape;omega))))

theorem rank_range (a : 120000000 ≤ t) (ep : 0 ≤ η) (fit : i ≤ t^(220000*Θ.v-4360*Θ.u)) :
    η*(tower t (220000*Θ.v-1360*Θ.u))^k ≤ rankTime t k η i ∧
      rankTime t k η i ≤ η*(tower t (220000*Θ.v-1360*Θ.u))^(k+1) := by
  have p := tower_one t 100000
  have m := mul_nonneg ep (pow_nonneg (tower_pos t (220000*Θ.v-1360*Θ.u)).le k)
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
theorem rank_adjacent (a : 120000000 ≤ t) (ep : 0 ≤ η) (fit : i < t^(220000*Θ.v-4360*Θ.u))
    (stop : k+1 ≤ t) :
    0 ≤ rankTime t k η i ∧
    rankTime t k η i ≤ rankStep t * rankTime t k η i ∧
    9*(rankStep t ^ 30*(rankStep t * rankTime t k η i)) ≤ rankTime t k η (i+1) ∧
    rankTime t k η (i+1) ≤ η*tower t (220000*Θ.v-1340*Θ.u) := by
  have p := (rank_width a).1
  have q : 0 ≤ rankTime t k η i := by
    unfold rankTime
    have := tower_pos t (220000*Θ.v-1360*Θ.u)
    positivity
  refine ⟨q,le_mul_of_one_le_left q (by linarith),?_,?_⟩
  · have z := mul_le_mul_of_nonneg_right (show 9 ≤ rankStep t by linarith)
      (show 0 ≤ rankStep t ^ 30*(rankStep t * rankTime t k η i) by positivity)
    refine z.trans_eq ?_
    simp only [rankTime,pow_succ _ i]
    ring
  exact (rank_range a ep fit).2.trans
    (mul_le_mul_of_nonneg_left (tower_raise (by omega) (by have := Θ.shape;omega) stop) ep)

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem rank_labels (tp : 0 < t) (cap : b ≤ t^(indexDim+3992*Θ.u)) (fit : i ≤ t^(220000*Θ.v-4360*Θ.u)) :
    i*b ≤ t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u) :=
  (Nat.mul_le_mul fit cap).trans
    ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by have := Θ.shape;omega)))

theorem FieldData.room (z : FieldData t p s B J K η) :
    0 < t ∧ 0 < η ∧ 5*t^(indexDim-360*Θ.u) ≤ finrank ℝ E ∧ (finrank ℝ E:ℝ) ≤ rankStep t := by
  have a := z.big
  have b : 0 < t := by omega
  refine ⟨b,(inv_pos.mpr (tower_pos _ _)).trans_le z.low,?_,
    (Nat.cast_le.mpr z.dim).trans ((rank_width a).2.1 z.wide)⟩
  exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right b (by have := Θ.shape;omega)).trans z.high.le))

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
  WindowAt s B J K (t^(indexDim-360*Θ.u)) b (t^(220000*Θ.v-4360*Θ.u)) (rankTime t k η) i u P

theorem FieldData.rank_choice (z : FieldData t p s B J K η) (k b : ℕ) :
    ∃ i u P, Selected t k b s B J K η i u P := by
  have h := z.room.1
  have d := z.room.2.1
  have c := tower_pos t (220000*Θ.v-1360*Θ.u)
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
    (tp : 0 < t) (cap : b ≤ t^(indexDim+3992*Θ.u)) (sub : Shrink u v (2^b)) :
    Shrink s v (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))) := by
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
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) :
    ∃ C, Extension J K (relatives v B) P C (t^(indexDim-360*Θ.u)) (t^(220000*Θ.v-4360*Θ.u))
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
  have a : 80000 ≤ rankStep t := tower_big (by omega) _ (by decide)
  have b := inv_small a (by decide : 1 ≤ (1:ℕ))
  rw [pow_one] at b
  unfold localError
  exact ⟨by positivity,by linarith only [b]⟩

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem extra_count (tp : 0 < t) (h : t^(220000*Θ.v-4360*Θ.u)*n ≤ t^(indexDim-360*Θ.u)) :
    n ≤ t^(indexDim-220000*Θ.v+4000*Θ.u) := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos tp (220000*Θ.v-4360*Θ.u))
  rw [← pow_add]
  exact h.trans (Nat.pow_le_pow_right tp (by have := Θ.shape;omega))

end

/-! The selected space adds at most t^(indexDim-220000*Θ.v+4000*Θ.u) directions after a restriction, even for real tests. -/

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
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) :
    ∃ C, Extension J K (relatives v B) P C (t^(indexDim-360*Θ.u)) (t^(220000*Θ.v-4360*Θ.u))
      (rankStep t * rankTime t k η i) (rankTime t k η (i+1)) (localError t) ∧
      finrank ℝ C ≤ finrank ℝ P + t^(indexDim-220000*Θ.v+4000*Θ.u) := by
  obtain ⟨C,c⟩ := d.extension z cap stop sub
  have x := extra_count z.room.1 c.added
  exact ⟨C,c,(finrank_add_inf_finrank_orthogonal c.le).symm.le.trans
    (Nat.add_le_add_left x _)⟩

theorem Selected.small (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (orth : T ≤ Pᗮ) (half : 2*finrank ℝ T ≤ finrank ℝ E)
    (fix : Fixed (relatives v B) id T.starProjection (rankStep t*rankTime t k η i)) :
    finrank ℝ T ≤ t^(indexDim-220000*Θ.v+4000*Θ.u) := by
  obtain ⟨C,c⟩ := d.extension z cap stop sub
  obtain ⟨a,f⟩ := local_small z.big
  obtain ⟨tp,ep,_,_⟩ := z.room
  obtain ⟨l,g,h,r⟩ := rank_adjacent z.big ep.le d.step stop
  have w := (rank_width z.big).1
  have x := le_mul_of_one_le_left (l.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have fee : rankStep t*rankTime t k η i ≤ η*tower t (220000*Θ.v-1340*Θ.u) := by
    linarith only [x,l,g,h,r]
  have e := small_fixed (z.rigid _ (d.keep tp cap sub)) fee half fix
  exact extra_count tp (c.residual_rank a f orth e fix)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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
      4*(tower t (220000*Θ.v-1360*Θ.u))⁻¹ ≤ (testScale t ^ 12)⁻¹ ∧
      4*(8*t^(indexDim-360*Θ.u)) ≤ finrank ℝ E := by
  have a := z.big
  have b : 6000001 ≤ t := by omega
  have tp := z.room.1
  have big : 80000 ≤ testScale t := tower_big b _ (by decide)
  have ap : 1 ≤ testScale t := by linarith
  refine ⟨big,?_,tower_raise b (by decide) (by omega),?_,?_⟩
  · have e : t^indexDim ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_of_succ_le z.wide))
    unfold testScale tower
    exact_mod_cast z.dim.trans (e.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (1000:ℕ)))))
  · have e : testScale t ^ 13 ≤ tower t (220000*Θ.v-1360*Θ.u) := tower_raise b (by have := Θ.shape;omega) (by omega)
    have x : 4 ≤ testScale t ^ 1 := by rw [pow_one]; linarith
    have f := one_div_le_one_div_of_le (show 0 < testScale t ^ 13 by positivity) e
    rw [one_div,one_div] at f
    exact (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 4)).trans
      (pay_inv ap x (by decide))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 4*8 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right tp (by have := Θ.shape;omega)).trans z.high.le))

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
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i))
    (m : Scaled M) (field : ∀ X ∈ relatives v B, M*op X = op X*M)
    (a : RankError (W-M) (8*t^(indexDim-360*Θ.u)) (4*(tower t (220000*Θ.v-1360*Θ.u))⁻¹)) :
    RankError (Pᗮ.starProjection*(W-M)) (t^(indexDim-220000*Θ.v+4000*Θ.u)) ((testScale t)^3)⁻¹ := by
  obtain ⟨big,dim,step,small,room⟩ := z.test_room
  have p := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  have pos := tower_pos t (220000*Θ.v-1360*Θ.u)
  obtain ⟨root,gap,fee⟩ := residual_scale big (Nat.cast_nonneg _) dim
    (by positivity) small p
  have fp : Fixed (relatives v B) id P.starProjection (testScale t * rankTime t k η i) :=
    fun _ h => (d.fixed _ (rel_sub sub.1 h)).trans (le_mul_of_one_le_left p (by linarith))
  obtain ⟨Q,h,r,f,w⟩ := residual_cut a m room n root field move fp
    (by positivity) (by positivity) gap
  have e := fee.trans (mul_le_mul_of_nonneg_right step p)
  exact rankError_proj (d.small z cap stop sub h (by omega) (fun _ x => (f _ x).trans e)) w

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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

theorem FieldData.controls (z : FieldData t p s B J K η) (sub : Shrink s v (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))))
    (n : ‖vec W‖ ≤ 1) (small : σ ≤ η*tower t (220000*Θ.v-1340*Θ.u))
    (move : Fixed (relatives v B) id W σ) :
    Fits W J K (t^(indexDim-360*Θ.u)) (tower t (220000*Θ.v-1360*Θ.u))⁻¹ := by
  obtain ⟨b,hb⟩ := sub.2.1
  refine z.scalar _ sub b hb W ⟨(norm_lt_vec W).trans n,?_⟩
  exact fun _ h => (move _ (rel_pair hb h)).trans small

theorem Selected.precision (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    testScale t * rankTime t k η i ≤ η*tower t (220000*Θ.v-1340*Θ.u) := by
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
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i)) :
    ∃ a b c d : ℝ, RankError (Pᗮ.starProjection *
      (W - (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K))))
      (t^(indexDim-220000*Θ.v+4000*Θ.u)) ((testScale t)^3)⁻¹ := by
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

/-! The square-root loss from the extra rank is at most one over t^(110000*Θ.v-22000*Θ.u). -/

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
    √(power t (indexDim-220000*Θ.v+4000*Θ.u)) ≤ (power t (110000*Θ.v-22000*Θ.u))⁻¹*√(finrank ℝ E:ℝ) ∧
    √(finrank ℝ E:ℝ)*((testScale t)^3)⁻¹ ≤ (power t (110000*Θ.v-22000*Θ.u))⁻¹ ∧
    (power t (110000*Θ.v-22000*Θ.u))⁻¹ ≤ 1/8 := by
  have t₀ := z.big
  have high : 6000001 ≤ t := by omega
  have a : 8 ≤ power t (110000*Θ.v-22000*Θ.u) := by
    unfold power
    exact_mod_cast (by omega : 8 ≤ t).trans (Nat.le_self_pow (by have := Θ.shape;omega) _)
  have b : 0 < power t (110000*Θ.v-22000*Θ.u) := by linarith
  have h : power t (indexDim-160*Θ.u) ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr z.high.le
  have d := (power_mono high (by have := Θ.shape;omega : (110000*Θ.v-22000*Θ.u) ≤ ((indexDim-160*Θ.u):ℕ))).trans h
  obtain ⟨m,dim,_⟩ := z.test_room
  have s : 1 ≤ testScale t := by linarith
  refine ⟨?_,?_,by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) a⟩
  · rw [le_inv_mul_iff₀ b]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (power_pos high _).le,sq,power_mul,power_mul]
    exact (power_mono high (by have := Θ.shape;omega : ((110000*Θ.v-22000*Θ.u)+(110000*Θ.v-22000*Θ.u)+(indexDim-220000*Θ.v+4000*Θ.u)) ≤ ((indexDim-160*Θ.u):ℕ))).trans h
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
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i))
    (harm : PairHarmonic J K (vec W)) (supp : Pᗮ.starProjection*W = W) :
    ApproxRank W (t^(indexDim-220000*Θ.v+4000*Θ.u)) (9*(power t (110000*Θ.v-22000*Θ.u))⁻¹) := by
  obtain ⟨a,e,f,g,h⟩ := d.scalar z cap stop sub n move
  obtain ⟨dim,fit,tiny⟩ := z.mass_scale
  have l := z.room.2.2.1
  have r := d.rank
  exact harmonic_rank (z.units.scaled a e f g) (by omega) (harm a e f g)
    n supp h dim fit tiny

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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
theorem matrix_fee (a : 120000000 ≤ t) (size : n ≤ t^(indexDim-220000*Θ.v+3992*Θ.u)) :
    (t^(220000*Θ.v-2)+3)*n ≤ t^(indexDim+3992*Θ.u) := by
  have tp : 0 < t := by omega
  have c := pow_pos tp (220000*Θ.v-2)
  have h : t^(220000*Θ.v-2)+3 ≤ t^(220000*Θ.v-1) := by
    rw [show (220000*Θ.v-1)=(220000*Θ.v-2)+1 by have := Θ.shape;omega,pow_succ' _ (220000*Θ.v-2)]
    have l := Nat.mul_le_mul_right (t^(220000*Θ.v-2)) (by omega : 4 ≤ t)
    omega
  rw [show (indexDim+3992*Θ.u) = (220000*Θ.v-1) + (indexDim-220000*Θ.v+3992*Θ.u) + 1 by have := Θ.shape;omega, pow_succ]
  exact ((Nat.mul_le_mul h size).trans (pow_add _ _ _).symm.le).trans
    (Nat.le_mul_of_pos_right _ tp)

theorem Selected.matrix_space (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (small : finrank ℝ L₀ ≤ t^(indexDim-220000*Θ.v+3992*Θ.u))
    (near : Fixed (relatives u B) (fun U => congrIsometry U U) L₀.starProjection σ)
    (sp : 0 ≤ σ) (fee : 4*σ ≤ testScale t * rankTime t k η i)
    (x : E ⊗[ℝ] E) (hx : x ∈ L₀) (n : ‖x‖ ≤ 1)
    (harm : PairHarmonic J K x) (supp : Pᗮ.starProjection * mat x = mat x) :
    ApproxRank (mat x) (t^(indexDim-220000*Θ.v+4000*Θ.u)) (9*(power t (110000*Θ.v-22000*Θ.u))⁻¹) := by
  have h := z.room.2.1
  have a := (rank_range (k:=k) z.big h.le d.step.le).1
  have b := le_mul_of_one_le_right h.le (one_le_pow₀ (tower_one t (220000*Θ.v-1360*Θ.u)) (n:=k))
  have r := b.trans a
  have g := mul_le_mul_of_nonneg_right (z.test_room.1) (h.le.trans r)
  have chance : ((2:ℝ)^(t^(220000*Θ.v-2)))⁻¹+2*σ ≤ testScale t*rankTime t k η i := by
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

end Moving
end Front
end BGT.Gap.Power.Rotations
