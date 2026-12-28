/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhResidualSpread

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The projection to harmonic tensors supported off the selected space preserves spread and near invariance. -/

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

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

omit [Nonempty D₀] in
theorem Selected.stable_inserts (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (b₀ : OrthonormalBasis D₀ ℝ E)
    (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    BlockStable b₀ c₀ u B (inserts b₀ c₀ J K) :=
  inserts_stable b₀ c₀ (fun _ h => z.left _ (d.sub.1 h)) (fun _ h => z.right _ (d.sub.1 h))

omit [Nonempty D₀] in
theorem Selected.joint_tensor (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^12992000)
    (mass : 2/3 ≤ ‖T₀‖) (en : ‖T₀‖ ≤ 1)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100)
    (defect : ‖(inserts b₀ c₀ J K).starProjection T₀‖ ≤ 1/64)
    (move : InPlace b₀ c₀ u B T₀ ε) :
    ∃ x : (Ω → D₀) → E, (∑ j, ‖x j‖^2 ≤ 1) ∧
      (∀ j, x j ∈ Pᗮ) ∧
      (∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y)) ∧
      Steady (relatives u B) b₀ x (2*(ε+4*rankTime t k η i)) ∧
      Spread (t^70405000) (mat (raw x)) := by
  let L := inserts b₀ c₀ J K
  let Y := jointPart L P T₀
  have a := z.insertion_angle ord d.rank b₀ c₀
  have e : ‖T₀-Y‖ ≤ 1/8 := (joint_close a T₀).trans (by
    linarith only [defect,z.projection_cap d.rank flat])
  have f : InPlace b₀ c₀ u B Y (ε+4*rankTime t k η i) := by
    intro V hv
    have g : commError P.starProjection V ≤ rankTime t k η i := d.fixed V hv
    exact (joint_move a (S₀:=liftRot b₀ c₀ V)
      (d.stable_inserts z b₀ c₀ V hv) g T₀ en).trans (add_le_add (move V hv) le_rfl)
  refine ⟨readRows c₀ Y,?_,fun j => joint_right L P T₀ (c₀ j),
    inserts_orth b₀ c₀ (joint_left L P T₀),read_steady f,?_⟩
  · rw [read_energy]
    exact pow_le_one₀ (norm_nonneg _) ((joint_norm _ _ _).trans en)
  exact spread_after c₀ mass (flat_room z.big z.high (norm_nonneg _) flat) e

end

/-! Low-order tensors with small insertion defect and a flat first marginal have norm below two thirds. -/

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

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

theorem Selected.joint_price (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (fee : 4*ε ≤ pairScale t * rankTime t k η i) :
    2*(ε+4*rankTime t k η i) ≤ pairScale t*rankTime t k η i := by
  have p := (d.time_cost z stop).1
  linarith only [fee,p,mul_le_mul_of_nonneg_right (pair_room z.big).1 p]

variable [Finite I]

theorem Selected.low_residual (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000)
    (en : ‖T₀‖ ≤ 1) (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100)
    (defect : ‖(inserts b₀ c₀ J K).starProjection T₀‖ ≤ 1/64)
    (move : InPlace b₀ c₀ u B T₀ ε)
    (fee : 4*ε ≤ pairScale t*rankTime t k η i) :
    ‖T₀‖ ≤ 2/3 := by
  by_contra! h
  have o := ord.trans (Nat.pow_le_pow_right z.room.1 (by decide : (100000:ℕ) ≤ 12992000))
  obtain ⟨x,l,s,f,m,g⟩ := d.joint_tensor z o h.le en flat defect move
  exact d.no_harmonic z stop ext fix al l s f
    (m.relax (d.joint_price z (by omega) fee)) ord g

end

/-! A projection bound on insertions controls the insertion defect after a cut of a harmonic tensor. -/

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

variable [FiniteDimensional ℝ F] {R₀ : Rot E} {S₀ : Rot F}
    {T₀ Y₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}

theorem slot_defect (h : ∀ X ∈ L₀, ‖firstOp P.starProjection X‖ ≤ (1/64)*‖X‖)
    (harm : T₀ ∈ L₀ᗮ) (en : ‖T₀‖ ≤ 1) :
    ‖L₀.starProjection (firstOp Pᗮ.starProjection T₀)‖ ≤ 1/64 := by
  let X := firstOp Pᗮ.starProjection T₀
  let H := L₀.starProjection X
  have m : H ∈ L₀ := proj_mem _ _
  have e : ⟪X,H⟫ = ‖H‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have w := L₀.starProjection_inner_eq_zero X H m
    rw [inner_sub_left] at w
    exact sub_eq_zero.mp w
  have z : ⟪T₀,H⟫ = 0 := (mem_orthogonal' _ _).mp harm H m
  have f : ‖H‖^2 = ⟪T₀,-firstOp P.starProjection H⟫ := by
    rw [← e,show X = firstOp Pᗮ.starProjection T₀ from rfl,first_orth,inner_sub_left,z,first_move,inner_neg_right,zero_sub]
  have l := (real_inner_le_norm T₀ (-firstOp P.starProjection H)).trans
    (mul_le_of_le_one_left (norm_nonneg _) en)
  rw [norm_neg,← f] at l
  change ‖H‖ ≤ 1/64
  rcases (norm_nonneg H).eq_or_lt with q|q
  · rw [← q];norm_num
  exact le_of_mul_le_mul_right (by rw [← sq];exact l.trans (h H m)) q

end

/-! Polynomial costs of one covariance cut fit inside the factor at index five. -/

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

theorem poly_under {n k j : ℕ} (big : 120000000 ≤ t) (bound : n ≤ t^k) (l : k ≤ t^2)
    (large : 3 ≤ j) : (n:ℝ) ≤ tower t j := by
  have tp : 1 ≤ t := by omega
  have v : n ≤ (2:ℕ)^(t^j) := by
    refine bound.trans ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=t)).le k).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ l).trans
      ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right tp large)))
  unfold tower
  exact_mod_cast v

theorem cut_factor {n : ℕ} (big : 120000000 ≤ t) (dim : n ≤ t^71300000) :
    4*(1+8*(n:ℝ)^4) ≤ tower t 5 := by
  let B := tower t 4
  have g : 6000001 ≤ t := by omega
  have d : (n:ℝ) ≤ B := poly_under big dim
    ((by omega : 71300000 ≤ t).trans (Nat.le_self_pow (by decide) t)) (by decide)
  have p : 1 ≤ B := tower_one _ _
  have q : 36 ≤ B := (by norm_num : (36:ℝ) ≤ 80000).trans (tower_big g 4 (by decide))
  have k := pow_le_pow_left₀ (Nat.cast_nonneg _) d 4
  refine le_trans ?_ (tower_raise g (by decide : 4 < 5) (by omega : 5 ≤ t))
  change _ ≤ B^5
  rw [pow_succ' B 4]
  linarith only [k,one_le_pow₀ p (n := 4),mul_le_mul_of_nonneg_right q (show 0 ≤ B^4 by positivity)]

theorem cut_flat [FiniteDimensional ℝ F] {d : ℕ} (X : E ⊗[ℝ] F) (a : √(d:ℝ)*‖mat X‖ ≤ 3/2) :
    (d:ℝ)*‖marginal X‖ ≤ 100 := by
  have u := pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),← marginal_norm] at u
  exact u.trans (by norm_num)

end

/-! One extraction and a contracting remainder. The same lemma will serve at small and large orders. -/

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

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

def ResidualBound (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (u : Finset I) (B : I → Rot E) (L : Submodule ℝ (E ⊗[ℝ] F)) (μ : ℝ) :=
  ∀ T, ‖T‖ ≤ 1 → (finrank ℝ E:ℝ)*‖marginal T‖ ≤ 100 →
    ‖L.starProjection T‖ ≤ 1/64 → InPlace b₀ c₀ u B T μ → ‖T‖ ≤ 2/3

def Removal (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (u : Finset I) (B : I → Rot E) (L : Submodule ℝ (E ⊗[ℝ] F)) (C : Submodule ℝ E)
    (t : ℕ) (μ δ : ℝ) :=
  ∀ ⦃T ε⦄, ‖T‖ ≤ 1 → InPlace b₀ c₀ u B T ε → 0 ≤ ε → tower t 5*ε ≤ μ →
    ∃ H W, H ∈ L ∧ ‖H‖ ≤ 1 ∧ InPlace b₀ c₀ u B H ε ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b₀ c₀ u B W (tower t 5*ε/4) ∧
      ‖firstOp Cᗮ.starProjection (T-H-W)‖ ≤ δ

omit [Nonempty D₀] in
theorem FieldData.one_removal {μ ρ : ℝ} (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^97592800)))
    (ord : Fintype.card Ω ≤ t^12992000)
    (st : BlockStable b₀ c₀ u B (inserts b₀ c₀ J K))
    (res : ResidualBound b₀ c₀ u B (inserts b₀ c₀ J K) μ)
    (cap : Captures (relatives u B) id (t^70405000) ρ δ C)
    (dp : 0 ≤ δ) (pay : μ ≤ ρ) (room : ρ ≤ η*tower t 26278770) :
    Removal b₀ c₀ u B (inserts b₀ c₀ J K) C t μ δ := by
  intro T ε en fix ep cost
  let L := inserts b₀ c₀ J K
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans en
  have zf : InPlace b₀ c₀ u B Z ε := (st.orth b₀ c₀).project b₀ c₀ fix
  have sm := mul_le_mul_of_nonneg_right (cut_factor z.big z.dim) ep
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ ρ := by
    refine le_trans ?_ (cost.trans pay)
    linarith only [sm,ep,mul_nonneg (pow_nonneg (Nat.cast_nonneg (finrank ℝ E)) 4) ep]
  have rp := z.room.2.2.1
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b₀ c₀)
    zn (z.rigid _ keep) ((Nat.zero_le _).trans_lt z.high) (by omega) zf (ok.trans room)
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b₀ c₀ u B W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have o : ‖L.starProjection W‖ ≤ 1/64 :=
    slot_defect (fun _ h => z.insertion_cap ord rank.le h) (proj_mem Lᗮ T) zn
  have wn : ‖W‖ ≤ 2/3 := res W ((first_contract _ _).trans zn)
    (cut_flat W flat) o (fun V hV => (w V hV).trans (by
      linarith only [cost,mul_nonneg (tower_pos t 5).le ep]))
  refine ⟨L.starProjection T,W,proj_mem L T,(L.norm_starProjection_apply_le T).trans en,
    st.project b₀ c₀ fix,wn,w,?_⟩
  have eq : T-L.starProjection T = Z := (starProjection_orthogonal_val _).symm
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  exact (first_capture cap rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end

/-! Iterate the extraction with an abstract price and tolerance, following PowerGap.ManyRemovals. -/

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

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

omit [Nonempty D₀] in
theorem Removal.repeat {μ : ℝ} {T : E ⊗[ℝ] F}
    (step : Removal b₀ c₀ u B L₀ Q t μ δ)
    (big : 6000001 ≤ t) (dp : 0 ≤ δ)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b₀ c₀ u B T ε) (p : 0 ≤ ε)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ μ) :
    ∃ H ∈ L₀, ‖H‖ ≤ 3 ∧ InPlace b₀ c₀ u B H ((tower t 5)^q*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 3*δ + (2/3)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0,L₀.zero_mem,by simp,fun V _ => by simpa using p,?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract _ _).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) dp))
  | succ q ih =>
    let B₁ := tower t 5
    have bigB : 3 ≤ B₁ := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    have bp : 1 ≤ B₁ := tower_one _ _
    have pos : 0 < B₁ := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B₁*ε ≤ B₁^q*(B₁*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨H,W,h,n,f,k,w,y⟩ := step
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b₀ c₀ u B ((3/2:ℝ) • W) (B₁*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b₀ c₀ V W‖ ≤ B₁*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨X,m,sx,fx,z⟩ := ih wn wf ep cost
    refine ⟨H+(2/3:ℝ) • X,L₀.add_mem h (L₀.smul_mem _ m),?_,?_,?_⟩
    · apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      linarith only [n,sx]
    · intro V hV
      rw [map_add,map_smul,add_sub_add_comm,← smul_sub,pow_succ,mul_assoc]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      change _ ≤ B₁^q*(B₁*ε)
      linarith only [f V hV,fx V hV,le,mul_le_mul_of_nonneg_right bigB p]
    · have eq : T - (H+(2/3:ℝ) • X) =
          (T-H-W) + (2/3:ℝ) • ((3/2:ℝ) • W - X) := by
        rw [smul_sub,smul_smul,show (2/3:ℝ)*(3/2) = 1 by norm_num,one_smul]
        abel
      rw [eq,first_sum,first_scalar]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),pow_succ]
      linarith only [z,y,dp,pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) q]

end

/-! The selected projection can be used for all the bounded-order removal steps. -/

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

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

theorem Selected.capture_price (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    pairScale t*rankTime t k η i /4 ≤ rankStep t*rankTime t k η i ∧
    rankStep t*rankTime t k η i ≤ η*tower t 26278770 := by
  have m := z.big
  obtain ⟨l,_,e,g⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have x : pairScale t ≤ rankStep t :=
    tower_mono (by omega) (by decide)
  have a := (pair_room z.big).1
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right x l,mul_le_mul_of_nonneg_right a l,l],
    (wide_budget z.big l).1.trans (e.trans g)⟩

variable [Finite I]

theorem Selected.low_removal (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000)
    (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    Removal b₀ c₀ u B (inserts b₀ c₀ J K) C t
      (pairScale t*rankTime t k η i/4) (localError t) := by
  have o := ord.trans (Nat.pow_le_pow_right z.room.1 (by decide : (100000:ℕ) ≤ 12992000))
  have pay := d.capture_price z (by omega)
  intro T ε en mov ep cost
  refine z.one_removal (d.keep z.room.1 le_rfl d.same) o (d.stable_inserts z b₀ c₀) ?_
    ext.cap (by unfold localError rankStep;have := tower_pos t 100000;positivity) pay.1 pay.2 en mov ep cost
  intro X n f a m
  exact d.low_residual z stop ext fix al ord n f a m (by linarith)

end

/-! Explicit geometric iteration lengths for a small reduced covariance. -/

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

theorem repeat_price {j : ℕ} (big : 120000000 ≤ t) :
    (tower t 5)^(2*t^j) ≤ tower t (j+6) := by
  have pos : 1 ≤ t := by omega
  unfold tower
  rw [← pow_mul,mul_left_comm,← pow_add]
  have a : 5+j+1 = j+6 := by omega
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    ((pow_succ' t (5+j)).symm.le.trans (by rw [a])))

theorem repeat_decay (t j : ℕ) : (2/3:ℝ)^(2*t^j) ≤ (tower t j)⁻¹ := by
  unfold tower
  rw [pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem repeat_fit (big : 120000000 ≤ t) (p : 0 ≤ ε) :
    (tower t 5)^(2*t^10)*(tower t 20*ε) ≤ pairScale t * ε/4 := by
  have a : 6000001 ≤ t := by omega
  have r := (repeat_price (j:=10) big).trans (tower_mono a (by decide : 10+6 ≤ 20))
  have q := tower_pos t 20
  have w : 4 ≤ tower t 20 :=
    (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big a _ (by decide))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),← mul_assoc,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ p
  refine le_trans ?_ (tower_raise a (by decide : 20 < 100) (by omega : 3 ≤ t))
  rw [pow_succ (tower t 20) 2,sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_right r q.le) w (by norm_num) (by positivity)

theorem repeat_small (big : 120000000 ≤ t) :
    0 ≤ localError t ∧ 3*localError t+(2/3:ℝ)^(2*t^10) ≤ 2*(tower t 10)⁻¹ := by
  have a : 6000001 ≤ t := by omega
  have p := tower_pos t 10
  have m : 18*tower t 10 ≤ rankStep t := by
    refine le_trans ?_ (tower_raise a (by decide : 10 < 100000) (by omega : 2 ≤ t))
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (18:ℝ) ≤ 80000).trans (tower_big a _ (by decide))) p.le
  have q := (by positivity : 0 < 18*tower t 10).trans_le m
  have r := one_div_le_one_div_of_le (by positivity : 0 < 18*tower t 10) m
  rw [one_div,one_div,mul_inv] at r
  unfold localError
  exact ⟨by positivity,by linarith only [repeat_decay t 10,r]⟩

end

/-! A bounded-order tensor is approximated after projection by an element of the insertion subspace. -/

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

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

variable [Finite I]

theorem Selected.low_fit (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000)
    (en : ‖T₀‖ ≤ 1)
    (move : InPlace b₀ c₀ u B T₀ (tower t 20 * rankTime t k η i)) :
    ∃ H ∈ inserts b₀ c₀ J K, ‖firstOp Cᗮ.starProjection (T₀-H)‖^2 ≤ (tower t 10)⁻¹ := by
  have h := d.low_removal z stop ext fix al ord c₀
  have e := (d.time_cost z (by omega)).1
  have g := z.big
  have a : 6000001 ≤ t := by omega
  obtain ⟨p,q⟩ := repeat_small z.big
  obtain ⟨H,hH,_,_,w⟩ := h.repeat a p en move (mul_nonneg (tower_pos _ _).le e) _
    (repeat_fit z.big e)
  refine ⟨H,hH,(pow_le_pow_left₀ (norm_nonneg _) (w.trans q) 2).trans ?_⟩
  have m : 4 ≤ tower t 10 :=
    (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big a _ (by decide))
  have y := tower_pos t 10
  rw [mul_pow,inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) y]
  nlinarith only [mul_le_mul_of_nonneg_right m y.le]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
