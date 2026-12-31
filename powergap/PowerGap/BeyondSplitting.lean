/- Growth project. Moving the rank of a split by a second cut.
   Apache-2.0. -/
module
public import PowerGap.BeyondSmoothing

@[expose] public noncomputable section
namespace Growth.MoveRank
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset Module
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 1120000
set_option maxRecDepth 2200
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Γ →* Rot E} {v z : E} {k n i j : ℕ} {r t : ℝ}
  {x : Γ} {C X Y : Finset Γ}
open FrameImprovement (double)
open BGT.Gap.Power.Rotations.Sketch hiding turn
open WordIntegral FrameRows CornerBounds ContinuousLinearMap TensorProduct
variable [FiniteDimensional ℝ E] {D N : E →L[ℝ] E} {M : Rot E} {w : E ⊗[ℝ] E}
  {h δ ε K : ℝ} {g : Γ} {P H Q : Submodule ℝ E}
open TensorBoard Submodule TransportCuts MeanAction BottomTrace
variable {B A T : E →L[ℝ] E} {ρ η σ γ : ℝ}
open AveragedLine
variable {J R Z : Submodule ℝ E}
theorem inject (s : ∀ v ∈ P, Q.starProjection v = 0 → v = 0) :
    finrank ℝ P ≤ finrank ℝ Q := by
  let T := Q.orthogonalProjectionOnto.toLinearMap.comp P.subtype
  have i : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro y p
    exact Subtype.ext (s _ y.property (congrArg (fun z : Q => (z:E)) p))
  exact LinearMap.finrank_le_finrank_of_injective i

theorem lower (c : Cut (residual J H) γ Q B) (e : Q ≤ Jᗮ) (m : v ∈ Q) :
    γ*‖v‖^2 ≤ ‖H.starProjection v‖^2 := by
  have f := c.floor v
  rwa [starProjection_eq_self_iff.mpr m,residual_quad,starProjection_eq_self_iff.mpr (e m)] at f

theorem rank (c : Cut (residual J H) γ Q B) (e : Q ≤ Jᗮ) (p : 0 < γ) :
    finrank ℝ Q ≤ finrank ℝ H := by
  apply inject
  intro v m h
  by_contra t
  have g := lower c e m
  rw [h,norm_zero,zero_pow (by decide)] at g
  exact (mul_pos p (pow_pos (norm_pos_iff.mpr t) 2)).not_ge g

theorem inside (c : Cut (residual J H) γ Q B) (e : Q ≤ Jᗮ)
    (q : P ≤ Q) (u : η < γ)
    (h : ‖Rᗮ.starProjection*H.starProjection*P.starProjection‖ ≤ η) :
    finrank ℝ P ≤ finrank ℝ R := by
  apply inject
  intro v m j
  by_contra t
  have k := norm_pos_iff.mpr t
  have z := (Rᗮ.starProjection*H.starProjection*P.starProjection).le_of_opNorm_le h v
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr m,mul_apply_eq_comp] at z
  have w : Rᗮ.starProjection v = v := by
    rw [starProjection_orthogonal_val,j,sub_zero]
  have a := (abs_real_inner_le_norm (Rᗮ.starProjection (H.starProjection v)) v).trans
    (mul_le_mul_of_nonneg_right z k.le)
  rw [inner_starProjection_left_eq_right,w,proj_sq,abs_of_nonneg (sq_nonneg _),
    mul_assoc,←pow_two] at a
  exact (mul_lt_mul_of_pos_right u (pow_pos k 2)).not_ge ((lower c e (q m)).trans a)
end Growth.MoveRank
end
@[expose] public noncomputable section
namespace Growth.MoveRank
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset Module
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 1120000
set_option maxRecDepth 2200
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Γ →* Rot E} {v z : E} {k n i j : ℕ} {r t : ℝ}
  {x : Γ} {C X Y : Finset Γ}
open FrameImprovement (double)
open BGT.Gap.Power.Rotations.Sketch hiding turn
open WordIntegral FrameRows CornerBounds ContinuousLinearMap TensorProduct
variable [FiniteDimensional ℝ E] {D N : E →L[ℝ] E} {M : Rot E} {w : E ⊗[ℝ] E}
  {h δ ε K : ℝ} {g : Γ} {P H Q : Submodule ℝ E}
open TensorBoard Submodule TransportCuts MeanAction BottomTrace
variable {B A T : E →L[ℝ] E} {ρ η σ γ : ℝ}
open AveragedLine
variable {J R Z : Submodule ℝ E}
theorem project (c : Cut (residual J H) γ Q B) (e : Q ≤ Jᗮ)
    (q : P ≤ Q) (u : η < γ)
    (p : 0 < ρ) (r : ρ ≤ 1) (t : 0 ≤ η) (s : finrank ℝ E * ρ ≤ η^2)
    (v : Stays U H.starProjection X δ) (z : Stays U P.starProjection X ε) :
    ∃ R ≤ H, finrank ℝ R = finrank ℝ P ∧
      Stays U R.starProjection X
        ((finrank ℝ E:ℝ)^2*(ρ⁻¹*(δ+(ε+δ)))) := by
  obtain ⟨R,A,h,j⟩ := residual_cut Hᗮ P p r
  have y : R ≤ H := by simpa only [orthogonal_orthogonal] using j
  have l := residual_bound h s t
  simp only [orthogonal_orthogonal] at l
  exact ⟨R,y,Nat.le_antisymm (rank h j p) (inside c e q u l),
    residual_comm h (FixedBuffer.complement v) z⟩

theorem decompose (c : Cut (residual J H) γ Q B) (v : E) :
    ‖Jᗮ.starProjection (H.starProjection (Jᗮ.starProjection v))‖ ≤
      ‖Q.starProjection v‖ + (finrank ℝ E*γ)*‖v‖ := by
  have t := (residual J H*Qᗮ.starProjection).le_of_opNorm_le c.lower v
  have y : ‖residual J H (Q.starProjection v)‖ ≤ ‖Q.starProjection v‖ :=
    (Jᗮ.norm_starProjection_apply_le _).trans ((H.norm_starProjection_apply_le _).trans
      (Jᗮ.norm_starProjection_apply_le _))
  change ‖residual J H v‖ ≤ _
  nth_rw 1 [←starProjection_add_starProjection_orthogonal (K:=Q) v]
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add y t)

theorem conj (c : Cut (residual J H) γ Q B)
    (v : Stays U J.starProjection X δ) (z : Stays U H.starProjection X ε)
    (e : (finrank ℝ E:ℝ)^2*(γ⁻¹*(δ+(ε+δ))) ≤ t) :
    Stays U Q.starProjection X t := QuietBrackets.Stays.up (residual_comm c v z) e
end Growth.MoveRank
end


/- Growth project. Common scales for the two spectral cuts.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SteeringScale
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction BGT.Gap.Power.Rotations.Sketch
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
abbrev W (c : Window) := exp (scale c.t 976000/100)
abbrev K (c : Window) := f c 1000
abbrev tiny (c : Window) := ((Λ c:ℝ))⁻¹
abbrev firstCut (c : Window) := (W c^20)⁻¹
abbrev secondCut (c : Window) := (W c^60)⁻¹
abbrev shadow (c : Window) := (W c^120000)⁻¹
abbrev idle (c : Window) := (W c^430)⁻¹

theorem wp (c : Window) : 0 < W c := Real.exp_pos _
theorem ko (c : Window) : 1 ≤ K c := fo ..
theorem height (c : Window) : 30000 ≤ K c := by
  unfold K
  linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 1000)]
theorem cube (c : Window) : K c^10 ≤ M c :=
  fixed c (by norm_num) (by norm_num) _ (by decide)

theorem span (h : Sized c) : M c^1000 ≤ W c := by
  rw [←log_le_log_iff (pow_pos (mp c) _) (wp c),Real.log_pow,Nat.cast_ofNat,W,Real.log_exp]
  have a : log (M c) ≤ 2*scale c.t 955000 := FrameScales.log_hi c (by norm_num)
  have z := NumericalWindow.more h.high (by norm_num : (200000:ℝ) ≤ 10^90)
    (by norm_num : (955000:ℝ)+1 ≤ 976000)
  linarith only [a,z]

theorem first (c : Window) : K c ≤ M c :=
  (le_self_pow₀ (ko c) (by decide : 10 ≠ 0)).trans (cube c)

theorem hi (h : Sized c) : M c ≤ W c :=
  (le_self_pow₀ (mo c) (by decide : 1000 ≠ 0)).trans (span h)

theorem large (h : Sized c) : 30000 ≤ W c := (height c).trans ((first c).trans (hi h))

theorem wo (h : Sized c) : 1 ≤ W c := (mo c).trans (hi h)

theorem compare (h : Sized c) : W c^100 ≤ A c ∧ A c ≤ W c^101 := by
  have e : W c^100 = exp (scale c.t 976000) := by
    rw [W,←Real.exp_nat_mul,Nat.cast_ofNat]
    congr 1
    ring
  constructor
  · rw [e]
    exact Nat.le_ceil _
  have p := one_le_pow₀ (n:=100) (wo h)
  have q : 2 ≤ W c := (by norm_num : (2:ℝ) ≤ 30000).trans (large h)
  have y : A c < exp (scale c.t 976000)+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  rw [←e] at y
  rw [pow_succ' _ 100]
  exact y.le.trans ((show W c^100+1 ≤ 2*W c^100 by linarith only [p]).trans
    (mul_le_mul_of_nonneg_right q (by positivity)))

theorem bound (s : Source c S D L R σ U) :
    2*((finrank ℝ E:ℝ)^2+finrank ℝ E+1) ≤ K c := by
  have x := s.ground.dim
  have y := pow_le_pow_left₀ (Nat.cast_nonneg _) x 2
  rw [scale_mul,Nat.cast_ofNat] at y
  have e := NumericalWindow.positive c.time
  have a := NumericalWindow.more s.sized.high (by norm_num : (6:ℝ) ≤ 10^90)
    (by norm_num : (3000001:ℝ)*2+1 ≤ 10000000)
  have b := scale_mono e.le (by norm_num : (3000001:ℝ) ≤ 3000001*2)
  have o := one_scale e.le (by norm_num : (0:ℝ) ≤ 3000001)
  apply le_trans _ (WordScales.bound c.time (by norm_num)
    (by norm_num : (10000000:ℝ) ≤ 1000000000))
  linarith only [a,b,o,x,y]
end Growth.SteeringScale
end
@[expose] public noncomputable section
namespace Growth.SteeringScale
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction BGT.Gap.Power.Rotations.Sketch
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
theorem Λpos (c : Window) : 0 < Λ c := pow_pos (WordScales.pos ..) _

theorem Λcast (c : Window) : (Λ c:ℝ) = A c^10000000 := Nat.cast_pow ..

theorem Λbound (c : Window) : Λ c ≤ fast c 976001 :=
  WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)

theorem down (h : Sized c) : tiny c ≤ (W c^130000)⁻¹ := by
  rw [tiny,Λcast]
  apply inv_anti₀ (pow_pos (wp ..) _)
  apply le_trans _ (pow_le_pow_left₀ (by have := wp c;positivity) (compare h).1 10000000)
  rw [←pow_mul]
  exact pow_le_pow_right₀ (wo h) (by decide)

theorem below (h : Sized c) : (W c^202)⁻¹ ≤ loose c := by
  apply inv_anti₀ (pow_pos (ap ..) _)
  simpa only [←pow_mul] using pow_le_pow_left₀ (ap c).le (compare h).2 2

theorem screen (h : Sized c) : 2*shadow c ≤ AffineTracking.close (W c) := by
  have y : 2 ≤ W c := by linarith only [large h]
  have z := wp c
  apply le_trans (mul_le_mul_of_nonneg_right y (by unfold shadow;positivity))
  unfold AffineTracking.close
  simpa only [pow_one] using FrameSupply.tail (wo h) (by decide : 1+100000 ≤ 120000)

theorem add (h : Sized c) : shadow c + (W c^440)⁻¹ ≤ idle c := by
  have y : 2 ≤ W c := by linarith only [large h]
  have t : shadow c ≤ (W c^440)⁻¹ := inv_anti₀ (pow_pos (wp c) _)
    (pow_le_pow_right₀ (wo h) (by decide))
  have z := wp c
  apply le_trans (b:=W c*(W c^440)⁻¹)
  · have p := mul_le_mul_of_nonneg_right y (show 0 ≤ (W c^440)⁻¹ by positivity)
    linarith only [t,p]
  simpa only [pow_one] using FrameSupply.tail (wo h) (by decide : 1+430 ≤ 440)

theorem rest (h : Sized c) : idle c ≤ loose c :=
  (inv_anti₀ (pow_pos (wp c) _) (pow_le_pow_right₀ (wo h)
    (by decide : 202 ≤ 430))).trans (below h)
end Growth.SteeringScale
end
@[expose] public noncomputable section
namespace Growth.SteeringScale
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction BGT.Gap.Power.Rotations.Sketch
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
theorem power (h : Sized c) (v : (d:ℝ) ≤ W c)
    (p : 0 ≤ δ) (q : 0 ≤ η) (u : δ ≤ (W c^m)⁻¹) (w : η ≤ (W c^m)⁻¹)
    (e : 3+n+k ≤ m) :
    (d:ℝ)^2*(((W c^n)⁻¹)⁻¹*(δ+(η+δ))) ≤ (W c^k)⁻¹ := by
  have z := wp c
  have t : 3 ≤ W c := by linarith only [large h]
  have l : δ+(η+δ) ≤ W c*(W c^m)⁻¹ := by
    have f := mul_le_mul_of_nonneg_right t (show 0 ≤ (W c^m)⁻¹ by positivity)
    linarith only [u,w,f]
  rw [inv_inv]
  apply le_trans (b:=W c^2*(W c^n*(W c*(W c^m)⁻¹)))
  · gcongr
  rw [←mul_assoc,←mul_assoc,←pow_add,←pow_succ]
  exact FrameSupply.tail (wo h) (by omega)

theorem primary (s : Source c S D L R σ U) :
    (finrank ℝ E:ℝ)^2*((firstCut c)⁻¹*(tiny c+(tiny c+tiny c))) ≤ shadow c := by
  have z := Λpos c
  have y : 0 ≤ tiny c := by unfold tiny;positivity
  have h := s.sized
  exact power h ((scales s.ground).dim.trans (hi h)) y y (down h) (down h) (by decide)

theorem next (s : Source c S D L R σ U) :
    (finrank ℝ E:ℝ)^2*((secondCut c)⁻¹*(tiny c+((W c^440)⁻¹+tiny c))) ≤ loose c := by
  have z := Λpos c
  have w := wp c
  have y : 0 ≤ tiny c := by unfold tiny;positivity
  have h := s.sized
  have b := (down h).trans (inv_anti₀ (pow_pos w 440)
    (pow_le_pow_right₀ (wo h) (by decide)))
  exact (power h ((scales s.ground).dim.trans (hi h)) y
    (by positivity : 0 ≤ (W c^440)⁻¹) b le_rfl (by decide : 3+60+202 ≤ 440)).trans (below h)

theorem gap (s : Source c S D L R σ U) :
    finrank ℝ E * secondCut c ≤ ((W c^21)⁻¹)^2 ∧ (W c^21)⁻¹ < firstCut c := by
  have h := s.sized
  have p := wp c
  constructor
  · rw [inv_pow,←pow_mul]
    apply le_trans (mul_le_mul_of_nonneg_right ((scales s.ground).dim.trans (hi h))
      (by unfold secondCut;positivity))
    simpa only [pow_one] using FrameSupply.tail (wo h) (by decide : 1+21*2 ≤ 60)
  exact (inv_lt_inv₀ (pow_pos p _) (pow_pos p _)).mpr
    (pow_lt_pow_right₀ (by linarith only [large h]) (by decide))
end Growth.SteeringScale
end

/- Growth project. The active and inactive parts of a compressed affine alphabet.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SteeringView
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
def up (Q : Submodule ℝ E) (L : Submodule ℝ Q) :=
  L.map Q.subtypeₗᵢ.toLinearMap

omit [FiniteDimensional ℝ E] in
theorem sub (Q : Submodule ℝ E) (L : Submodule ℝ Q) : up Q L ≤ Q := by
  intro x h
  obtain ⟨y,_,rfl⟩ := h
  exact y.property

omit [FiniteDimensional ℝ E] in
theorem rank (Q : Submodule ℝ E) (L : Submodule ℝ Q) :
    finrank ℝ (up Q L) = finrank ℝ L := map_rank Q.subtypeₗᵢ L

theorem proj (Q : Submodule ℝ E) (L : Submodule ℝ Q) :
    (up Q L).starProjection = liftOp Q.subtypeₗᵢ L.starProjection :=
  (lift_projection ..).symm

theorem sum (Q : Submodule ℝ E) (L : Submodule ℝ Q) :
    (up Q L).starProjection+(up Q Lᗮ).starProjection = Q.starProjection := by
  rw [proj,proj]
  ext v
  rw [add_apply,lift_apply,lift_apply,←map_add,
    Submodule.starProjection_add_starProjection_orthogonal,Rotations.down]
  change Q.subtypeL (ContinuousLinearMap.adjoint Q.subtypeL v) = _
  rw [Submodule.adjoint_subtypeL]
  rfl

theorem rotation (h : Sized c) (w : Stays U Q.starProjection X (shadow c)) :
    ∃ V : Γ → Rot Q, ∀ g ∈ X,
      Shadows Q.subtypeₗᵢ (U g) (V g) (AffineTracking.close (W c)) := by
  have r : shadow c < 1 := inv_lt_one_of_one_lt₀
    (one_lt_pow₀ (by linarith only [SteeringScale.large h]) (by decide))
  have t (g : Γ) : ∃ Y : Rot Q, g ∈ X →
      Shadows Q.subtypeₗᵢ (U g) Y (AffineTracking.close (W c)) := by
    by_cases v : g ∈ X
    · obtain ⟨Y,y⟩ := CompressedTests.correct (w g v) r
      exact ⟨Y,fun _ x => (y x).trans
        (mul_le_mul_of_nonneg_right (SteeringScale.screen h) (norm_nonneg _))⟩
    exact ⟨1,fun e => (v e).elim⟩
  exact Classical.axiomOfChoice t
end Growth.SteeringView
end
@[expose] public noncomputable section
namespace Growth.SteeringView
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
structure View (c : Window) (X : Finset Γ) (U : Γ →* Rot E)
    (u : Γ → E) (Q : Submodule ℝ E) (V : Γ → Rot Q) (L : Submodule ℝ Q) : Prop where
  tracks : Input X U u Q.subtypeₗᵢ V (W c) (K c)
  spaces : Stays U Q.starProjection X (shadow c)
  active : Active X U u Q.subtypeₗᵢ V (W c) L

theorem make (s : Source c S D L R σ U)
    (a : Alphabet X) (u : Centered X U u₀ f₀ (K c) (W c))
    (w : Stays U Q.starProjection X (shadow c)) :
    ∃ V : Γ → Rot Q, ∃ L : Submodule ℝ Q, View c X U u₀ Q V L := by
  have h := s.sized
  obtain ⟨V,v⟩ := rotation h w
  have d := (Nat.cast_le (α:=ℝ) |>.mpr (Submodule.finrank_le Q)).trans
    ((FixedBuffer.scales s.ground).dim.trans (hi h))
  have j : Input X U u₀ Q.subtypeₗᵢ V (W c) (K c) :=
    ⟨a,v,SteeringScale.large h,ko c,d,(SteeringScale.first c).trans (hi h),u.bound,u.law⟩
  obtain ⟨L,t⟩ := j.active u
  exact ⟨V,L,j,w,t⟩

theorem View.high (v : View c X U u₀ Q V L₀) :
    Stays U (up Q L₀).starProjection X ((W c^440)⁻¹) := by
  rw [proj]
  exact v.active.comm

theorem View.low (v : View c X U u₀ Q V L₀) (s : Sized c) :
    Stays U (up Q L₀ᗮ).starProjection X (idle c) := by
  intro g m
  rw [show (up Q L₀ᗮ).starProjection =
      Q.starProjection + -(up Q L₀).starProjection by rw [←sum Q L₀];abel]
  exact (commError_add (v.spaces g m) ((commError_neg _ _).le.trans
    (v.high g m))).trans (SteeringScale.add s)

theorem View.see (v : View c X U u₀ Q V L₀) (g : Γ) (m : g ∈ X) :
    ‖Q.starProjection (u₀ g)‖ ≤ ‖(up Q L₀).starProjection (u₀ g)‖ + (W c^44)⁻¹ := by
  have y := v.active.move g m
  rw [←sum Q L₀,add_apply]
  exact (norm_add_le ..).trans (add_le_add le_rfl (by rw [proj];exact y))
end Growth.SteeringView
end

/- Growth project. Steering, splitting or seeing one piece through a small projection.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SteeringChoice
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
def Finish (c : Window) (X : Finset Γ) (U : Γ →* Rot E) (b : Γ → E) :=
  ∃ (Q : Submodule ℝ E) (V : Γ → Rot Q) (L : Submodule ℝ Q), View c X U b Q V L ∧
    big c < finrank ℝ Q ∧ (finrank ℝ Lᗮ:ℝ) ≤ MarkedTrial.small c

def Divides (c : Window) (X : Finset Γ) (U : Γ →* Rot E) (D : Submodule ℝ E) :=
  ∃ P ≤ D, big c < finrank ℝ P ∧ (finrank ℝ P:ℝ)+big c < finrank ℝ D ∧
    Stays U P.starProjection X (loose c)

def Seen (c : Window) (X Y : Finset Γ) (U : Γ →* Rot E) (b : Γ → E)
    (J D : Submodule ℝ E) (n : ℕ) :=
  ∃ P : Submodule ℝ E, CocycleDrop.Checked U Y P (MarkedTrial.small c)
    (Prescription.angle c n) (quiet c) ∧
    ∀ g ∈ X, ‖Jᗮ.starProjection (D.starProjection (Jᗮ.starProjection (b g)))‖ ≤
      ‖P.starProjection (b g)‖ + (M c^5)⁻¹

theorem middle (s : Source c S D L R σ U) (u : Augment c R σ U x₀ T H J)
    (r : c.z ≤ n) (v : n ≤ c.z^2)
    (p : P ≤ Jᗮ) (q : Stays U P.starProjection ((ball R x₀ (2*T))^n) (loose c)) :
    big c < finrank ℝ P ∨ (finrank ℝ P:ℝ) ≤ MarkedTrial.small c := by
  have a := s.ground.first
  have h := s.sized
  have t : 2*MarkedLayer.stop c ≤ quiet c := by
    have y := c.pos
    rw [MarkedLayer.stop,Prescription.quiet,mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right (by linarith only [c.cast] : 2 ≤ (c.z:ℝ))
      (by positivity))
    rw [←pow_succ']
    exact c.mono (by decide)
  have d := complement (comm u.ready.fixes)
  have f : Stays U Hᗮ.starProjection (ball R x₀ (2*T)) (per (A c^2) n) :=
    fun _ m => (d _ (FrameIteration.enlarge a (by omega : 2*T ≤ 4*T) m)).trans
      ((mul_le_mul_of_nonneg_left t (by norm_num)).trans (light_cost h v r))
  obtain ⟨Q,b,e,x,y⟩ := WordSmoothing.smooth (scales s.ground) (letters a)
    (c.zp.trans_le r) q f (overlap p u.loss)
  by_cases j : (finrank ℝ P:ℝ) > big c
  · exact .inl j
  right
  by_contra! k
  exact u.ready.avoids Q b ⟨by rw [e];exact k.le,by rw [e];exact le_of_not_gt j,
    QuietBrackets.Stays.up y (payment h r).2⟩
end Growth.SteeringChoice
end
@[expose] public noncomputable section
namespace Growth.SteeringChoice
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
theorem cost (s : Source c S D L R σ U) :
    (M c^10)⁻¹ * M c + (W c^44)⁻¹ + (finrank ℝ E*firstCut c)*M c ≤ (M c^5)⁻¹ := by
  have h := s.sized
  have p := mp c
  have w := wp c
  have e := hi h
  have t := (scales s.ground).dim
  have i : (M c^10)⁻¹ * M c ≤ (M c^9)⁻¹ := by
    rw [mul_comm]
    simpa only [pow_one] using FrameSupply.tail (mo c) (by decide : 1+9 ≤ 10)
  have r : (W c^44)⁻¹ ≤ (M c^9)⁻¹ :=
    inv_anti₀ (by positivity) ((pow_le_pow_left₀ p.le e _).trans (pow_le_pow_right₀
      (wo h) (by decide)))
  have b : finrank ℝ E*firstCut c*M c ≤ (M c^9)⁻¹ := by
    apply le_trans (b:=M c*(M c^20)⁻¹*M c)
    · unfold firstCut
      gcongr
    rw [mul_right_comm,←pow_two]
    exact FrameSupply.tail (mo c) (by decide)
  have a : 3*(M c^9)⁻¹ ≤ (M c^5)⁻¹ := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [Prescription.tall c] : 3 ≤ M c) (by positivity))
    simpa only [pow_one] using FrameSupply.tail (mo c) (by decide : 1+5 ≤ 9)
  linarith only [a,b,i,r]

theorem see (s : Source c S D L R σ U)
    (e : BottomTrace.Cut (residual J D₀) (firstCut c) Q b₀)
    (v : View c X U u₀ Q V L₀)
    (p : ‖P.starProjection-(up Q L₀).starProjection‖ ≤ (M c^10)⁻¹)
    (y : Γ) (m : y ∈ X) :
    ‖Jᗮ.starProjection (D₀.starProjection (Jᗮ.starProjection (u₀ y)))‖ ≤
      ‖P.starProjection (u₀ y)‖+(M c^5)⁻¹ := by
  have r := wp c
  have q := mp c
  have j : ‖u₀ y‖ ≤ M c :=
    (v.tracks.small y m).trans ((pow_le_pow_right₀ (ko c) (by decide : 3 ≤ 10)).trans (cube c))
  rw [norm_sub_rev] at p
  have z := ((up Q L₀).starProjection-P.starProjection).le_of_opNorm_le p (u₀ y)
  rw [sub_apply] at z
  have f := (norm_le_norm_sub_add ((up Q L₀).starProjection (u₀ y)) (P.starProjection (u₀ y)))
  have a := mul_le_mul_of_nonneg_left j (show 0 ≤ (M c^10)⁻¹ by positivity)
  have b := mul_le_mul_of_nonneg_left j (show 0 ≤ finrank ℝ E*firstCut c by unfold firstCut;positivity)
  apply (MoveRank.decompose e (u₀ y)).trans
  linarith only [cost s,z,f,a,b,v.see y m]
end Growth.SteeringChoice
end
@[expose] public noncomputable section
namespace Growth.SteeringChoice
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
theorem choose (s : Source c S D L R σ U)
    (u : Augment c R σ U x₀ T H J) (r : c.z ≤ n) (v : n ≤ c.z^2)
    (l : Alphabet X) (a : Centered X U u₀ f₀ (K c) (W c))
    (b : (ball R x₀ (2*T))^n ⊆ X)
    (j : Stays U J.starProjection X (tiny c))
    (d : Stays U D₀.starProjection X (tiny c)) :
    Finish c X U u₀ ∨ Divides c X U D₀ ∨ Seen c X (ball R x₀ (2*T)) U u₀ J D₀ n := by
  have h := s.sized
  have y := wp c
  obtain ⟨Q,B,z,q⟩ := residual_cut J D₀
    (by unfold firstCut;positivity : 0 < firstCut c)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (wo h)))
  obtain ⟨V,L₀,t⟩ := make s l a (MoveRank.conj z j d (primary s))
  have k : (W c^440)⁻¹ ≤ loose c :=
    (inv_anti₀ (pow_pos y 202) (pow_le_pow_right₀ (wo h) (by decide))).trans
      (SteeringScale.below h)
  have m : Stays U (up Q L₀).starProjection ((ball R x₀ (2*T))^n) (loose c) :=
    fun _ e => (t.high _ (b e)).trans k
  rcases FixedBuffer.improve s u r v ((SteeringView.sub Q L₀).trans q) m with g|⟨P,p,e⟩
  · rw [SteeringView.rank] at g
    have i : Stays U (up Q L₀ᗮ).starProjection ((ball R x₀ (2*T))^n) (loose c) :=
      fun _ e => (t.low h _ (b e)).trans (rest h)
    have f := middle s u r v ((SteeringView.sub Q L₀ᗮ).trans q) i
    rw [SteeringView.rank] at f
    rcases f with f|f
    · obtain ⟨P,o,x,b₀⟩ := MoveRank.project z q (SteeringView.sub Q L₀) (SteeringScale.gap s).2
        (by unfold secondCut;positivity : 0 < secondCut c) (inv_le_one_of_one_le₀ (one_le_pow₀ (wo h)))
        (by positivity) (SteeringScale.gap s).1 d t.high
      rw [SteeringView.rank] at x
      refine .inr (.inl ⟨P,o,by rw [x];exact g,?_,QuietBrackets.Stays.up b₀
        (SteeringScale.next s)⟩)
      rw [x]
      have j₀ : (finrank ℝ L₀:ℝ)+finrank ℝ L₀ᗮ = finrank ℝ Q := by
        exact_mod_cast L₀.finrank_add_finrank_orthogonal
      have k₀ := MoveRank.rank z q (by unfold firstCut;positivity)
      linarith only [f,j₀,Nat.cast_le (α:=ℝ) |>.mpr k₀]
    exact .inl ⟨Q,V,L₀,t,lt_of_lt_of_le g (Nat.cast_le.mpr (Submodule.finrank_le L₀)),f⟩
  exact .inr (.inr ⟨P,e,see s z t p⟩)
end Growth.SteeringChoice
end

/- Growth project. Keeping the partition through smaller alphabets and split steps.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.PieceList
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
def total (ps : List (Submodule ℝ E)) :=
  (ps.map (fun P => P.starProjection)).sum

def ranks (ps : List (Submodule ℝ E)) := (ps.map (fun P : Submodule ℝ E => finrank ℝ P)).sum

def Close (c : Window) (U : Γ →* Rot E) (X : Finset Γ) (n : ℕ) (P : Submodule ℝ E) :=
  Stays U P.starProjection X (per (Λ c) n)

structure Parts (c : Window) (U : Γ →* Rot E) (C X : Finset Γ)
    (k n i : ℕ) (ps : List (Submodule ℝ E)) : Prop where
  length : ps.length = i+1
  rank : ranks ps = finrank ℝ E
  mass : total ps = 1
  large : ∀ P ∈ ps, big c < finrank ℝ P
  first : ∀ P ∈ ps, Close c U C k P
  second : ∀ P ∈ ps, Close c U X n P

def splits (c : Window) := poly c 21100

omit [FiniteDimensional ℝ E] in
theorem count (ps : List (Submodule ℝ E)) (v : ∀ P ∈ ps, big c < finrank ℝ P) :
    (ps.length:ℝ)*big c ≤ ranks ps := by
  induction ps with
  | nil => simp [ranks]
  | cons P ps ih =>
    have l := ih fun Q q => v Q (List.mem_cons_of_mem _ q)
    have m := v P List.mem_cons_self
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    rw [show ranks (P::ps) = finrank ℝ P+ranks ps by simp [ranks],Nat.cast_add]
    exact add_le_add m.le l

theorem Parts.cap (s : Source c S D L R σ U)
    (p : Parts c U C X k n i ps) : i+1 < splits c := by
  have t := count ps p.large
  rw [p.length,p.rank] at t
  by_contra! e
  have l := mul_le_mul_of_nonneg_right ((low c 21100).trans (Nat.cast_le.mpr e))
    (scale_pos c.t 2980000).le
  rw [←scale_add] at l
  exact (FrameBank.gap s.sized (by norm_num : (3000001:ℝ)+1 ≤ 21100+2980000)).not_ge
    (l.trans (t.trans s.ground.dim))

theorem Parts.size (p : Parts c U C X k n i ps) : (ps.length:ℝ) ≤ finrank ℝ E := by
  have t := count ps p.large
  rw [p.rank] at t
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_scale (NumericalWindow.positive c.time).le (by norm_num))).trans t

theorem start (s : Source c S D L R σ U) (C X : Finset Γ) (k n : ℕ) :
    Parts c U C X k n 0 [⊤] := by
  have y := Λpos c
  have t (F : Finset Γ) (l : ℕ) : Close c U F l ⊤ := by
    intro x _
    simp only [Submodule.starProjection_top,show ContinuousLinearMap.id ℝ E = 1 from rfl,
      commError,one_mul,mul_one,sub_self,norm_zero]
    unfold per
    positivity
  refine ⟨rfl,by simp [ranks,finrank_top],by simp [total,Submodule.starProjection_top];rfl,?_,by simpa using t C k,by simpa using t X n⟩
  simp only [List.mem_singleton,forall_eq,finrank_top]
  exact lt_of_le_of_lt (scale_mono (NumericalWindow.positive c.time).le
    (by norm_num : (2980000:ℝ) ≤ 2999900)) (FrameBank.large s.ground)
end Growth.PieceList
end
@[expose] public noncomputable section
namespace Growth.PieceList
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
theorem paid (c : Window) (e : n' ≤ n) (p : 0 < n') :
    per (Λ c) n ≤ per (Λ c) n' := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact Nat.cast_le.mpr e

theorem Close.weaken (d : Close c U X n P) (y : Y ⊆ X) (e : n' ≤ n) (p : 0 < n') :
    Close c U Y n' P := fun _ m => (d _ (y m)).trans (paid c e p)

theorem Close.pass (d : Close c U X n P) (a : Alphabet X)
    (y : Y ⊆ X^j) (e : j*n' ≤ n) (p : 0 < n') (u : 0 < n) :
    Close c U Y n' P := by
  intro x m
  apply CornerBounds.Stays.letters d a _ (y m) le_rfl
  rw [per,per,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm,mul_comm _ ((Λ c:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast e) (by positivity)

theorem Close.range (d : Close c U X n P) (a : Alphabet X) (u : 0 < n) :
    Stays U P.starProjection (X^n) (tiny c) := by
  intro x m
  apply CornerBounds.Stays.letters d a _ m le_rfl
  rw [per,SteeringScale.tiny,←mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

theorem Parts.both (p : Parts c U C X k n i ps) (a : Alphabet X) (l : Alphabet C)
    (u : 0 < n) (v : 0 < k) (e : P ∈ ps) :
    Stays U P.starProjection (X^n ∪ C^k) (tiny c) := by
  intro g h
  exact (Finset.mem_union.mp h).elim ((p.second P e).range a u g) ((p.first P e).range l v g)

theorem Parts.advance (p : Parts c U C X k n i ps)
    (a : Alphabet X) (b : Y ⊆ X^j) (e : j*n' ≤ n) (q : 0 < n') (u : 0 < n) :
    Parts c U C Y k n' i ps :=
  { p with second := fun D m => (p.second D m).pass a b e q u }

theorem Parts.restrict (p : Parts c U C X k n i ps) (b : C₀ ⊆ C) :
    Parts c U C₀ X k n i ps :=
  { p with first := fun D m g h => p.first D m g (b h) }
end Growth.PieceList
end
@[expose] public noncomputable section
namespace Growth.PieceList
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
theorem sum_bound (ps : List (Submodule ℝ E)) (J : Submodule ℝ E) (v : E)
    (f : ∀ P ∈ ps, ‖J.starProjection (P.starProjection (J.starProjection v))‖ ≤ δ) :
    ‖J.starProjection (total ps (J.starProjection v))‖ ≤ ps.length*δ := by
  induction ps with
  | nil => simp [total]
  | cons P ps ih =>
    rw [show total (P::ps) = P.starProjection+total ps by simp [total],
      add_apply,map_add,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*δ)]
    exact (norm_add_le ..).trans (add_le_add (f _ List.mem_cons_self)
      (ih fun _ m => f _ (List.mem_cons_of_mem _ m)))

theorem Parts.sum (p : Parts c U C X k n i ps) (J : Submodule ℝ E) (v : E)
    (f : ∀ P ∈ ps, ‖J.starProjection (P.starProjection (J.starProjection v))‖ ≤ δ) :
    ‖J.starProjection v‖ ≤ ps.length*δ := by
  have h := sum_bound ps J v f
  rw [p.mass] at h
  change ‖J.starProjection (J.starProjection v)‖ ≤ _ at h
  rwa [Submodule.starProjection_eq_self_iff.mpr (J.starProjection_apply_mem v)] at h

theorem powers (p : Parts c U C X k n i ps) (m : D₀ ∈ ps) (u : P ≤ D₀) :
    ∃ qs : List (Submodule ℝ E), qs.length = i+2 ∧ total qs = 1 ∧
      ranks qs = finrank ℝ E ∧ ∀ Q ∈ qs, Q = P ∨ Q = Pᗮ ⊓ D₀ ∨ Q ∈ ps := by
  obtain ⟨a,b,e⟩ := List.append_of_mem m
  have f := p.length
  have g := p.mass
  have t := p.rank
  rw [e] at f g t
  refine ⟨a ++ P::(Pᗮ ⊓ D₀)::b,?_,?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons] at f ⊢
    omega
  · simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at g ⊢
    rwa [←add_assoc P.starProjection,SplittingTimes.together u]
  · have z := Submodule.finrank_add_inf_finrank_orthogonal u
    simp only [ranks,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at t ⊢
    rwa [←add_assoc (finrank ℝ P),z]
  intro Q q
  rw [e]
  simp only [List.mem_append,List.mem_cons] at q ⊢
  tauto
end Growth.PieceList
end

/- Growth project. A split, a drop, or a large active motion.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SteeringStep
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
open PieceList
theorem reciprocal (c : Window) (n : ℕ) : per (Λ c) n ≤ per (A c^2) n := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Λcast]
  exact inv_anti₀ (pow_pos (ap c) _) (pow_le_pow_right₀ (ao c) (by decide))

theorem shrink (u : Λ c*n' ≤ n) : n' ≤ n :=
  (Nat.le_mul_of_pos_left n' (Λpos c)).trans u

theorem allowance (c : Window) (x : 0 < n') (u : Λ c*n' ≤ n) :
    per (Λ c) n + per (A c) n ≤ per (Λ c) n' := by
  have d := Λpos c
  have := Nat.cast_pos (α:=ℝ) |>.mpr x
  have := Nat.cast_pos (α:=ℝ) |>.mpr d
  have l : 2 ≤ A c := by linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 976000)]
  have f : 2 ≤ (Λ c:ℝ) := by
    rw [Λcast]
    exact l.trans (le_self_pow₀ (ao c) (by decide))
  have e : ((Λ c:ℝ))⁻¹ + (A c)⁻¹ ≤ 1 := by
    linarith only [inv_anti₀ (by norm_num : (0:ℝ) < 2) l,inv_anti₀ (by norm_num : (0:ℝ) < 2) f]
  rw [per,per,per,←add_div,div_eq_mul_inv _ (n':ℝ),←mul_inv]
  apply le_trans (div_le_div_of_nonneg_right e (Nat.cast_nonneg _))
  rw [one_div]
  exact inv_anti₀ (by positivity) (by exact_mod_cast u)
end Growth.SteeringStep
end
@[expose] public noncomputable section
namespace Growth.SteeringStep
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
open PieceList
theorem receive (j : P ≤ D₀) (a : Close c U X n D₀)
    (e : Stays U P.starProjection Y (per (A c) n)) (b : Y ⊆ X)
    (x : 0 < n') (u : Λ c*n' ≤ n) (g : Q = P ∨ Q = Pᗮ ⊓ D₀) :
    Close c U Y n' Q := by
  intro z m
  apply le_trans _ (allowance c x u)
  rcases g with rfl|rfl
  · exact (e z m).trans (le_add_of_nonneg_left (by unfold per;positivity))
  have y := SplittingTimes.together j
  rw [show (Pᗮ ⊓ D₀ : Submodule ℝ E).starProjection =
      D₀.starProjection + -P.starProjection by rw [←y];abel]
  exact commError_add (a z (b m)) ((commError_neg _ _).le.trans (e z m))

theorem grow (s : Source c S D L R σ U)
    (p : Parts c U C X k n i ps) (m : D₀ ∈ ps) (d : Divides c (X^n ∪ C^k) U D₀)
    (a : Alphabet C) (b : Alphabet X) (e : Alphabet Y) (h : Y ⊆ X)
    (t : WordIntegral.Carries C X Y k)
    (x : 0 < n') (u : Λ c*n' ≤ n) (y : 0 < k') (v : Λ c*k' ≤ k) :
    ∃ qs, Parts c U C Y k' n' (i+1) qs := by
  obtain ⟨P,z,l,r,w⟩ := d
  obtain ⟨H,j,o,f,g⟩ := WordSmoothing.split (scales s.ground) a b e t
    (y.trans_le (shrink v)) (x.trans_le (shrink u))
    (fun _ m => w _ (mem_union_right _ m)) (fun _ m => w _ (mem_union_left _ m))
    (fun _ q => (p.first D₀ m _ q).trans (reciprocal ..))
    (fun _ q => (p.second D₀ m _ (h q)).trans (reciprocal ..)) z
  obtain ⟨qs,r₀,r₁,r₂,r₃⟩ := powers p m j
  refine ⟨qs,r₀,r₂,r₁,?_,?_,?_⟩
  · intro Q t
    rcases r₃ Q t with rfl|rfl|l₀
    · rw [o];exact l
    · have k := Submodule.finrank_add_inf_finrank_orthogonal j
      rw [o] at k
      rw [←k,Nat.cast_add] at r
      exact lt_of_add_lt_add_left r
    exact p.large Q l₀
  · intro Q t
    rcases or_assoc.mpr (r₃ Q t) with g|l₀
    · exact receive j (p.first D₀ m) f (fun _ => id) y v g
    exact (p.first _ l₀).weaken (fun _ => id) (shrink v) y
  intro Q t
  rcases or_assoc.mpr (r₃ Q t) with b|l₀
  · exact receive j (p.second D₀ m) g h x u b
  exact (p.second _ l₀).weaken h (shrink u) x
end Growth.SteeringStep
end
@[expose] public noncomputable section
namespace Growth.SteeringStep
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
open PieceList
theorem pay (s : Source c S D L R σ U) (p : Parts c U C X k n i ps) (e : 0 ≤ δ) :
    δ + ps.length*(δ+(M c^5)⁻¹) ≤ M c*δ + (M c^2)⁻¹*1 := by
  have t := p.size
  have v := (SteeringScale.bound s).trans (SteeringScale.first c)
  have f : 1 + (ps.length:ℝ) ≤ M c := by
    linarith only [t,v,sq_nonneg (finrank ℝ E:ℝ),Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)]
  have g := mp c
  have a : (ps.length:ℝ)*(M c^5)⁻¹ ≤ (M c^2)⁻¹ := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [f] : (ps.length:ℝ) ≤ M c) (by positivity))
    simpa only [pow_one] using FrameSupply.tail (mo c) (by decide : 1+2 ≤ 5)
  linarith only [mul_le_mul_of_nonneg_right f e,a]

omit [Nonempty I] in
theorem captured (s : Source c S D L R σ U) (p : Parts c U C X k n i ps)
    (u : Augment c R σ U x₀ T H J) (r : 2*T ≤ j) (v : j ≤ 3*T)
    (h : X = ball R x₀ j)
    (a : Centered (X^n ∪ C^k) U u₀ f₀ (K c) (W c))
    (d : ∀ D₀ ∈ ps, Seen c (X^n ∪ C^k) (ball R x₀ (2*T)) U u₀ J D₀ n) :
    Capture c (ball R x₀ (2*T)) U u₀ n 1 := by
  have f : (ball R x₀ (2*T))^n ⊆ X^n ∪ C^k := by
    rw [h]
    exact fun _ m => mem_union_left _ (pow_subset_pow_left
      (FrameIteration.enlarge s.ground.first r) m)
  refine ⟨fun g m => ?_,?_⟩
  · rw [mul_one]
    exact (a.bound g (f m)).trans
      ((pow_le_pow_right₀ (ko c) (by decide : 3 ≤ 10)).trans (cube c))
  intro g m t l b
  have y := b J (.inl (fun _ e => u.fixes _
    (FrameIteration.enlarge s.ground.first (r.trans v) e)))
  have q : ‖Jᗮ.starProjection (u₀ g)‖ ≤ ps.length*(t+(M c^5)⁻¹) := by
    apply p.sum
    intro D₀ e
    obtain ⟨Q,i,w⟩ := d D₀ e
    exact (w g (f m)).trans (add_le_add (b Q i) le_rfl)
  apply le_trans _ (pay s p l)
  rw [←Submodule.starProjection_add_starProjection_orthogonal (K:=J) (u₀ g)]
  exact (norm_add_le ..).trans (add_le_add y q)
end Growth.SteeringStep
end
@[expose] public noncomputable section
namespace Growth.SteeringStep
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
open PieceList
theorem joint (x : Alphabet X) (y : Alphabet Y) : Alphabet (X ∪ Y) := by
  refine ⟨mem_union_left _ x.unit,fun g h => ?_⟩
  rcases mem_union.mp h with w|w
  · exact mem_union_left _ (x.inv _ w)
  exact mem_union_right _ (y.inv _ w)

theorem conjugate (l : Alphabet R) (f : C ⊆ R^2) (e : 2*k+w ≤ j) :
    WordIntegral.Carries C (ball R x₀ j) (ball R x₀ w) k := by
  intro g m y b
  have a := pow_subset_pow_left f m
  rw [←pow_mul] at a
  have u := shifted l ((l.power _).inv _ a) e b
  rwa [inv_inv] at u

theorem action (s : Source c S D L R σ U) (p : Parts c U C (ball R x₀ j) k n i ps)
    (u : Augment c R σ U x₀ T H J) (r : 2*T ≤ j) (v : j ≤ 3*T)
    (l : c.z ≤ n) (g : n ≤ c.z^2) (a : Alphabet C) (f : C ⊆ R^2)
    (h : 2*k+w ≤ j) (x : 0 < n') (t : Λ c*n' ≤ n) (y : 0 < k') (e : Λ c*k' ≤ k)
    (b : Centered ((ball R x₀ j)^n ∪ C^k) U u₀ f₀ (K c) (W c))
    (z : Stays U J.starProjection ((ball R x₀ j)^n ∪ C^k) (tiny c)) :
    Finish c ((ball R x₀ j)^n ∪ C^k) U u₀ ∨
    (∃ qs, Parts c U C (ball R x₀ w) k' n' (i+1) qs) ∨
    Capture c (ball R x₀ (2*T)) U u₀ n 1 := by
  have m := s.ground.first
  have d : Alphabet (ball R x₀ j) := letters m
  have q := joint (d.power n) (a.power k)
  by_cases j₀ : Finish c ((ball R x₀ j)^n ∪ C^k) U u₀
  · exact .inl j₀
  by_cases i₀ : ∃ qs, Parts c U C (ball R x₀ w) k' n' (i+1) qs
  · exact .inr (.inl i₀)
  refine .inr (.inr (captured s p u r v rfl b ?_))
  intro D₀ h₀
  rcases SteeringChoice.choose s u l g q b
    (fun _ m₀ => mem_union_left _ (pow_subset_pow_left (FrameIteration.enlarge m r) m₀))
    z (p.both d a (c.zp.trans_le l) (y.trans_le (shrink e)) h₀) with o|o|o
  · exact (j₀ o).elim
  · exact (i₀ (grow s p h₀ o a d (letters m) (FrameIteration.enlarge m (by omega))
      (conjugate m f h) x t y e)).elim
  exact o
end Growth.SteeringStep
end

/- Growth project. Translating the center before lowering the displacement.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.NewCenter
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
open PieceList
open SteeringStep
variable {v₀ v₁ : E} {B : ℝ}
def adjust (U : Γ →* Rot E) (b : Γ → E) (v : E) (B : ℝ) (g : Γ) : E :=
  B⁻¹ • atPoint U b v g

def Bounded (U : Γ →* Rot E) (b : Γ → E) (v : E) (X : Finset Γ) (B : ℝ) :=
  ∀ g ∈ X, ‖atPoint U b v g‖ ≤ B

omit [FiniteDimensional ℝ E] in
theorem law (p : Cocycle U u₀) (v₀ : E) (B : ℝ) :
    Cocycle U (adjust U u₀ v₀ B) := by
  intro i j
  rw [adjust,p.at_center v₀ i j,smul_add,adjust,adjust,map_smul]

omit [FiniteDimensional ℝ E] in
theorem size (p : 0 < B) (g : Γ) :
    ‖adjust U u₀ v₀ B g‖ = B⁻¹ * ‖atPoint U u₀ v₀ g‖ := by
  rw [adjust,norm_smul,Real.norm_of_nonneg (by positivity)]

omit [FiniteDimensional ℝ E] in
theorem shift (p : 0 < B) (y : E) :
    adjust U u₀ (v₀+B • y) B = atPoint U (adjust U u₀ v₀ B) y := by
  funext g
  unfold adjust atPoint
  simp only [map_add,map_smul,smul_add,smul_sub,inv_smul_smul₀ p.ne']
  abel

omit [FiniteDimensional ℝ E] in
theorem Bounded.sub (p : Bounded U u₀ v₀ X B) (u : Y ⊆ X) :
    Bounded U u₀ v₀ Y B :=
  fun _ m => p _ (u m)

omit [FiniteDimensional ℝ E] in
theorem Bounded.union (p : Bounded U u₀ v₀ X B) (q : Bounded U u₀ v₀ Y B) :
    Bounded U u₀ v₀ (X ∪ Y) B :=
  fun _ m => (mem_union.mp m).elim (p _) (q _)
end Growth.NewCenter
end
@[expose] public noncomputable section
namespace Growth.NewCenter
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
open PieceList
open SteeringStep
variable {v₀ v₁ : E} {B : ℝ}
theorem move (s : Source c S D L R σ U) (p : Cocycle U u₀) (a : Alphabet X)
    (h : 0 < B) (d : Bounded U u₀ v₀ X B) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (f : I → Γ) (v : E),
      ‖v-v₀‖ ≤ B*W c^30020 ∧ Centered X U (adjust U u₀ v B) f (K c) (W c) := by
  obtain ⟨I,i,e,f,y,n,w⟩ := MovingCenter.choose a (law p v₀ B)
    ((SteeringScale.first c).trans (hi s.sized)) (SteeringScale.large s.sized) (ko c)
    (SteeringScale.bound s) (fun g m => by
      rw [size h]
      exact ((inv_mul_le_iff₀ h).mpr (by rw [mul_one];exact d g m) : B⁻¹ * _ ≤ 1).trans (ko c))
  refine ⟨I,i,e,f,v₀+B • y,?_,by rw [shift h];exact w⟩
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg h.le]
  exact mul_le_mul_of_nonneg_left n h.le

def Term (c : Window) (X : Finset Γ) (U : Γ →* Rot E) (b : Γ → E) (v : E) (B : ℝ) :=
  ∃ w : E, ‖w-v‖ ≤ B*W c^30020 ∧ Finish c X U (adjust U b w B)

theorem lower (s : Source c S D L R σ U) (x : x₀ ∈ R^(c.z^80)) (e : σ x₀ ≠ 1)
    (q : i+moves c.t ≤ T) (r : c.z ≤ n) (t : n ≤ c.z^2) (l : c.p^4+c.p^4*m ≤ n)
    (p : Cocycle U u₀) (h : 0 < B)
    (g : Capture c (ball R x₀ T) U (adjust U u₀ v₀ B) n 1) :
    ∃ z ∈ (ball R x₀ (moves c.t))^(c.p^4), σ z ≠ 1 ∧
      Bounded U u₀ v₀ ((ball R z i)^m) ((M c)⁻¹*B) := by
  obtain ⟨z,m₀,e₀,b⟩ := Prescription.drop s x e q r t l (law p v₀ B) zero_le_one g
  refine ⟨z,m₀,e₀,fun y d => ?_⟩
  have u := b y d
  rw [size h,mul_one,inv_mul_le_iff₀ h,mul_comm B] at u
  exact u
end Growth.NewCenter
end

/- Growth project. The rescaled split and descent alternatives.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BufferedMove
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
open PieceList
open SteeringStep
variable {v₀ v₁ : E} {B : ℝ}
open NewCenter
theorem many (h : Sized c) (g : n ≤ c.z^2) :
    (n:ℝ)*(2*quiet c) ≤ tiny c := by
  have z := c.pos
  have u : 1 ≤ (c.z:ℝ) := by linarith only [c.cast]
  have v : 2 ≤ (c.z:ℝ) := by linarith only [c.cast]
  have t : (n:ℝ) ≤ (c.z:ℝ)^2 := by exact_mod_cast g
  have w : (Λ c:ℝ) ≤ (c.z:ℝ) := Nat.cast_le.mpr ((Λbound c).trans
    (FrameScales.below h (by norm_num)))
  have l : 0 < (Λ c:ℝ) := Nat.cast_pos.mpr (Λpos c)
  rw [Prescription.quiet,SteeringScale.tiny,←mul_assoc,mul_inv_le_iff₀ (by positivity),le_inv_mul_iff₀ l]
  exact (mul_le_mul w (mul_le_mul t v (by norm_num) (by positivity)) (by positivity) z.le).trans
    (by rw [show (c.z:ℝ)*((c.z:ℝ)^2*c.z) = (c.z:ℝ)^4 by ring]
        exact pow_le_pow_right₀ u (by decide))

theorem stock (c : Window) (b : k ≤ fast c 999000) :
    ((2*k:ℕ):ℝ)*light c ≤ tiny c := by
  have t : (k:ℝ) ≤ f c 999000 := Nat.cast_le.mpr b
  have w : (Λ c:ℝ) ≤ f c 999000 := Nat.cast_le.mpr ((Λbound c).trans
    (WordScales.order c.time (by norm_num)))
  have y : 2 ≤ f c 999000 := by
    linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 999000)]
  have v := fp c 999000
  have l : 0 < (Λ c:ℝ) := Nat.cast_pos.mpr (Λpos c)
  rw [FixedBuffer.light,SteeringScale.tiny,Nat.cast_mul,Nat.cast_ofNat,mul_inv_le_iff₀ (fp ..),le_inv_mul_iff₀ l]
  exact (mul_le_mul w (mul_le_mul y t (by positivity) v.le) (by positivity) v.le).trans
    (by rw [←pow_two,←pow_succ']; exact fixed c (by norm_num) (by norm_num) _ (by decide))

theorem both (s : Source c S D L R σ U) (u : Augment c R σ U x₀ T H J)
    (v : j ≤ 3*T) (g : n ≤ c.z^2) (b : k ≤ fast c 999000) (f : C ⊆ R^2) :
    Stays U J.starProjection ((ball R x₀ j)^n ∪ C^k) (tiny c) := by
  intro x m
  have a := s.ground.first
  rcases mem_union.mp m with m|m
  · exact (FixedBuffer.comm u.fixes).letters (letters a) (many s.sized g)
      (pow_subset_pow_left (FrameIteration.enlarge a v) m) le_rfl
  have q := pow_subset_pow_left f m
  rw [←pow_mul] at q
  exact u.moves.letters a (stock c b) q le_rfl
end Growth.BufferedMove
end
@[expose] public noncomputable section
namespace Growth.BufferedMove
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 4100
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
open FrameScales hiding W
open MarkedTrial MarkedLayer CornerBounds QuietBrackets FrameSpace
open Prescription WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction
open BGT.Gap.Power.Rotations.Sketch hiding turn
open FixedBuffer
variable {τ γ ρ ξ : ℝ} {d : ℕ}
open SteeringScale MovingCenter AffineTracking
variable {I : Type} [Fintype I] [Nonempty I] {u₀ : Γ → E} {f₀ : I → Γ}
  {Z R₀ : Submodule ℝ E} {V : Γ → Rot Q} {L₀ : Submodule ℝ Q}
open SteeringView AveragedLine
variable {D₀ B₀ : Submodule ℝ E} {b₀ : E →L[ℝ] E}
open SteeringChoice
variable {C C₀ : Finset Γ} {ps qs : List (Submodule ℝ E)} {k' n' : ℕ}
open PieceList
open SteeringStep
variable {v₀ v₁ : E} {B : ℝ}
open NewCenter
theorem step {l₀ : ℕ} (s : Source c S D L R σ U) (p : Parts c U C (ball R x₀ j) k n i ps)
    (u : Augment c R σ U x₀ T H J) (r : 2*T ≤ j) (v : j ≤ 3*T)
    (l : c.z ≤ n) (g : n ≤ c.z^2) (a : Alphabet C) (f : C ⊆ R^2)
    (b : k ≤ fast c 999000) (h : 2*k+w ≤ j)
    (x : 0 < n') (t : Λ c*n' ≤ n) (y : 0 < k') (e : Λ c*k' ≤ k)
    (d : Bounded U u₀ v₀ ((ball R x₀ j)^n ∪ C^k) B) (q : Cocycle U u₀)
    (o : 0 < B) (m₀ : l₀+moves c.t ≤ 2*T) (m₁ : c.p^4+c.p^4*m ≤ n) :
    Term c ((ball R x₀ j)^n ∪ C^k) U u₀ v₀ B ∨
    (∃ qs, Parts c U C (ball R x₀ w) k' n' (i+1) qs) ∨
    ∃ z ∈ (ball R x₀ (moves c.t))^(c.p^4), σ z ≠ 1 ∧
      ∃ v₁, ‖v₁-v₀‖ ≤ B*W c^30020 ∧
        Bounded U u₀ v₁ ((ball R z l₀)^m) ((M c)⁻¹*B) := by
  have α : Alphabet (ball R x₀ j) := letters s.ground.first
  obtain ⟨I,i₀,e₀,f₀,v₁,m₂,d₀⟩ := NewCenter.move s q (joint (α.power n) (a.power k)) o d
  rcases SteeringStep.action s p u r v l g a f h x t y e d₀ (both s u v g b f) with j₁|j₁|j₁
  · exact .inl ⟨v₁,m₂,j₁⟩
  · exact .inr (.inl j₁)
  obtain ⟨z,m₃,r₀,d₁⟩ := NewCenter.lower s u.ready.short u.ready.live m₀ l g m₁ q o j₁
  exact .inr (.inr ⟨z,m₃,r₀,v₁,m₂,d₁⟩)
end Growth.BufferedMove
end
