/- Growth project. Word lengths for the success, retry, and splitting counters.
   Apache-2.0. -/
module
public import PowerGap.BeyondSplitting

@[expose] public noncomputable section
namespace Growth.StageSizes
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
abbrev buffer (c : Window) (i : ℕ) := Λ c^(splits c-i)
abbrev sizeN (c : Window) (a b i : ℕ) :=
  c.z * (fast c 936200^(successes c-a)*fast c 994300^(retries c-b)*buffer c i)
abbrev sizeK (c : Window) (i : ℕ) := fast c 998000 * buffer c i
abbrev workN (c : Window) (a b i : ℕ) := sizeN c (a+1) b i * fast c 900000

theorem buffer_bound (h : Sized c) (i : ℕ) : buffer c i ≤ fast c 997110 := by
  have q : ((splits c-i:ℕ):ℝ) ≤ scale c.t 21101 :=
    (Nat.cast_le.mpr (Nat.sub_le ..)).trans (FrameScales.ps h (by norm_num) (by norm_num))
  apply (Nat.pow_le_pow_left (Λbound c) _).trans
  exact_mod_cast run h (by norm_num : (0:ℝ) ≤ 976001) q
    (by norm_num : (976001:ℝ)+21101+1 ≤ 997110)

theorem topK (h : Sized c) (i : ℕ) : sizeK c i ≤ fast c 999000 := by
  apply (Nat.mul_le_mul_left _ ((buffer_bound h i).trans
    (WordScales.order c.time (by norm_num : (997110:ℝ) ≤ 998000)))).trans
  rw [←pow_two]
  exact WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)

theorem topN (h : Sized c) (a b i : ℕ) : sizeN c a b i ≤ c.z^2 := by
  have u := (left_count h (Nat.sub_le (successes c) a)).trans
    (WordScales.order c.time (by norm_num : (983000:ℝ) ≤ 998810))
  have v := right_count h (Nat.sub_le (retries c) b)
  have t := (buffer_bound h i).trans
    (WordScales.order c.time (by norm_num : (997110:ℝ) ≤ 998810))
  rw [sizeN,pow_two]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul (Nat.mul_le_mul u v) t).trans
  rw [←pow_two,←pow_succ]
  exact (WordScales.power c.time (by norm_num) (by norm_num : (998810:ℝ)+1 ≤ 999500)
    _ (by decide)).trans (FrameScales.below h (by norm_num))

theorem floorN (c : Window) (a b i : ℕ) : c.z ≤ sizeN c a b i :=
  Nat.le_mul_of_pos_right _ (Nat.mul_pos
    (Nat.mul_pos (pow_pos (WordScales.pos ..) _) (pow_pos (WordScales.pos ..) _))
    (pow_pos (Λpos c) _))

theorem floorK (c : Window) (i : ℕ) : fast c 998000 ≤ sizeK c i :=
  Nat.le_mul_of_pos_right _ (pow_pos (Λpos c) _)

theorem positiveK (c : Window) (i : ℕ) : 0 < sizeK c i :=
  (WordScales.pos ..).trans_le (floorK c i)
end Growth.StageSizes
end
@[expose] public noncomputable section
namespace Growth.StageSizes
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
theorem lift (c : Window) (a b i : ℕ) : c.z ≤ workN c a b i :=
  (floorN ..).trans (Nat.le_mul_of_pos_right _ (WordScales.pos ..))

theorem from_next (h : Sized c) (a b i : ℕ) :
    c.p^4+c.p^4*sizeN c (a+1) b i ≤ workN c a b i := by
  have p := c.zp.trans_le (floorN c (a+1) b i)
  have u : 2*c.p^4 ≤ fast c 900000 := by
    rw [h.small]
    have t : 2 ≤ fast c 840000 :=
      (by decide : 2 ≤ 1000000000000).trans (WordScales.huge c.time (by norm_num))
    apply (Nat.mul_le_mul_right _ t).trans
    rw [←pow_succ']
    exact WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)
  apply (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ p) _).trans
  rw [←two_mul,←mul_assoc,mul_comm (2*c.p^4)]
  exact Nat.mul_le_mul_left _ u

theorem available (h : Sized c) (u : a₀ < successes c) (b i : ℕ) :
    lengthCost c*workN c a₀ b i ≤ sizeN c a₀ b i := by
  have e : sizeN c a₀ b i = sizeN c (a₀+1) b i*fast c 936200 := by
    unfold sizeN
    rw [show successes c-a₀ = (successes c-(a₀+1))+1 by omega,pow_succ]
    ac_rfl
  rw [e,workN,mul_left_comm]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul (lp h) (WordScales.order c.time
    (by norm_num : (900000:ℝ) ≤ 936000))).trans
  rw [←pow_two]
  exact WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)

theorem again (h : Sized c) (v : b₁ < retries c) (a i : ℕ) :
    repeatWord c*sizeN c a (b₁+1) i ≤ sizeN c a b₁ i := by
  have e : sizeN c a b₁ i = fast c 994300*sizeN c a (b₁+1) i := by
    unfold sizeN
    rw [show retries c-b₁ = (retries c-(b₁+1))+1 by omega,pow_succ]
    ac_rfl
  rw [e]
  exact Nat.mul_le_mul_right _ ((repeat_bound h).trans (WordScales.order c.time (by norm_num)))

theorem top_work (h : Sized c) (a b i : ℕ) : workN c a b i ≤ c.z^2 := by
  have u : 0 < lengthCost c := pow_pos (pow_pos (WordScales.pos ..) _) _
  by_cases v : a < successes c
  · exact (Nat.le_mul_of_pos_left _ u).trans ((available h v b i).trans (topN h a b i))
  have p : successes c-(a+1) = 0 := by omega
  have q := (right_count h (Nat.sub_le (retries c) b))
  have t := (buffer_bound h i).trans
    (WordScales.order c.time (by norm_num : (997110:ℝ) ≤ 998810))
  rw [workN,sizeN,p,pow_zero,one_mul,mul_assoc c.z,pow_two]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul (Nat.mul_le_mul q t)
    (WordScales.order c.time (by norm_num : (900000:ℝ) ≤ 998810))).trans
  rw [←pow_two,←pow_succ]
  exact (WordScales.power c.time (by norm_num) (by norm_num : (998810:ℝ)+1 ≤ 999500)
    _ (by decide)).trans (FrameScales.below h (by norm_num))
end Growth.StageSizes
end
@[expose] public noncomputable section
namespace Growth.StageSizes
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
theorem increments (c : Window) (a b : ℕ) (v : i < splits c) :
    Λ c*sizeK c (i+1) = sizeK c i ∧ Λ c*workN c a b (i+1) = workN c a b i ∧
    Λ c*sizeN c a b (i+1) = sizeN c a b i := by
  have e : buffer c i = Λ c*buffer c (i+1) := by
    unfold buffer
    rw [show splits c-i = splits c-(i+1)+1 by omega,pow_succ']
  unfold sizeK workN sizeN
  rw [e]
  exact ⟨by ac_rfl,by ac_rfl,by ac_rfl⟩
end Growth.StageSizes
end


/- Growth project. Maintaining bounds on the conjugates after a change of alphabet.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.StageRadii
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
abbrev radiusAt (c : Window) (T i : ℕ) := 3*T-2*i*fast c 999000

theorem upper (c : Window) (T i : ℕ) : radiusAt c T i ≤ 3*T := Nat.sub_le ..

theorem reserve (h : Sized c) (u : i ≤ splits c) :
    2*i*fast c 999000 ≤ minR c := by
  have g : (i:ℝ) ≤ scale c.t 21101 :=
    (Nat.cast_le.mpr u).trans (FrameScales.ps h (by norm_num) (by norm_num))
  have v : 2*i ≤ fast c 999000 := by
    exact_mod_cast (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans
      ((NumericalWindow.more h.high (by norm_num) (by norm_num : (21101:ℝ)+1 ≤ 21102)).trans
        (WordScales.bound c.time (by norm_num : (2:ℝ) ≤ 999000) (by norm_num)))
  apply (Nat.mul_le_mul_right _ v).trans
  rw [←pow_two]
  exact WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)

theorem space (h : Sized c) (u : i < splits c) (r : minR c ≤ T) :
    2*T ≤ radiusAt c T i ∧ 2*sizeK c i+radiusAt c T (i+1) ≤ radiusAt c T i := by
  have p := (reserve h (Nat.succ_le_of_lt u)).trans r
  have q := topK h i
  rw [Nat.mul_succ,add_mul] at p
  unfold radiusAt
  rw [Nat.mul_succ,add_mul]
  omega
end Growth.StageRadii
end
@[expose] public noncomputable section
namespace Growth.StageRadii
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
omit [FiniteDimensional ℝ E] in
theorem carry (d : Bounded U u₀ v₀ (X^n) B) (a : Alphabet X)
    (p : Y ⊆ X^j) (e : j*n' ≤ n) :
    Bounded U u₀ v₀ (Y^n') B := by
  apply d.sub
  intro y m
  have g := pow_subset_pow_left p m
  rw [←pow_mul] at g
  exact a.pad g e

theorem replace (h : Sized c) (u : a₀ < successes c) (l : Alphabet R)
    (e : ball R x₀ (4*T) ⊆ (ball R y₀ (extent c a₀ b₁))^(lengthCost c))
    (p : Parts c U C (ball R y₀ (extent c a₀ b₁)) (sizeK c i) (sizeN c a₀ b₁ i) i ps)
    (d : Bounded U u₀ v₀ ((ball R y₀ (extent c a₀ b₁))^(sizeN c a₀ b₁ i)) B) :
    Parts c U C (ball R x₀ (radiusAt c T i)) (sizeK c i) (workN c a₀ b₁ i) i ps ∧
    Bounded U u₀ v₀ ((ball R x₀ (radiusAt c T i))^(workN c a₀ b₁ i)) B := by
  have v := (FrameIteration.enlarge l ((upper c T i).trans (by omega))).trans e
  have z := available h u b₁ i
  exact ⟨p.advance (letters l) v z (c.zp.trans_le (StageSizes.lift ..)) (c.zp.trans_le (floorN ..)),
    carry d (letters l) v z⟩

theorem retry (h : Sized c) (u : b₁ < retries c) (l : Alphabet R)
    (e : ball R x₀ (extent c a₀ (b₁+1)) ⊆ (ball R y₀ (extent c a₀ b₁))^(repeatWord c))
    (p : Parts c U C (ball R y₀ (extent c a₀ b₁)) (sizeK c i) (sizeN c a₀ b₁ i) i ps)
    (d : Bounded U u₀ v₀ ((ball R y₀ (extent c a₀ b₁))^(sizeN c a₀ b₁ i)) B) :
    Parts c U C (ball R x₀ (extent c a₀ (b₁+1))) (sizeK c i) (sizeN c a₀ (b₁+1) i) i ps ∧
    Bounded U u₀ v₀ ((ball R x₀ (extent c a₀ (b₁+1)))^(sizeN c a₀ (b₁+1) i)) B :=
  ⟨p.advance (letters l) e (StageSizes.again h u a₀ i)
    (c.zp.trans_le (floorN ..)) (c.zp.trans_le (floorN ..)),
    carry d (letters l) e (StageSizes.again h u a₀ i)⟩
end Growth.StageRadii
end
@[expose] public noncomputable section
namespace Growth.StageRadii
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
abbrev arena (c : Window) (R C : Finset Γ) (x : Γ) (T a b i : ℕ) :=
  (ball R x (radiusAt c T i))^(workN c a b i) ∪ C^(sizeK c i)

theorem subset (u : i < splits c) (l : Alphabet R) (a : Alphabet C) :
    arena c R C x₀ T a₀ b₁ (i+1) ⊆ arena c R C x₀ T a₀ b₁ i := by
  have q := increments c a₀ b₁ u
  have e : radiusAt c T (i+1) ≤ radiusAt c T i :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))) _
  intro x m
  rcases mem_union.mp m with m|m
  · exact mem_union_left _ ((letters l).pad
      (pow_subset_pow_left (FrameIteration.enlarge l e) m) (SteeringStep.shrink q.2.1.le))
  exact mem_union_right _ (a.pad m (SteeringStep.shrink q.1.le))

theorem change (h : Sized c) (l : Alphabet R)
    (p : Parts c U C (ball R x₀ (radiusAt c T i)) (sizeK c i) (workN c a₀ b₁ i) i ps)
    (e : extent c (a₀+1) b₁ + moves c.t ≤ T) (r : 2*T ≤ radiusAt c T i)
    (m : z₀ ∈ (ball R x₀ (moves c.t))^(c.p^4)) :
    Parts c U C (ball R z₀ (extent c (a₀+1) b₁)) (sizeK c i) (sizeN c (a₀+1) b₁ i) i ps :=
  p.advance (letters l) (FrameIteration.inside l m (by omega))
    ((Nat.le_add_left ..).trans (from_next h a₀ b₁ i)) (c.zp.trans_le (floorN ..))
    (c.zp.trans_le (StageSizes.lift ..))
end Growth.StageRadii
end

/- Growth project. Iteration of the binary splits within a single choice.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.StageControl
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
abbrev family (c : Window) (R : Finset Γ) (y : Γ) (a b i : ℕ) :=
  (ball R y (extent c a b))^(sizeN c a b i)

structure Start (c : Window) (R C : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E)
    (a b i : ℕ) (y : Γ) (f : Γ → E) (v : E) (B : ℝ) : Prop where
  state : State c R σ U a b y
  parts : ∃ ps, Parts c U C (ball R y (extent c a b)) (sizeK c i) (sizeN c a b i) i ps
  disp : Bounded U f v (family c R y a b i) B

def Land (c : Window) (R C : Finset Γ) (U : Γ →* Rot E) (f : Γ → E) (v : E) (B : ℝ) :=
  ∃ Y : Finset Γ, Alphabet Y ∧ C ⊆ Y ∧ Y ⊆ R^(c.z^4) ∧ Term c Y U f v B

def Lower (c : Window) (R C : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E)
    (a : ℕ) (f : Γ → E) (v : E) (B : ℝ) :=
  ∃ (b i : ℕ) (z : Γ) (w : E), ‖w-v‖ ≤ B*W c^30020 ∧
    Start c R C σ U (a+1) b i z f w ((M c)⁻¹*B)

theorem contain (l : Alphabet R) (u : X ⊆ R^m) (p : m*n ≤ k) : X^n ⊆ R^k := by
  intro x t
  have g := pow_subset_pow_left u t
  rw [←pow_mul] at g
  exact l.pad g p

theorem range (s : Source c S D L R σ U) (p : State c R σ U a₀ b₁ y₀)
    (u : a₀ ≤ successes c) (i : ℕ) :
    family c R y₀ a₀ b₁ i ⊆ R^(c.z^4) := by
  have h := s.sized
  have a := s.ground.first
  have v := a.pad p.word (words h u (tries s p).le)
  have b : extent c a₀ b₁ ≤ c.z :=
    (lasts h (Nat.sub_le ..)).trans (within h (by norm_num))
  have j : 3*c.z ≤ c.z^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ ((by decide : 3 ≤ 10^15).trans c.top)
  apply contain a (FrameIteration.bound a v (by omega :
    extent c a₀ b₁+c.z+extent c a₀ b₁ ≤ c.z^2))
  exact (Nat.mul_le_mul_left _ (topN h a₀ b₁ i)).trans (by rw [←pow_add])

theorem short (s : Source c S D L R σ U) (p : State c R σ U a₀ b₁ y₀)
    (u : a₀ < successes c) (f : C ⊆ R^2)
    (e : ball R x₀ (4*T) ⊆ (ball R y₀ (extent c a₀ b₁))^(lengthCost c)) :
    arena c R C x₀ T a₀ b₁ i ⊆ R^(c.z^4) := by
  have h := s.sized
  have a := s.ground.first
  have d := (FrameIteration.enlarge a ((upper c T i).trans (by omega))).trans e
  apply union_subset ((contain (letters a) d (available h u b₁ i)).trans (range s p u.le i))
  apply contain a f
  apply (Nat.mul_le_mul ((by decide : 2 ≤ 10^15).trans c.top)
    ((topK h i).trans (within h (by norm_num)))).trans
  rw [←pow_two]
  exact c.up (by decide)
end Growth.StageControl
end
@[expose] public noncomputable section
namespace Growth.StageControl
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
theorem descend (s : Source c S D L R σ U) (q : Cocycle U u₀) (o : 0 < B)
    (a : Alphabet C) (f : C ⊆ R^2) (u : Augment c R σ U x₀ T H J)
    (e : extent c (a₀+1) b₁+moves c.t ≤ T)
    (g : ∀ z ∈ (ball R x₀ (moves c.t))^(c.p^4), σ z ≠ 1 → State c R σ U (a₀+1) b₁ z)
    (t : ∀ j, arena c R C x₀ T a₀ b₁ j ⊆ R^(c.z^4))
    (p : Parts c U C (ball R x₀ (radiusAt c T i)) (sizeK c i) (workN c a₀ b₁ i) i ps)
    (d : Bounded U u₀ v₀ (arena c R C x₀ T a₀ b₁ i) B) :
    Land c R C U u₀ v₀ B ∨ Lower c R C σ U a₀ u₀ v₀ B := by
  have h := s.sized
  have l := s.ground.first
  induction eq : splits c-i using Nat.strong_induction_on generalizing i ps with
  | ind n ih =>
    have z := p.cap s
    have y : i < splits c := by omega
    have r := space h y u.ready.lower
    have b := increments c a₀ b₁ y
    rcases BufferedMove.step s p u r.1 (upper ..) (StageSizes.lift ..)
      (top_work h ..) a f (topK h i) r.2 (c.zp.trans_le (StageSizes.lift ..)) b.2.1.le
      (positiveK ..) b.1.le d q o (e.trans (by omega)) (from_next h a₀ b₁ i) with j₁|⟨qs,j₁⟩|j₁
    · refine .inl ⟨_,joint ((letters l).power _) (a.power _),?_,t i,j₁⟩
      intro x m
      exact mem_union_right _ (a.pad (by simpa using m : x ∈ C^1) (positiveK c i))
    · exact ih (splits c-(i+1)) (by omega) j₁ (d.sub (StageRadii.subset y l a)) rfl
    obtain ⟨z₀,m,v,w,k₀,d₀⟩ := j₁
    exact .inr ⟨b₁,i,z₀,w,k₀,g z₀ m v,⟨ps,StageRadii.change h l p e r.1 m⟩,d₀⟩
end Growth.StageControl
end

/- Growth project. Reaching a large steering space or a smaller displacement bound.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.StageIteration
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
theorem restrict (p : Start c R C σ U a₀ b₁ i y₀ u₀ v₀ B) (u : C₀ ⊆ C) :
    Start c R C₀ σ U a₀ b₁ i y₀ u₀ v₀ B := by
  obtain ⟨ps,t⟩ := p.parts
  exact ⟨p.state,⟨ps,t.restrict u⟩,p.disp⟩

theorem found (s : Source c S D L R σ U) (q : Cocycle U u₀) (o : 0 < B)
    (a : Alphabet C) (f : C ⊆ R^2)
    (p : Start c R C σ U a₀ b₁ i y₀ u₀ v₀ B) (u : a₀ < successes c)
    (d : Bounded U u₀ v₀ (C^(sizeK c i)) B) (r : Found c R σ U a₀ b₁ y₀) :
    Land c R C U u₀ v₀ B ∨ Lower c R C σ U a₀ u₀ v₀ B := by
  obtain ⟨T,x,H,j,e,k,g⟩ := r
  obtain ⟨ps,t⟩ := p.parts
  obtain ⟨J,j'⟩ := FixedBuffer.augment s j
  obtain ⟨m,n⟩ := StageRadii.replace s.sized u s.ground.first e t p.disp
  exact StageControl.descend s q o a f j' k g (fun _ => StageControl.short s p.state u f e)
    m (n.union d)

theorem play (s : Source c S D L R σ U) (q : Cocycle U u₀) (o : 0 < B)
    (a : Alphabet C) (f : C ⊆ R^2)
    (p : Start c R C σ U a₀ b₁ i y₀ u₀ v₀ B) (u : a₀ < successes c)
    (d : Bounded U u₀ v₀ (C^(sizeK c i)) B) :
    Land c R C U u₀ v₀ B ∨ Lower c R C σ U a₀ u₀ v₀ B := by
  induction eq : retries c-b₁ using Nat.strong_induction_on generalizing b₁ y₀ with
  | ind n ih =>
    rcases GeneratorGame.play s p.state u.le with j|⟨x,r,e⟩
    · exact found s q o a f p u d j
    have v := tries s p.state
    obtain ⟨ps,t⟩ := p.parts
    obtain ⟨m,w⟩ := StageRadii.retry s.sized v s.ground.first e t p.disp
    exact ih (retries c-(b₁+1)) (by omega) ⟨r,⟨ps,m⟩,w⟩ rfl
end Growth.StageIteration
end
@[expose] public noncomputable section
namespace Growth.StageIteration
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
abbrev differences (F : Finset Γ) := F⁻¹*F

theorem pair (x : x₀ ∈ F) (y : y₀ ∈ F) : x₀⁻¹*y₀ ∈ differences F :=
  mul_mem_mul (mem_inv.mpr ⟨x₀,x,rfl⟩) y

theorem pairs : z₀ ∈ differences F ↔ ∃ x ∈ F, ∃ y ∈ F, x⁻¹*y = z₀ := by
  constructor
  · intro e
    obtain ⟨x,h,y,g,rfl⟩ := mem_mul.mp e
    obtain ⟨w,t,rfl⟩ := mem_inv.mp h
    exact ⟨w,t,y,g,rfl⟩
  rintro ⟨x,h,y,g,rfl⟩
  exact pair h g

theorem symmetric (l : F.Nonempty) : Alphabet (differences F) := by
  obtain ⟨x,h⟩ := l
  refine ⟨by simpa using pair h h,fun z m => ?_⟩
  obtain ⟨x,b,y,d,rfl⟩ := pairs.mp m
  simpa using pair d b

theorem smaller (e : X ⊆ F) : differences X ⊆ differences F := by
  intro z m
  obtain ⟨x,b,y,d,rfl⟩ := pairs.mp m
  exact pair (e b) (e d)

theorem include_pair (l : Alphabet R) (e : F ⊆ R) : differences F ⊆ R^2 := by
  intro z m
  obtain ⟨x,b,y,d,rfl⟩ := pairs.mp m
  rw [pow_two]
  exact mul_mem_mul (l.inv _ (e b)) (e d)

omit [FiniteDimensional ℝ E] in
theorem distance (u : Cocycle U u₀) (x y : Γ) :
    ‖u₀ (x⁻¹*y)‖ = ‖u₀ y-u₀ x‖ := by
  have j := u x (x⁻¹*y)
  rw [mul_inv_cancel_left] at j
  rw [←(U x).norm_map (u₀ _),eq_sub_iff_add_eq.mpr j.symm]

omit [FiniteDimensional ℝ E] in
theorem telescope (u : Cocycle U u₀) (p : ∀ x ∈ X, ‖u₀ x‖ ≤ B) (n : ℕ) :
    ∀ y ∈ X^n, ‖u₀ y‖ ≤ n*B := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro y m
    rw [Finset.mem_one.mp m,u.zero,norm_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ]
    intro y m
    obtain ⟨x,e,g,h,rfl⟩ := mem_mul.mp m
    rw [u,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((n:ℝ)*B)]
    exact (norm_add_le ..).trans (add_le_add ((U x).norm_map _ |>.le.trans (p _ h)) (ih x e))

omit [FiniteDimensional ℝ E] in
theorem control (u : Cocycle U u₀) (p : 0 < k)
    (e : ∀ x ∈ F, ∀ y ∈ F, ‖atPoint U u₀ v₀ y-atPoint U u₀ v₀ x‖ ≤ B/k) :
    Bounded U u₀ v₀ ((differences F)^k) B := by
  have v := u.at_center v₀
  have w : ∀ x ∈ differences F, ‖atPoint U u₀ v₀ x‖ ≤ B/k := by
    intro x h
    obtain ⟨z,b,y,m,rfl⟩ := pairs.mp h
    rw [distance v]
    exact e _ b _ m
  have d := telescope v w k
  rwa [mul_div_cancel₀ _ (by positivity)] at d
end Growth.StageIteration
end

/- Growth project. Selecting a cell by label count, with arbitrary multiplicities.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.DifferenceCells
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration BGT.Gap.Power.Rotations.Front
theorem cell (h : F.Nonempty) (σ : Γ →* G) (f : Γ → E) (p : 0 < r) (q : 0 < a)
    (u : ∀ x ∈ F, ‖f x‖ ≤ r) (e : 1+a ≤ 2^l*a) :
    ∃ X ⊆ F, X.Nonempty ∧ (F.image σ).card ≤ 2^(l*finrank ℝ E)*(X.image σ).card ∧
      ∀ x ∈ X, ∀ y ∈ X, ‖f y-f x‖ ≤ 4*a*r := by
  let v := fun x => r⁻¹ • f x
  have j : ∀ x ∈ F, ‖v x‖ ≤ 1 := by
    intro x m
    rw [show v x = r⁻¹ • f x from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ p,mul_one]
    exact u x m
  obtain ⟨D,g,t⟩ := maximum_net (fun x => x ∈ F) v h j (add_pos q q)
  have z := ball_count D v q e (fun x m => j x (t.good _ m))
    (fun x b y d o => (t.apart x b y d o).le)
  let W := fun x => F.filter fun y => ‖v y-v x‖ ≤ a+a
  let C := fun x => (W x).image σ
  obtain ⟨x,m,w⟩ := exists_max_image D (fun y => (C y).card) g
  have d : F.image σ ⊆ D.biUnion C := by
    intro y s
    obtain ⟨b,k,rfl⟩ := mem_image.mp s
    obtain ⟨d,i,J⟩ := t.cover (by positivity) b k
    exact mem_biUnion.mpr ⟨d,i,mem_image.mpr ⟨b,mem_filter.mpr ⟨k,J⟩,rfl⟩⟩
  refine ⟨W x,filter_subset ..,⟨x,mem_filter.mpr ⟨t.good _ m,by simp;positivity⟩⟩,?_,?_⟩
  · calc
      _ ≤ (D.biUnion C).card := card_le_card d
      _ ≤ ∑ y ∈ D, (C y).card := card_biUnion_le
      _ ≤ ∑ _ ∈ D, (C x).card := sum_le_sum w
      _ = D.card * (C x).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ z
  intro y b y' b'
  have e₁ : ‖v y-v x‖ ≤ a+a := (mem_filter.mp b).2
  have e₂ : ‖v y'-v x‖ ≤ a+a := (mem_filter.mp b').2
  have l₀ : ‖v y'-v y‖ ≤ 4*a := by
    rw [←sub_add_sub_cancel (v y') (v x) (v y)]
    apply (norm_add_le ..).trans
    rw [norm_sub_rev (v x)]
    linarith only [e₁,e₂]
  unfold v at l₀
  rwa [←smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ p,
    mul_comm r] at l₀
end Growth.DifferenceCells
end
@[expose] public noncomputable section
namespace Growth.DifferenceCells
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration BGT.Gap.Power.Rotations.Front
abbrev exponent (L : ℕ) := (Nat.log 2 L+1)*4211

theorem volume (w : 2 ≤ L) :
    1+((L:ℝ)^4210)⁻¹ ≤ 2^exponent L*((L:ℝ)^4210)⁻¹ := by
  have h : 2 ≤ (L:ℝ) := by exact_mod_cast w
  have p : (L:ℝ) ≤ 2^(Nat.log 2 L+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have y : 1 ≤ (L:ℝ)^4210 := one_le_pow₀ (by linarith only [h])
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),add_mul,one_mul,
    inv_mul_cancel₀ (by positivity),exponent,pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) p _)
  rw [show (4211:ℕ) = 4210+1 by decide,pow_succ _ 4210]
  linarith only [y,mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (L:ℝ)^4210)]

theorem count (w : 2 ≤ L) (d : ℕ) :
    2^(exponent L*d) ≤ L^(8422*d) := by
  have y := Nat.pow_log_le_self 2 (show L ≠ 0 by omega)
  have p : 2^(Nat.log 2 L+1) ≤ L^2 := by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul y w
  rw [pow_mul 2 (exponent L) d,pow_mul L 8422 d]
  change (2^((Nat.log 2 L+1)*4211))^d ≤ (L^8422)^d
  rw [pow_mul 2 _ 4211,show (8422:ℕ) = 2*4211 by decide,pow_mul L 2 4211]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left p _) _

theorem pay (w : 2 ≤ L) (p : 0 < k) (d : k ≤ L) (e : ((L:ℝ)^4100)⁻¹ ≤ B) :
    4*((L:ℝ)^4210)⁻¹*(L:ℝ)^101 ≤ B/k := by
  have h : 2 ≤ (L:ℝ) := by exact_mod_cast w
  have r : 1 ≤ (L:ℝ) := by linarith only [h]
  have z : 4 ≤ (L:ℝ)^2 := by nlinarith only [h]
  have v : (k:ℝ) ≤ L := by exact_mod_cast d
  have u : 0 < (L:ℝ) := by positivity
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ e
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z
    (by positivity)) (by positivity)) v (by positivity) (by positivity)).trans
  rw [mul_right_comm (_^2) (_⁻¹),mul_right_comm _ (_⁻¹),←pow_add,←pow_succ,
    mul_inv_le_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity),←pow_add]
  exact pow_le_pow_right₀ r (by decide)
end Growth.DifferenceCells
end
@[expose] public noncomputable section
namespace Growth.DifferenceCells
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration BGT.Gap.Power.Rotations.Front
theorem choose (h : F.Nonempty) (σ : Γ →* G) (f : Γ → E) (w : 2 ≤ L)
    (u : ∀ x ∈ F, ‖f x‖ ≤ (L:ℝ)^101) (p : 0 < k) (d : k ≤ L)
    (e : ((L:ℝ)^4100)⁻¹ ≤ B) :
    ∃ X ⊆ F, X.Nonempty ∧ (F.image σ).card ≤ L^(8422*finrank ℝ E)*(X.image σ).card ∧
      ∀ x ∈ X, ∀ y ∈ X, ‖f y-f x‖ ≤ B/k := by
  have z : 0 < L := by omega
  obtain ⟨X,t,a,l,r⟩ := cell (r:=(L:ℝ)^101) (a:=((L:ℝ)^4210)⁻¹) h σ f (by positivity) (by positivity) u (volume w)
  exact ⟨X,t,a,l.trans (Nat.mul_le_mul_right _ (count w _)),
    fun x m y n => (r _ m _ n).trans (pay w p d e)⟩
end Growth.DifferenceCells
end

/- Growth project. The center reserve and the minimum displacement at all stages.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.StageCenters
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
def jump (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : Word G E) : E := w • (0:E)

theorem cocycle (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Cocycle (lin G E) (jump G E) := by
  intro x y
  rw [jump,mul_smul,LabelledMotion.linear]
  rfl

omit [FiniteDimensional ℝ E] in
theorem eval (v : E) (x : Word G E) :
    atPoint (lin G E) (jump G E) v x = x • v-v := by
  rw [atPoint,jump,add_comm,←LabelledMotion.linear]

theorem source (m : Marked c S D e L j E R₁) :
    Source c S D L R₁ (lab G E) (lin G E) :=
  ⟨m.model.sized,m.model.original,m.model.action,m.model.room,m.tests⟩

theorem room (m : Marked c S D e L j E R₁) : c.z ≤ L :=
  (c.pads (by decide)).trans m.model.room

theorem ample (m : Marked c S D e L j E R₁) : 10^15 ≤ L := c.top.trans (room m)

theorem roomR (m : Marked c S D e L j E R₁) : (10:ℝ)^15 ≤ L := by
  exact_mod_cast ample m

theorem logL (m : Marked c S D e L j E R₁) : log L ≤ scale c.t 1000000 :=
  (log_le_log (Nat.cast_pos.mpr (c.zp.trans_le (room m)))
    (Nat.cast_le.mpr m.model.original.marking.inside)).trans_eq m.model.real.symm

theorem covers (h : Sized c) : W c^100000 ≤ c.z := by
  apply (pow_le_pow_left₀ (wp c).le (show W c ≤ FixedBuffer.A c from
    (le_self_pow₀ (wo h) (by decide : 100 ≠ 0)).trans (SteeringScale.compare h).1) 100000).trans
  exact (fixed c (by norm_num : (0:ℝ) ≤ 976000) (by norm_num : (976000:ℝ)+1 ≤ 976001)
    _ (by decide)).trans (Nat.cast_le.mpr (FrameScales.below h (by norm_num)))
end Growth.StageCenters
end
@[expose] public noncomputable section
namespace Growth.StageCenters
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
def Safe (c : Window) (L : ℕ) (v : E) (B : ℝ) :=
  ‖v‖+2*B*W c^30020 ≤ (L:ℝ)^100

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem Safe.center (p : Safe c L v₀ B) (h : 0 < B) : ‖v₀‖ ≤ (L:ℝ)^100 := by
  have y := wp c
  exact (le_add_of_nonneg_right (by positivity)).trans p

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem Safe.next (p : Safe c L v₀ B) (h : 0 < B) (x : ‖v₁-v₀‖ ≤ B*W c^30020) :
    Safe c L v₁ ((M c)⁻¹*B) := by
  have y := wp c
  have v : ‖v₁‖ ≤ B*W c^30020+‖v₀‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (v₁-v₀) v₀).trans (add_le_add_left x _)
  have r : 2*(M c)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (mp c),one_mul]
    exact (by norm_num : (2:ℝ) ≤ 10000).trans (Prescription.tall c)
  apply le_trans _ p
  rw [←mul_assoc 2 ((M c)⁻¹)]
  apply (add_le_add v (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right r h.le) (by positivity))).trans
  linarith

theorem initial (m : Marked c S D e L j E R₁) : Safe c L (0:E) ((L:ℝ)^2) := by
  have h := m.model.sized
  have u : W c^30020 ≤ L :=
    (pow_le_pow_right₀ (wo h) (by decide : 30020 ≤ 100000)).trans
      ((covers h).trans (Nat.cast_le.mpr (room m)))
  have v : 2 ≤ (L:ℝ) := by linarith only [roomR m]
  rw [Safe,norm_zero,zero_add]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right v (by positivity)) u
    (by have := wp c;positivity) (by positivity)).trans
  rw [←pow_succ',←pow_succ]
  exact pow_le_pow_right₀ (by linarith only [v]) (by decide)

theorem size_jump (m : Marked c S D e L j E R₁) (p : ‖v₀‖ ≤ (L:ℝ)^100) :
    ∀ x ∈ R₁, ‖atPoint (lin G E) (jump G E) v₀ x‖ ≤ (L:ℝ)^101 := by
  intro x b
  rw [atPoint,jump]
  have h : 3 ≤ (L:ℝ) := by linarith only [roomR m]
  have l := (m.model.affine.short x b).trans
    (le_self_pow₀ (by linarith only [h] : 1 ≤ (L:ℝ)) (by decide : 100 ≠ 0))
  apply (norm_sub_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans
    (add_le_add l (((lin G E x).norm_map _).le.trans p))) p).trans
  rw [show (101:ℕ) = 100+1 by decide,pow_succ' _ 100]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (L:ℝ)^100)]
end Growth.StageCenters
end
@[expose] public noncomputable section
namespace Growth.StageCenters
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
theorem testRadius (m : Marked c S D e L j E R₁) (a b : ℕ) :
    e^10 ≤ extent c a b := by
  apply le_trans _ ((inner c (tickets c a b)).trans
    (Nat.le_mul_of_pos_right _ (by positivity) : choice c _ ≤ outer c _))
  have g := pow_le_pow_left₀ (Nat.cast_nonneg _) m.reach 10
  rw [scale_mul,Nat.cast_ofNat] at g
  exact_mod_cast g.trans (WordScales.bound c.time (by norm_num : (2:ℝ) ≤ 999940) (by norm_num))

theorem half (m : Marked c S D e L j E R₁) : c.z ≤ L/2 := by
  have p : 2*c.z ≤ c.z^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ 10^15).trans c.top)
  have q := p.trans ((c.up (by decide)).trans m.model.room)
  omega

abbrev powers (R : Finset Γ) (n : ℕ) := R^n

theorem powers_eq [q : DecidableEq Γ] (R : Finset Γ) (n : ℕ) : powers R n = R^n := by
  have e : q = Classical.typeDecidableEq Γ := Subsingleton.elim _ _
  rw [e]
  rfl

theorem one (a : Alphabet R) (e : x₀ ∈ R) (p : 0 < n) : x₀ ∈ powers R n :=
  a.pad (show x₀ ∈ R^1 by simpa using e) p

theorem minimum (m : Marked c S D e L j E R₁) (h : a₀ ≤ successes c)
    (p : Start c R₁ F₁ (lab G E) (lin G E) a₀ b₁ i y₁ (jump G E) v₀ B)
    (u : Safe c L v₀ B) (v : 0 < B) : ((L:ℝ)^4100)⁻¹ < B := by
  have r := (source m).ground.first
  have a := p.state
  have y : y₁ ∈ R₁^(limit c a₀ b₁) := by rw [←powers_eq];exact a.word
  have q := r.pad y ((words m.model.sized h (tries (source m) a).le).trans (half m))
  obtain ⟨g,w,o⟩ := m.model.affine.separates v₀ (u.center v) y₁ q a.live
  have d : g*y₁*g⁻¹ ∈ ball R₁ y₁ (extent c a₀ b₁) :=
    member.mpr ⟨g,show g ∈ powers R₁ _ by rw [powers_eq]; exact r.pad w (testRadius m a₀ b₁),.inr (.inl rfl)⟩
  have b := p.disp _ (one (letters r) d (c.zp.trans_le (floorN ..)))
  rw [eval] at b
  exact o.trans_le b
end Growth.StageCenters
end

/- Growth project. Geometric descent and the total logarithmic cost of the cells.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.StageVolume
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
open StageCenters
abbrev budget (c : Window) (L a : ℕ) : ℝ := (M c)⁻¹^a*(L:ℝ)^2
abbrev price (c : Window) := scale c.t 4001000

theorem positive (m : Marked c S D e L j E R₁) (a : ℕ) : 0 < budget c L a := by
  have x := mp c
  have y := c.zp.trans_le (room m)
  unfold budget
  positivity

theorem next (c : Window) (L a : ℕ) :
    budget c L (a+1) = (M c)⁻¹*budget c L a := by
  rw [budget,budget,pow_succ',mul_assoc]

theorem last (m : Marked c S D e L j E R₁) :
    budget c L (successes c) ≤ ((L:ℝ)^4100)⁻¹ := by
  have l := c.zp.trans_le (room m)
  have z := mp c
  have j : (L:ℝ)^4102 ≤ M c^successes c := by
    rw [←log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_ofNat]
    apply (mul_le_mul_of_nonneg_left (logL m) (by norm_num : (0:ℝ) ≤ 4102)).trans
    apply le_trans _ (mul_le_mul (low c 46000) (NumericalWindow.log_count c.t 955000)
      (scale_pos ..).le (Nat.cast_nonneg _))
    rw [←scale_add]
    exact NumericalWindow.more m.model.sized.high (by norm_num) (by norm_num)
  rw [budget,inv_pow,inv_mul_le_iff₀ (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity),
    ←pow_add]
  exact j

theorem toll (m : Marked c S D e L j E R₁) :
    ((8422*finrank ℝ E:ℕ):ℝ)*log L ≤ price c := by
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  have v := mul_le_mul m.model.original.dim (logL m)
    (Real.log_natCast_nonneg _) (scale_pos ..).le
  rw [←scale_add] at v
  exact (mul_le_mul_of_nonneg_left v (by norm_num)).trans
    (NumericalWindow.more m.model.sized.high (by norm_num) (by norm_num))

theorem sum (h : Sized c) (u : a₀ ≤ successes c) :
    (a₀:ℝ)*price c ≤ scale c.t 4060000 := by
  have v : (a₀:ℝ) ≤ scale c.t 46001 :=
    (Nat.cast_le.mpr u).trans (FrameScales.ps h (by norm_num) (by norm_num))
  apply (mul_le_mul_of_nonneg_right v (scale_pos ..).le).trans
  rw [←scale_add]
  exact scale_mono (NumericalWindow.positive c.time).le (by norm_num)
end Growth.StageVolume
end
@[expose] public noncomputable section
namespace Growth.StageVolume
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
open StageCenters
structure Supply (c : Window) (S : Finset G) (R F : Finset Γ) (σ : Γ →* G) (a : ℕ) :
    Prop where
  nonempty : F.Nonempty
  subset : F ⊆ R
  enough : log S.card ≤ log (F.image σ).card + (a:ℝ)*price c

theorem fresh (m : Marked c S D e L j E R₁) : Supply c S R₁ R₁ (lab G E) 0 :=
  ⟨⟨1,m.model.affine.letters.unit⟩,Subset.rfl,by simp [m.model.affine.image]⟩

theorem advance (m : Marked c S D e L j E R₁) (p : Supply c S R₁ F₁ (lab G E) a₀)
    (u : F₂ ⊆ F₁) (q : F₂.Nonempty)
    (r : (F₁.image (lab G E)).card ≤ L^(8422*finrank ℝ E)*(F₂.image (lab G E)).card) :
    Supply c S R₁ F₂ (lab G E) (a₀+1) := by
  have y := c.zp.trans_le (room m)
  have z := card_pos.mpr (q.image (lab G E))
  have v := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (p.nonempty.image (lab G E))))
    ((Nat.cast_le (α:=ℝ)).mpr r)
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at v
  refine ⟨q,u.trans p.subset,?_⟩
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  linarith only [p.enough,v,toll m]

theorem select (m : Marked c S D e L j E R₁) (p : Supply c S R₁ F₁ (lab G E) a₀)
    (h : ‖v₀‖ ≤ (L:ℝ)^100) (u : ((L:ℝ)^4100)⁻¹ ≤ B) (i : ℕ) :
    ∃ F₂ ⊆ F₁, Supply c S R₁ F₂ (lab G E) (a₀+1) ∧
      Bounded (lin G E) (jump G E) v₀ (powers (differences F₂) (sizeK c i)) B := by
  have z : sizeK c i ≤ L := (topK m.model.sized i).trans
    ((within m.model.sized (by norm_num)).trans (room m))
  obtain ⟨X,s,q,r,e₀⟩ := DifferenceCells.choose p.nonempty (lab G E)
    (atPoint (lin G E) (jump G E) v₀) ((by decide : 2 ≤ 10^15).trans (ample m))
    (fun x e => size_jump m h _ (p.subset e)) (positiveK c i) z u
  exact ⟨X,s,advance m p s q r,StageIteration.control (cocycle G E) (positiveK c i) e₀⟩
end Growth.StageVolume
end

/- Growth project. Termination with a large active subspace and the original relative denominator.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SteeringConclusion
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
open StageCenters
open StageVolume
def Goal (c : Window) (S : Finset G) (L : ℕ) (R : Finset (Word G E)) :=
  ∃ (Y : Finset (Word G E)) (v : E) (B : ℝ),
    Alphabet Y ∧ Y ⊆ R^(c.z^4) ∧
    log S.card ≤ log (Y.image (lab G E)).card + scale c.t 4060000 ∧
    ‖v‖ ≤ (L:ℝ)^100 ∧ ((L:ℝ)^4100)⁻¹ ≤ B ∧
    Finish c Y (lin G E) (adjust (lin G E) (jump G E) v B)

def Progress (c : Window) (S : Finset G) (L : ℕ) (R : Finset (Word G E)) (a : ℕ) :=
  ∃ (F : Finset (Word G E)) (b i : ℕ) (y : Word G E) (v : E),
    Supply c S R F (lab G E) a ∧ Safe c L v (budget c L a) ∧
    Start c R (differences F) (lab G E) (lin G E) a b i y (jump G E) v (budget c L a)

theorem labels (σ : Γ →* G) (u : F.Nonempty) (e : differences F ⊆ Y) :
    (F.image σ).card ≤ (Y.image σ).card := by
  obtain ⟨x,m⟩ := u
  apply card_le_card_of_injOn (fun y => σ x⁻¹*y)
  · intro y b
    obtain ⟨w,h,rfl⟩ := mem_image.mp (show y ∈ F.image σ from b)
    exact mem_image.mpr ⟨x⁻¹*w,e (StageIteration.pair m h),map_mul ..⟩
  intro x _ y _ h
  exact mul_left_cancel h

theorem launch (m : Marked c S D e L j E R₁) : Progress c S L R₁ 0 := by
  obtain ⟨y,t⟩ := GeneratorGame.first (source m)
  have b : budget c L 0 = (L:ℝ)^2 := by simp [StageVolume.budget]
  refine ⟨R₁,0,0,y,0,fresh m,by rw [b];exact StageCenters.initial m,t,
    ⟨_,PieceList.start (source m) _ _ _ _⟩,?_⟩
  intro x h
  have z := StageControl.range (source m) t (Nat.zero_le _) 0 h
  have v := StageIteration.telescope (cocycle G E) (B:=(L:ℝ)) (X:=R₁)
    (fun g d => m.model.affine.short g d) (c.z^4) x z
  rw [atPoint,map_zero,add_zero,sub_zero,b,pow_two]
  exact v.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((c.up (by decide)).trans m.model.room)) (Nat.cast_nonneg _))
end Growth.SteeringConclusion
end
@[expose] public noncomputable section
namespace Growth.SteeringConclusion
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
open StageCenters
open StageVolume
theorem endgame (m : Marked c S D e L j E R₁) (u : a₀ ≤ successes c)
    (p : Supply c S R₁ F₁ (lab G E) a₀) (h : Safe c L v₀ B) (o : 0 < B)
    (w : ((L:ℝ)^4100)⁻¹ ≤ B)
    (e : Land c R₁ (differences F₁) (lin G E) (jump G E) v₀ B) : Goal c S L R₁ := by
  obtain ⟨Y,l,b,r,v,d,f₀⟩ := e
  have g := labels (lab G E) p.nonempty b
  have q := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (p.nonempty.image (lab G E))))
    (Nat.cast_le.mpr g)
  refine ⟨Y,v,B,l,?_,p.enough.trans (add_le_add q (StageVolume.sum m.model.sized u)),
    (h.next o d).center (mul_pos (inv_pos.mpr (mp c)) o),w,f₀⟩
  rw [←powers_eq]
  exact r

theorem advance (m : Marked c S D e L j E R₁) (u : a₀ ≤ successes c)
    (r : Progress c S L R₁ a₀) :
    Goal c S L R₁ ∨ (a₀ < successes c ∧ Progress c S L R₁ (a₀+1)) := by
  obtain ⟨F,b,i,y,v,p,h,l⟩ := r
  have o := StageVolume.positive m a₀
  have w := StageCenters.minimum m u l h o
  have t : a₀ < successes c := by
    rcases u.eq_or_lt with eq|lt
    · subst a₀
      exact (w.not_ge (StageVolume.last m)).elim
    exact lt
  obtain ⟨X,s,k,d⟩ := StageVolume.select m p (h.center o) w.le i
  have q := StageIteration.restrict l (StageIteration.smaller s)
  rcases StageIteration.play (source m) (cocycle G E) o (StageIteration.symmetric k.nonempty)
    (StageIteration.include_pair m.model.affine.letters k.subset) q t d with g|g
  · exact .inl (endgame m t k h o w.le g)
  obtain ⟨a,i',z,v',e',r'⟩ := g
  refine .inr ⟨t,X,a,i',z,v',k,?_,?_⟩
  · rw [StageVolume.next]
    exact h.next o e'
  rw [StageVolume.next]
  exact r'

theorem conclusion (m : Marked c S D e L j E R₁) : Goal c S L R₁ := by
  by_contra h
  have claim (a : ℕ) (u : a ≤ successes c) : Progress c S L R₁ a := by
    induction a with
    | zero => exact launch m
    | succ a ih =>
      have v : a ≤ successes c := by omega
      exact ((advance m v (ih v)).resolve_left h).2
  exact (lt_irrefl _) ((advance m le_rfl (claim _ le_rfl)).resolve_left h).1
end Growth.SteeringConclusion
end

/- Growth project. Fitting the steering moves into the moment window.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.AffineBudgets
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
open StageCenters
open StageVolume
open SteeringConclusion OrderSum
open WindowScale (r₀ rad)
variable {g₁ g₂ : Word G E}
abbrev smallN (c : Window) := SteeringPrices.count (W c) 23000
abbrev longN (c : Window) := SteeringPrices.count (W c) 24900
abbrev tests (c : Window) := Steps c.t 444000

theorem hp (h : Sized c) : 2 ≤ W c :=
  (by norm_num : (2:ℝ) ≤ 30000).trans (SteeringScale.large h)

theorem tests_bound (c : Window) : 0 < tests c ∧ (tests c:ℝ) ≤ scale c.t 444000 :=
  ⟨Nat.floor_pos.mpr (one_scale (NumericalWindow.positive c.time).le (by norm_num)),
    Nat.floor_le (scale_pos ..).le⟩

theorem eq (c : Window) (i : ℕ) :
    W c^i = exp (i*(scale c.t 976000/100)) := (Real.exp_nat_mul _ _).symm

theorem order (h : Sized c) :
    0 < smallN c ∧ (smallN c:ℝ) ≤ exp (240*scale c.t 976000) := by
  refine ⟨Nat.ceil_pos.mpr (pow_pos (wp c) _),(SteeringPrices.step (hp h) 23000).trans ?_⟩
  apply (pow_le_pow_right₀ (wo h) (by decide : 23000+1 ≤ 24000)).trans
  rw [eq,Nat.cast_ofNat]
  exact le_of_eq (congrArg exp (by ring))

theorem long (c : Window) : exp (249*scale c.t 976000) ≤ (longN c:ℝ) := by
  apply le_trans _ (Nat.le_ceil (W c^24900))
  rw [eq,Nat.cast_ofNat]
  exact le_of_eq (congrArg exp (by ring))

theorem paid (h : Sized c) : (longN c:ℝ) ≤ W c^25000 :=
  (SteeringPrices.step (hp h) 24900).trans (pow_le_pow_right₀ (wo h) (by decide))

theorem length (h : Sized c) : longN c ≤ c.z :=
  Nat.cast_le.mp ((paid h).trans ((pow_le_pow_right₀ (wo h) (by decide)).trans (covers h)))

theorem move (h : Sized c) :
    W c^7900 ≤ r₀ c.t ∧ exp (22*scale c.t 976000)*r₀ c.t ≤ W c^10300 := by
  constructor
  · apply (pow_le_pow_right₀ (wo h) (by decide : 7900 ≤ 8000)).trans
    rw [eq,Nat.cast_ofNat,r₀]
    exact le_of_eq (congrArg exp (by ring))
  apply le_trans _ (pow_le_pow_right₀ (wo h) (by decide : 10200 ≤ 10300))
  rw [r₀,←Real.exp_add,eq,Nat.cast_ofNat]
  exact le_of_eq (congrArg exp (by ring))

theorem first (h : Sized c) :
    4*(tests c:ℝ)*K c^3 ≤ rad c.t 0 := by
  have u : (tests c:ℝ) ≤ K c :=
    (tests_bound c).2.trans (WordScales.bound c.time (by norm_num) (by norm_num))
  have p := ko c
  have y : 4 ≤ K c := by linarith only [SteeringScale.height c]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul y u (by positivity) (by linarith only [p]))
    (by have := zero_lt_one.trans_le p; positivity : 0 ≤ K c^3)).trans
  have v := (SteeringScale.first c).trans (hi h)
  rw [←pow_two,←pow_add]
  apply (pow_le_pow_left₀ (by linarith only [p]) v _).trans
  apply (pow_le_pow_right₀ (wo h) (by decide : 2+3 ≤ 10000)).trans
  rw [eq,Nat.cast_ofNat,rad,Nat.cast_zero,zero_mul,add_zero]
  exact le_of_eq (congrArg exp (by ring))
end Growth.AffineBudgets
end
@[expose] public noncomputable section
namespace Growth.AffineBudgets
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
open StageCenters
open StageVolume
open SteeringConclusion OrderSum
open WindowScale (r₀ rad)
variable {g₁ g₂ : Word G E}
theorem volume (m : Marked c S D e L j E R₁) (l : Alphabet Y₁)
    (p : log S.card ≤ log (Y₁.image (lab G E)).card + scale c.t 4060000) :
    ((S^(c.z^10)).card:ℝ) ≤ exp (scale c.t 4070000)*(Y₁.image (lab G E)).card := by
  have a := m.model.original.marking
  have e : c.z^10 ≤ D := ((c.up (by decide)).trans m.model.room).trans a.inside
  have t : S^(c.z^10) ⊆ S^D := fun x v => a.alphabet.pad v e
  have q : (0:ℝ) < (S^(c.z^10)).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem_pow a.alphabet.unit⟩)
  have y := (log_le_log q (Nat.cast_le.mpr (card_le_card t))).trans m.relative
  have u := card_pos.mpr ((show Y₁.Nonempty from ⟨1,l.unit⟩).image (lab G E))
  have z := scale_mono (NumericalWindow.positive c.time).le
    (by norm_num : (4000100:ℝ) ≤ 4060000)
  have v := NumericalWindow.more m.model.sized.high (by norm_num : (2:ℝ) ≤ 10^90)
    (by norm_num : (4060000:ℝ)+1 ≤ 4070000)
  rw [←log_le_log_iff q (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp]
  linarith only [v,z,p,y]

theorem length_bound (m : Marked c S D e L j E R₁) :
    c.z^4*longN c ≤ c.z^10 ∧ c.z^10 ≤ L := by
  have g := length m.model.sized
  refine ⟨(Nat.mul_le_mul_left _ g).trans ?_,(c.up (by decide)).trans m.model.room⟩
  rw [←pow_succ]
  exact c.up (by decide)

theorem sub (m : Marked c S D e L j E R₁) (b : Y₁ ⊆ R₁^(c.z^4)) :
    powers Y₁ (longN c) ⊆ R₁^(c.z^10) := by
  rw [←powers_eq] at b
  rw [←powers_eq]
  exact StageControl.contain m.model.affine.letters b (length_bound m).1
end Growth.AffineBudgets
end

/- Growth project. Agreement and word lengths for the projected affine action.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LiftedWindow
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
open StageCenters
open StageVolume
open SteeringConclusion OrderSum
open WindowScale (r₀ rad)
variable {g₁ g₂ : Word G E}
open AffineBudgets
variable {V₁ : Word G E → Rot Q} {w₁ w₂ : Word (Word G E) Q}
abbrev normalized (G : Type) [Group G] (v : E) (B : ℝ) :=
  adjust (lin G E) (jump G E) v B

abbrev alphabet (Y : Finset (Word G E)) (v : E) (B : ℝ) (V : Word G E → Rot Q) :=
  AffineTracking.set Y Q.subtypeₗᵢ (normalized G v B) V

abbrev project (G : Type) [Group G] (Q : Submodule ℝ E) :=
  (lab G E).comp (lab (Word G E) Q)

theorem accuracy (m : Marked c S D e L j E R₁) :
    ((L:ℝ)^319997)⁻¹ ≤ close (W c) ∧ ((L:ℝ)^689)⁻¹ ≤ close (W c) := by
  have u : W c^100000 ≤ L := (covers m.model.sized).trans (Nat.cast_le.mpr (room m))
  have p : 1 ≤ (L:ℝ) := by linarith only [roomR m]
  exact ⟨inv_anti₀ (pow_pos (wp ..) _) (u.trans (le_self_pow₀ p (by decide))),
    inv_anti₀ (pow_pos (wp ..) _) (u.trans (le_self_pow₀ p (by decide)))⟩

theorem translate (m : Marked c S D e L j E R₁) (p : ‖v₀‖ ≤ (L:ℝ)^100)
    (u : ((L:ℝ)^4100)⁻¹ ≤ B) (a : g₁ ∈ R₁^L) (b : g₂ ∈ R₁^L)
    (q : lab G E g₁ = lab G E g₂) :
    ‖normalized G v₀ B g₁-normalized G v₀ B g₂‖ ≤ close (W c) := by
  have l := c.zp.trans_le (room m)
  have y := m.model.affine.affine g₁ a g₂ b q v₀ p
  have h : 0 < B := lt_of_lt_of_le (by positivity) u
  rw [normalized,adjust,adjust,StageCenters.eval,StageCenters.eval,←smul_sub,
    sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity),←dist_eq_norm]
  apply le_trans _ (accuracy m).2
  rw [inv_mul_le_iff₀ h]
  apply y.trans
  rw [show (4789:ℕ) = 4100+689 by decide,pow_add,mul_inv]
  exact mul_le_mul_of_nonneg_right u (by positivity)
end Growth.LiftedWindow
end
@[expose] public noncomputable section
namespace Growth.LiftedWindow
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
open StageCenters
open StageVolume
open SteeringConclusion OrderSum
open WindowScale (r₀ rad)
variable {g₁ g₂ : Word G E}
open AffineBudgets
variable {V₁ : Word G E → Rot Q} {w₁ w₂ : Word (Word G E) Q}
theorem label (m : Marked c S D e L j E R₁) (s : Y₁ ⊆ R₁^(c.z^4))
    (d : View c Y₁ (lin G E) (normalized G v₀ B) Q V₁ L₀)
    (a : w₁ ∈ LabelledMotion.words (alphabet Y₁ v₀ B V₁) (longN c)) :
    lab (Word G E) Q w₁ ∈ R₁^(c.z^10) :=
  AffineBudgets.sub m s (d.tracks.follows a).label

theorem all (m : Marked c S D e L j E R₁) (s : Y₁ ⊆ R₁^(c.z^4))
    (d : View c Y₁ (lin G E) (normalized G v₀ B) Q V₁ L₀)
    (a : w₁ ∈ LabelledMotion.words (alphabet Y₁ v₀ B V₁) (longN c)) :
    project G Q w₁ ∈ S^(c.z^10) := by
  rw [←LabelledMotion.image m.model.affine.image]
  exact mem_image_of_mem _ (label m s d a)

theorem single (d : View c F U u₀ Q V L₀) (g : Γ) (x : g ∈ F) :
    ∃ w ∈ LabelledMotion.words (AffineTracking.set F Q.subtypeₗᵢ u₀ V) 1,
      lab Γ Q w = g ∧ ‖w • (0:Q)‖ ≤ K c^3 := by
  have t : g ∈ (AffineTracking.set F Q.subtypeₗᵢ u₀ V).image (lab Γ Q) := by
    rw [d.tracks.label]
    exact x
  obtain ⟨w,k,rfl⟩ := mem_image.mp t
  refine ⟨w,?_,rfl,(d.tracks.lifted k).size⟩
  change w ∈ (AffineTracking.set F Q.subtypeₗᵢ u₀ V)^1
  rwa [pow_one]

theorem start (h : Sized c)
    (d : View c Y₁ (lin G E) (normalized G v₀ B) Q V₁ L₀)
    (x : G) (p : x ∈ Y₁.image (lab G E)) :
    ∃ w ∈ LabelledMotion.words (alphabet Y₁ v₀ B V₁) 1,
      project G Q w = x ∧ 4*(tests c:ℝ)*‖w • (0:Q)‖ ≤ rad c.t 0 := by
  obtain ⟨g,u,rfl⟩ := mem_image.mp p
  obtain ⟨w,k,rfl,q⟩ := single d g u
  exact ⟨w,k,rfl,(mul_le_mul_of_nonneg_left q (by positivity)).trans (AffineBudgets.first h)⟩

theorem agree (m : Marked c S D e L j E R₁) (s : Y₁ ⊆ R₁^(c.z^4))
    (d : View c Y₁ (lin G E) (normalized G v₀ B) Q V₁ L₀)
    (p : ‖v₀‖ ≤ (L:ℝ)^100) (u : ((L:ℝ)^4100)⁻¹ ≤ B)
    (a : w₁ ∈ LabelledMotion.words (alphabet Y₁ v₀ B V₁) (longN c))
    (b : w₂ ∈ LabelledMotion.words (alphabet Y₁ v₀ B V₁) (longN c))
    (q : project G Q w₁ = project G Q w₂) (z : Q)
    (t : ‖z‖ ≤ exp (22*scale c.t 976000)*r₀ c.t) :
    dist (w₁ • z) (w₂ • z) ≤ 1/2 := by
  have x := m.model.affine.letters.pad (label m s d a) (length_bound m).2
  have y := m.model.affine.letters.pad (label m s d b) (length_bound m).2
  exact d.tracks.agreement (AffineBudgets.paid m.model.sized) a b
    ((m.model.affine.linear _ x _ y q).trans (accuracy m).1) (translate m p u x y q)
    z (t.trans (AffineBudgets.move m.model.sized).2)
end Growth.LiftedWindow
end
@[expose] public noncomputable section
namespace Growth.LiftedWindow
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
open TrialDecision TrialSchedule GeneratorGame
variable {a₀ b₁ : ℕ}
open StageSizes BufferedMove
variable {y₀ z₀ : Γ}
open StageRadii
open StageControl
open StageIteration MarkedTests MarkedWindows LabelledMotion
open scoped LabelledMotion
variable {R₁ F₁ F₂ Y₁ : Finset (Word G E)} {y₁ : Word G E}
open StageCenters
open StageVolume
open SteeringConclusion OrderSum
open WindowScale (r₀ rad)
variable {g₁ g₂ : Word G E}
open AffineBudgets
variable {V₁ : Word G E → Rot Q} {w₁ w₂ : Word (Word G E) Q}
theorem input (m : Marked c S D e L j E R₁) (l : Alphabet Y₁) (s : Y₁ ⊆ R₁^(c.z^4))
    (f : log S.card ≤ log (Y₁.image (lab G E)).card + scale c.t 4060000)
    (p : ‖v₀‖ ≤ (L:ℝ)^100) (u : ((L:ℝ)^4100)⁻¹ ≤ B)
    (d : View c Y₁ (lin G E) (normalized G v₀ B) Q V₁ L₀)
    (t : MarkedTrial.big c < finrank ℝ Q) (z : (finrank ℝ L₀ᗮ:ℝ) ≤ MarkedTrial.small c) :
    AffineWindow.Input (LabelledMotion.words (alphabet Y₁ v₀ B V₁)) (lin (Word G E) Q)
      L₀ᗮ (project G Q) (Y₁.image (lab G E)) (S^(c.z^10)) (smallN c) (longN c) (tests c) c.t := by
  have h := m.model.sized
  refine ⟨SteeringSteps.walk (AffineTracking.alphabet ..),LabelledMotion.linear,t.le,
    ?_,z,(tests_bound c).1,(tests_bound c).2,(AffineBudgets.order h).1,
    (AffineBudgets.order h).2,AffineBudgets.long c,fun _ => all m s d,start h d,
    (show Y₁.Nonempty from ⟨1,l.unit⟩).image _,AffineBudgets.volume m l f,
    fun _ a _ b => agree m s d p u a b,?_⟩
  · exact (Nat.cast_le.mpr (Submodule.finrank_le Q)).trans (m.model.original.dim.trans
      (scale_mono (NumericalWindow.positive c.time).le (by norm_num)))
  intro R x y
  have v := AffineBudgets.move h
  exact d.active.steer R (r₀ c.t)
    ((mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le).trans x) (y.trans v.2) v.1
end Growth.LiftedWindow
end
