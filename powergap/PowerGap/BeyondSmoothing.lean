/- Growth project. Projected displacements using an interchange of two letters.
   Apache-2.0. -/
module
public import PowerGap.BeyondRadii
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public noncomputable section
namespace Growth.CocycleDrop
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
open ReplacementSeries MovingCenter ContinuousLinearMap
variable {b₀ : Γ → E} {a₀ b₁ v₁ g₁ g₂ : Γ} {δ τ B B₀ χ : ℝ}
open MatrixDetection
theorem left_move (U : Γ →* Rot E) (g : Γ) (H : Submodule ℝ E) :
    ‖H.starProjection*(op (U g)-1)‖ = Motion U g H := by
  have e := ReplacementSeries.self U g⁻¹ H
  rw [map_inv U,inv_inv] at e
  exact e.trans (CornerBounds.reverse U H.starProjection g)

theorem difference (u : Cocycle U b₀) (m : Motion U a₀ H ≤ η) (p : ‖b₀ b₁‖ ≤ B) :
    ‖H.starProjection (b₀ (a₀*b₁))-H.starProjection (b₀ b₁)-H.starProjection (b₀ a₀)‖ ≤
      η * B := by
  have e := ((H.starProjection*(op (U a₀)-1)).le_opNorm (b₀ b₁)).trans
    (mul_le_mul_of_nonneg_left p (norm_nonneg _))
  rw [left_move] at e
  refine le_trans ?_ (e.trans (mul_le_mul_of_nonneg_right m ((norm_nonneg _).trans p)))
  change _ ≤ ‖H.starProjection (U a₀ (b₀ b₁)-b₀ b₁)‖
  rw [u,map_add,map_sub,show ∀ a b c : E, a+b-c-b=a-c by intros;abel]

theorem double_difference (u : Cocycle U b₀)
    (m : Motion U a₀ H ≤ η) (n : Motion U b₁ H ≤ η)
    (p : ‖b₀ g₁‖ ≤ B) (q : ‖b₀ (b₁*g₁)‖ ≤ B) :
    ‖H.starProjection (b₀ (a₀*(b₁*g₁)))-H.starProjection (b₀ g₁)-
      (H.starProjection (b₀ a₀)+H.starProjection (b₀ b₁))‖ ≤ 2*(η*B) := by
  rw [(show ∀ a b c d e : E, a-b-(c+d)=(a-e-c)+(e-b-d) by intros;abel)
    _ _ _ _ (H.starProjection (b₀ (b₁*g₁)))]
  exact (norm_add_le ..).trans ((add_le_add (difference u m q) (difference u n p)).trans_eq
    (two_mul _).symm)

theorem passage (u : Cocycle U b₀)
    (m : Motion U a₀ H ≤ η) (n : Motion U b₁ H ≤ η)
    (p : ‖b₀ g₁‖ ≤ B) (q : ‖b₀ (b₁*g₁)‖ ≤ B)
    (p' : ‖b₀ g₂‖ ≤ B) (q' : ‖b₀ (a₀*g₂)‖ ≤ B)
    (r : b₁*(a₀*g₂) = a₀*(b₁*g₁)) :
    ‖H.starProjection (b₀ g₂) - H.starProjection (b₀ g₁)‖ ≤ 4*(η*B) := by
  have f := double_difference u m n p q
  have e := double_difference u n m p' q'
  rw [r,add_comm (H.starProjection (b₀ b₁))] at e
  rw [(show ∀ x y z t : E, y-x=(z-x-t)-(z-y-t) by intros;abel)
    (H.starProjection (b₀ g₁)) (H.starProjection (b₀ g₂))
    (H.starProjection (b₀ (a₀*(b₁*g₁)))) (H.starProjection (b₀ a₀)+H.starProjection (b₀ b₁))]
  exact (norm_sub_le ..).trans ((add_le_add f e).trans_eq (by ring))
end Growth.CocycleDrop
end
@[expose] public noncomputable section
namespace Growth.CocycleDrop
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
open ReplacementSeries MovingCenter ContinuousLinearMap
variable {b₀ : Γ → E} {a₀ b₁ v₁ g₁ g₂ : Γ} {δ τ B B₀ χ : ℝ}
open MatrixDetection
def Pair (X : Finset Γ) (U : Γ →* Rot E) (H : Submodule ℝ E) (k : ℕ) (η : ℝ) (z : Γ) :=
  ∃ a ∈ X^k, ∃ b ∈ X^k, Motion U a H ≤ η ∧ Motion U b H ≤ η ∧ b*a*z = a*b

theorem Pair.inv (p : Pair X U H k η z₀) : Pair X U H k η z₀⁻¹ := by
  obtain ⟨a,r,b,s,t,u,e⟩ := p
  exact ⟨b,s,a,r,u,t,by rw [←e,mul_inv_cancel_right]⟩

theorem Pair.identity (l : Alphabet X) (p : 0 ≤ η) : Pair X U H k η 1 := by
  have y : Motion U 1 H ≤ η := by simp [Motion,p]
  exact ⟨1,one_mem_pow l.unit,1,one_mem_pow l.unit,y,y,by simp⟩

theorem product (l : Alphabet X) (u : Cocycle U b₀)
    (q : ∀ g ∈ X^n, ‖b₀ g‖ ≤ B) (m : Y ⊆ X^k)
    (p : ∀ y ∈ Y, Pair X U H k η y)
    (t : k+k*j ≤ n) (e : g₁ ∈ Y^j) :
    ‖H.starProjection (b₀ g₁)‖ ≤ j*(4*(η*B)) := by
  induction j generalizing g₁ with
  | zero =>
    rw [pow_zero,mem_one] at e
    simp [e,u.zero]
  | succ j ih =>
    rw [pow_succ'] at e
    obtain ⟨y,h,z,d,rfl⟩ := mem_mul.mp e
    obtain ⟨a,s,b,r,f,g,w⟩ := p y h
    rw [Nat.mul_succ] at t
    have e₀ := pow_subset_pow_left m d
    rw [←pow_mul] at e₀
    have e₁ := BGT.Walks.mem_power (m h) e₀
    have r₀ := passage u f g (q z (l.pad e₀ (by omega)))
      (q _ (l.pad (BGT.Walks.mem_power r e₀) (by omega)))
      (q _ (l.pad e₁ (by omega))) (q _ (l.pad (BGT.Walks.mem_power s e₁) (by omega)))
      (by simp only [←mul_assoc,w])
    rw [Nat.cast_succ,add_comm (j:ℝ),add_mul,one_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add r₀ (ih (by omega) d))
end Growth.CocycleDrop
end
@[expose] public noncomputable section
namespace Growth.CocycleDrop
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
open ReplacementSeries MovingCenter ContinuousLinearMap
variable {b₀ : Γ → E} {a₀ b₁ v₁ g₁ g₂ : Γ} {δ τ B B₀ χ : ℝ}
open MatrixDetection
def Checked (U : Γ →* Rot E) (X : Finset Γ) (H : Submodule ℝ E)
    (d δ τ : ℝ) :=
  FrameSpace.Quiet X U H τ ∨ ((finrank ℝ H:ℝ) ≤ d ∧ Stays U H.starProjection X δ)

theorem factors (l : Alphabet R) (e : x₀ ∈ (ball R y₀ j)^m)
    (g : g₁ ∈ (ball R y₀ j)^j) (w : g₂ ∈ R^i) (t : i+j ≤ T)
    (s : 4*(m+j) ≤ k) (p : 0 ≤ δ) (v : δ ≤ χ)
    (z : Handles U (ball R y₀ j) x₀ u χ ε m)
    (h : Checked U (ball R y₀ T) H u δ τ)
    (y : ε+12*(m*δ)+2*(j*δ) ≤ η) (o : k*τ ≤ η) :
    Pair (ball R y₀ T) U H k η (g₂*twist x₀ (g₁*x₀*g₁⁻¹)*g₂⁻¹) := by
  let a := g₂*x₀*g₂⁻¹
  let b := g₂*g₁*g₂⁻¹
  have d := letters (a:=y₀) (i:=T) l
  have m₁ : a ∈ (ball R y₀ T)^m := rotate l w t e
  have m₂ : b ∈ (ball R y₀ T)^j := rotate l w t g
  have q := d.pad m₁ (show m ≤ k by omega)
  have r := d.pad (spin_length d m₂ m₁) (show j+m+j ≤ k by omega)
  refine ⟨a,q,b*a*b⁻¹,r,?_,?_,by unfold a b twist;group⟩
  · rcases h with h|⟨m₀,v₀⟩
    · exact (CornerBounds.accum U H.starProjection h q).trans o
    have b₀ := z.change (g:=g₂) m₀ p v (fun _ h => v₀ _ (shifted l w t h))
    exact b₀.trans ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2*(j*δ))).trans y)
  rcases h with h|⟨m₀,v₀⟩
  · exact (CornerBounds.accum U H.starProjection h r).trans o
  exact (CornerBounds.shift (z.change (g:=g₂) m₀ p v (fun _ h => v₀ _ (shifted l w t h)))
    (v₀.letters d le_rfl ((d.power j).inv _ m₂) le_rfl)).trans y
end Growth.CocycleDrop
end
@[expose] public noncomputable section
namespace Growth.CocycleDrop
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
open ReplacementSeries MovingCenter ContinuousLinearMap
variable {b₀ : Γ → E} {a₀ b₁ v₁ g₁ g₂ : Γ} {δ τ B B₀ χ : ℝ}
open MatrixDetection
theorem supply (l : Alphabet R) (e : x₀ ∈ (ball R y₀ j)^m)
    (ne : σ x₀ ≠ 1) (b : Brackets σ (ball R y₀ j) j m)
    (t : i+j ≤ T) (s : 4*(m+j) ≤ k)
    (p : 0 ≤ δ) (v : δ ≤ χ) (a : 0 ≤ η)
    (z : Handles U (ball R y₀ j) x₀ u χ ε m)
    (y : ε+12*(m*δ)+2*(j*δ) ≤ η) (o : k*τ ≤ η) :
    ∃ z ∈ (ball R y₀ j)^k, σ z ≠ 1 ∧
      ball R z i ⊆ (ball R y₀ T)^k ∧
      ∀ H, Checked U (ball R y₀ T) H u δ τ → ∀ g ∈ ball R z i,
        Pair (ball R y₀ T) U H k η g := by
  obtain ⟨g,q,r⟩ := b _ e ne _ e ne
  have j₀ := (letters l).pad (twist_length (letters l) e q e) s
  refine ⟨_,j₀,r,FrameIteration.inside l j₀ t,?_⟩
  intro H h x d
  obtain ⟨g',w,m₀⟩ := member.mp d
  have f := factors l e q w t s p v z h y o
  rcases m₀ with rfl|rfl|rfl
  · exact Pair.identity (letters l) a
  · exact f
  exact f.inv
end Growth.CocycleDrop
end


/- Growth project. Choosing a new generator to decrease the displacement.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.Prescription
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
open ReplacementSeries MovingCenter ContinuousLinearMap
variable {b₀ : Γ → E} {a₀ b₁ v₁ g₁ g₂ : Γ} {δ τ B B₀ χ : ℝ}
open MatrixDetection
open CocycleDrop
abbrev M (c : Window) := f c 955000
abbrev angle (c : Window) (n : ℕ) := (M c^10 * n)⁻¹
abbrev error (c : Window) (n : ℕ) := (M c^6 * n)⁻¹
abbrev quiet (c : Window) := ((c.z:ℝ)^20)⁻¹

theorem tall (c : Window) : 10000 ≤ M c := by
  unfold M
  linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 955000)]
theorem mp (c : Window) : 0 < M c := fp ..
theorem mo (c : Window) : 1 ≤ M c := fo ..

theorem price (h : Sized c) : ↑(c.p^4:ℕ) ≤ M c := by
  rw [Nat.cast_pow,h.small]
  exact fixed c (by norm_num) (by norm_num) _ (by decide)

theorem thin (h : Sized c) : M c ≤ (c.z:ℝ) := Nat.cast_le.mpr (below h (by norm_num))

theorem spin (c : Window) : 4*(c.p^3+moves c.t) ≤ c.p^4 := by
  have g := c.moves_le.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  have v := Nat.mul_le_mul_right (c.p^3) ((by decide : 8 ≤ 16).trans c.start)
  rw [pow_succ' c.p 3]
  omega

theorem admissible (h : Sized c) (r : c.z ≤ n) :
    angle c n ≤ ((c.p:ℝ)^8)⁻¹ ∧ ↑(c.p^3:ℕ) * angle c n ≤ 1/1000 := by
  have u : 0 < (c.p:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 16).trans_le c.start)
  have v : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from c.zp.trans_le r)
  have p : (c.p:ℝ)^8 ≤ M c := by
    rw [h.small]
    exact fixed c (by norm_num) (by norm_num) _ (by decide)
  have t : angle c n ≤ (M c^10)⁻¹ := inv_anti₀ (pow_pos (mp ..) _)
    (le_mul_of_one_le_right (pow_nonneg (mp ..).le _) v)
  refine ⟨t.trans (inv_anti₀ (by positivity) (p.trans (le_self_pow₀ (mo c) (by decide)))),?_⟩
  have a := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_le_pow_right (Nat.cast_pos.mp u)
    (by decide : 3 ≤ 4))).trans (price h)
  apply le_trans (mul_le_mul a t (by have := mp c;unfold angle;positivity) (mp c).le)
  rw [one_div]
  exact (show M c*(M c^10)⁻¹ ≤ (M c^1)⁻¹ from by
    simpa only [pow_one] using FrameSupply.tail (mo c) (by decide : 1+1 ≤ 10)).trans
      (inv_anti₀ (by norm_num) (by rw [pow_one];linarith only [tall c]))
end Growth.Prescription
end
@[expose] public noncomputable section
namespace Growth.Prescription
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
open ReplacementSeries MovingCenter ContinuousLinearMap
variable {b₀ : Γ → E} {a₀ b₁ v₁ g₁ g₂ : Γ} {δ τ B B₀ χ : ℝ}
open MatrixDetection
open CocycleDrop
theorem fixed_space (h : Sized c) (r : c.z ≤ n) (t : n ≤ c.z^2) :
    ↑(c.p^4:ℕ) * quiet c ≤ angle c n := by
  have p := c.pos
  have j := c.zp.trans_le r
  apply le_trans (mul_le_mul_of_nonneg_right ((price h).trans (thin h))
    (by unfold quiet;positivity))
  have v : M c^10*n ≤ (c.z:ℝ)^12 := by
    have l : (n:ℝ) ≤ (c.z:ℝ)^2 := by exact_mod_cast t
    rw [show (12:ℕ)=10+2 by rfl,pow_add]
    gcongr
    exact thin h
  apply le_trans _ (inv_anti₀ (by have := c.pos; have := mp c; positivity) v)
  simpa only [pow_one] using FrameSupply.tail (by linarith only [c.cast] : 1 ≤ (c.z:ℝ))
    (by decide : 1+12 ≤ 20)

theorem range (h : Sized c) (r : c.z ≤ n) (t : n ≤ c.z^2) :
    QuietBrackets.rate c.q+12*(↑(c.p^3:ℕ)*angle c n)+2*(moves c.t*angle c n) ≤ error c n ∧
    ↑(c.p^4:ℕ)*quiet c ≤ error c n := by
  have p := c.pos
  have y := mp c
  have z : 0 < (n:ℝ) := Nat.cast_pos.mpr (c.zp.trans_le r)
  have v : 1 ≤ c.p := (by decide : 1 ≤ 16).trans c.start
  have a := fixed_space h r t
  have d : QuietBrackets.rate c.q ≤ angle c n :=
    c.squeeze.trans ((inv_anti₀ (pow_pos p _) (c.mono (by decide : 20 ≤ 100))).trans
      ((le_mul_of_one_le_left (by positivity : 0 ≤ ((c.z:ℝ)^20)⁻¹)
        (by exact_mod_cast one_le_pow₀ (n:=4) v : (1:ℝ) ≤ ↑(c.p^4:ℕ))).trans a))
  have g : 0 ≤ angle c n := by unfold angle;positivity
  have b : 16*M c*angle c n ≤ error c n := by
    rw [angle,error,mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    have f : 16 ≤ M c := by linarith only [tall c]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f y.le) (by positivity))
    rw [show M c*M c*(M c^6*n) = M c^8*n by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (mo c) (by decide)) z.le
  have l := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_le_pow_right v
    (by decide : 3 ≤ 4))).trans (price h)
  have m := (Nat.cast_le (α:=ℝ) |>.mpr (c.moves_le.trans (Nat.le_self_pow
    (by decide : 3 ≠ 0) _))).trans l
  have k := le_mul_of_one_le_left g (mo c)
  constructor
  · linarith only [d,g,k,b,mul_le_mul_of_nonneg_right l g,mul_le_mul_of_nonneg_right m g]
  linarith only [a,g,k,b]
end Growth.Prescription
end
@[expose] public noncomputable section
namespace Growth.Prescription
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
open ReplacementSeries MovingCenter ContinuousLinearMap
variable {b₀ : Γ → E} {a₀ b₁ v₁ g₁ g₂ : Γ} {δ τ B B₀ χ : ℝ}
open MatrixDetection
open CocycleDrop
theorem paid (c : Window) (t : c.p^4+c.p^4*m ≤ n) (p : 0 ≤ B) :
    M c*(m*(4*(error c n*(M c*B)))) + (M c^2)⁻¹ * B ≤ (M c)⁻¹ * B := by
  have v : 1 ≤ c.p^4 := one_le_pow₀ ((by decide : 1 ≤ 16).trans c.start)
  have l := (Nat.le_mul_of_pos_left m v).trans ((Nat.le_add_left ..).trans t)
  have b := mp c
  have a : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have e : 0 ≤ error c n := by unfold error;positivity
  have d := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr l)
    (show 0 ≤ 4*(error c n*(M c*B)) by positivity)
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left d b.le) _)
  have z : 4*(M c^4)⁻¹ ≤ (M c^2)⁻¹ := by
    rw [mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right (show 4 ≤ M c by linarith only [tall c])
      (pow_nonneg b.le _))
    rw [←pow_succ']
    exact pow_le_pow_right₀ (mo c) (by decide)
  have g : 2*(M c^2)⁻¹ ≤ (M c)⁻¹ := by
    rw [mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ b,pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith only [tall c]) b.le
  rw [show M c*(n*(4*(error c n*(M c*B)))) = 4*(M c^4)⁻¹*B by
    unfold error;field_simp]
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [z,g]) p

structure Capture (c : Window) (X : Finset Γ) (U : Γ →* Rot E) (b : Γ → E)
    (n : ℕ) (B : ℝ) : Prop where
  bound : ∀ g ∈ X^n, ‖b g‖ ≤ M c*B
  cost : ∀ g ∈ X^n, ∀ t : ℝ, 0 ≤ t →
    (∀ H, Checked U X H (MarkedTrial.small c) (angle c n) (quiet c) →
      ‖H.starProjection (b g)‖ ≤ t) →
        ‖b g‖ ≤ M c*t+(M c^2)⁻¹*B
end Growth.Prescription
end
@[expose] public noncomputable section
namespace Growth.Prescription
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
open ReplacementSeries MovingCenter ContinuousLinearMap
variable {b₀ : Γ → E} {a₀ b₁ v₁ g₁ g₂ : Γ} {δ τ B B₀ χ : ℝ}
open MatrixDetection
open CocycleDrop
theorem drop (s : Source c S D L R σ U)
    (u : x₀ ∈ R^(c.z^80)) (w : σ x₀ ≠ 1)
    (q : i+moves c.t ≤ T)
    (r : c.z ≤ n) (t : n ≤ c.z^2) (l : c.p^4+c.p^4*m ≤ n)
    (b : Cocycle U b₀) (p : 0 ≤ B) (g : Capture c (ball R x₀ T) U b₀ n B) :
    ∃ z ∈ (ball R x₀ (moves c.t))^(c.p^4), σ z ≠ 1 ∧
      ∀ y ∈ (ball R z i)^m, ‖b₀ y‖ ≤ (M c)⁻¹*B := by
  have h := s.sized
  have a := s.ground.first
  have d := local_set s.ground u w le_rfl (c.active.trans (c.pads (by decide)))
  have j := s.tests _ d 840000 2500000 (by norm_num) (by norm_num) (by norm_num)
  rw [←h.small] at j
  have v := s.ground.bracket d (pow_pos ((by decide : 0 < 16).trans_le c.start) 3)
    ((Nat.pow_le_pow_left (c.small.trans c.base) _).trans (c.up (by decide)))
  have k := admissible h r
  obtain ⟨x,e,o,f⟩ := QuietBrackets.small d.alpha v
    (c.moves_le.trans (Nat.le_self_pow (by decide) _)) c.spin c.start k.1 k.2 j
  have y := range h r t
  have p₀ : 0 ≤ angle c n := by have := mp c;unfold angle;positivity
  have e₀ : 0 ≤ error c n := by have := mp c;unfold error;positivity
  obtain ⟨z,z₀,l₀,sub,d₀⟩ := CocycleDrop.supply a e o v q (spin c) p₀ le_rfl e₀ f y.1 y.2
  refine ⟨z,z₀,l₀,fun y hy => ?_⟩
  have e := pow_subset_pow_left sub hy
  rw [←pow_mul] at e
  have := mp c
  exact (g.cost y ((letters a).pad e ((Nat.le_add_left ..).trans l))
    (m*(4*(error c n*(M c*B)))) (by positivity)
    (fun _ h => CocycleDrop.product (letters a) b g.bound sub (d₀ _ h) l hy)).trans
      (paid c l p)
end Growth.Prescription
end

/- Growth project. The integral of the coordinates of a support function in rotated bases.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.RotationIntegral
open Finset Module MeasureTheory TopologicalSpace MeasureTheory.Measure
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 1220000
set_option maxRecDepth 2200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u v : E} {r t : ℝ} {f : E → ℝ}
abbrev GroupOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  unitary (E →L[ℝ] E)

theorem compact : CompactSpace (GroupOf E) := by
  have h : IsClosed (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) := by
    let f (x : E →L[ℝ] E) := (star x*x,x*star x)
    have e : f ⁻¹' {(1,1)} = (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) := by
      ext g
      simp [f,Unitary.mem_iff]
    rw [←e]
    exact isClosed_singleton.preimage (by unfold f;fun_prop)
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) h
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  exact (Unitary.norm_map (⟨x,hx⟩ : GroupOf E) v).le.trans (one_mul _).symm.le

theorem group : IsTopologicalGroup (GroupOf E) := by
  have : ContinuousInv (GroupOf E) := by
    constructor
    exact continuous_induced_rng.mpr (continuous_subtype_val.star)
  constructor

abbrev Basis (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := OrthonormalBasis (Fin (finrank ℝ E)) ℝ E

def terms (b : Basis E) (f : E → ℝ) (g : GroupOf E) :=
  ∑ i, f (g.val (b i)) • g.val (b i)

theorem acts (b : Basis E) (g : GroupOf E) (v : E) :
    terms b (fun x => ⟪x,v⟫) g = v :=
  (b.map (Unitary.linearIsometryEquiv g)).sum_repr' v

theorem continuous (b : Basis E) (h : Continuous f) :
    Continuous (terms b f) := by
  unfold terms
  exact continuous_finsetSum _ (fun _ _ =>
    (h.comp (continuous_subtype_val.clm_apply continuous_const)).smul
      (continuous_subtype_val.clm_apply continuous_const))
end Growth.RotationIntegral
end
@[expose] public noncomputable section
namespace Growth.RotationIntegral
open Finset Module MeasureTheory TopologicalSpace MeasureTheory.Measure
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 1220000
set_option maxRecDepth 2200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u v : E} {r t : ℝ} {f : E → ℝ}
theorem cost (b : Basis E) (g : GroupOf E) {h : E → ℝ}
    (d : ∀ x, ‖x‖ = 1 → |f x-h x| ≤ r) :
    ‖terms b f g - terms b h g‖ ≤ finrank ℝ E * r := by
  unfold terms
  rw [←sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have v := calc
    ∑ i, ‖f (g.val (b i)) • g.val (b i)-h (g.val (b i)) • g.val (b i)‖ ≤
        ∑ _i : Fin (finrank ℝ E), r := by
      apply sum_le_sum
      intro i _
      have y : ‖g.val (b i)‖ = 1 := (Unitary.norm_map g _).trans (b.norm_eq_one i)
      rw [←sub_smul,norm_smul,Real.norm_eq_abs,y,mul_one]
      exact d _ y
    _ = finrank ℝ E * r := by simp
  exact v

theorem shifted (b : Basis E) (g a : GroupOf E) :
    terms b f (a*g) = a.val (terms b (fun x => f (a.val x)) g) := by
  rw [terms,terms,_root_.map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

theorem average (v : E) (h : Continuous f)
    (d : ∀ x, ‖x‖ = 1 → |f x-⟪x,v⟫| ≤ r) :
    ∃ v' : E, ‖v'-v‖ ≤ finrank ℝ E * r ∧
      ∀ (O : E ≃ₗᵢ[ℝ] E) (t : ℝ), (∀ x, ‖x‖ = 1 → |f x-f (O x)| ≤ t) →
        ‖O v'-v'‖ ≤ finrank ℝ E*t := by
  have := compact (E:=E)
  have := group (E:=E)
  let b := stdOrthonormalBasis ℝ E
  let I : PositiveCompacts (GroupOf E) := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  borelize ↥(GroupOf E)
  let μ := haarMeasure I
  have : IsProbabilityMeasure μ := ⟨haarMeasure_self (K₀:=I)⟩
  have int : Integrable (terms b f) μ := by
    rw [←integrableOn_univ]
    exact (continuous b h).continuousOn.integrableOn_compact isCompact_univ
  have q (p : GroupOf E → E) (s : ℝ) (a : ∀ g, ‖p g‖ ≤ s) :
      ‖∫ g, p g ∂μ‖ ≤ s := by
    simpa using norm_integral_le_of_norm_le_const (μ:=μ) (Filter.Eventually.of_forall a)
  refine ⟨∫ g, terms b f g ∂μ,?_,?_⟩
  · have e : (∫ _g : GroupOf E, v ∂μ) = v := by simp
    nth_rw 1 [←e]
    rw [←integral_sub int (integrable_const _)]
    exact q _ _ (fun g => by simpa only [acts] using cost b g d)
  intro O t y
  let a : GroupOf E := Unitary.linearIsometryEquiv.symm O
  change ‖a.val (∫ g, terms b f g ∂μ) - _‖ ≤ _
  rw [←a.val.integral_comp_comm int,←integral_mul_left_eq_self (terms b f) a]
  have e : Integrable (fun g => terms b f (a*g)) μ := by
    rw [←integrableOn_univ]
    exact ((continuous b h).comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
      isCompact_univ
  rw [←integral_sub (a.val.integrable_comp int) e]
  apply q
  intro g
  rw [shifted,←map_sub,Unitary.norm_map]
  exact cost b g y
end Growth.RotationIntegral
end

/- Growth project. Averaging on a rectangle of two word balls.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.WordIntegral
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset Module
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 1120000
set_option maxRecDepth 2200
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Γ →* Rot E} {v z : E} {k n i j : ℕ} {r t : ℝ}
  {x : Γ} {C X Y : Finset Γ}
open FrameImprovement (double)
structure Board (U : Γ →* Rot E) (v : E) (k n : ℕ) (r : ℝ) where
  sets : ℕ → ℕ → Finset Γ
  point : ∀ i j, 1 ∈ sets i j
  short : ∀ i ≤ k, ∀ j ≤ n, ∀ g ∈ sets i j, ‖U g v-v‖ ≤ r
  rows : 0 < k
  cols : 0 < n

def flip (p : Board U v k n r) : Board U v n k r :=
  ⟨fun j i => p.sets i j,fun _ _ => p.point ..,
    fun _ h _ q => p.short _ q _ h,p.cols,p.rows⟩

def support (p : Board U v k n r) (i j : ℕ) (x : E) :=
  (p.sets i j).sup' ⟨1,p.point i j⟩ (fun y => ⟪x,U y v⟫)

def mean (p : Board U v k n r) (x : E) :=
  (∑ j ∈ range n, ∑ i ∈ range k, support p i j x) / ((k:ℝ)*n)

def Shift (p : Board U v k n r) (x : Γ) :=
  ∀ i < k, ∀ j < n, ∀ y ∈ p.sets i j, x*y ∈ p.sets (i+1) j

theorem continuous (p : Board U v k n r) : Continuous (mean p) := by
  unfold mean
  apply Continuous.div_const
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro i _
  exact Continuous.finset_sup'_apply _ (f:=fun y x => ⟪x,U y v⟫)
    (fun _ _ => continuous_id.inner continuous_const)

theorem limits (p : Board U v k n r) (a : i ≤ k) (b : j ≤ n) (s : ‖z‖ = 1) :
    ⟪z,v⟫ ≤ support p i j z ∧ support p i j z ≤ ⟪z,v⟫ + r := by
  constructor
  · have h := le_sup' (fun y => ⟪z,U y v⟫) (p.point i j)
    rw [map_one] at h
    exact h
  refine sup'_le _ _ (fun y hy => ?_)
  rw [add_comm,←sub_le_iff_le_add,←inner_sub_right]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm ..)).trans
    (by rw [s,one_mul];exact p.short i a j b y hy)

theorem transpose (p : Board U v k n r) : mean (flip p) = mean p := by
  funext z
  unfold mean
  rw [sum_comm,mul_comm]
  rfl
end Growth.WordIntegral
end
@[expose] public noncomputable section
namespace Growth.WordIntegral
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset Module
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 1120000
set_option maxRecDepth 2200
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Γ →* Rot E} {v z : E} {k n i j : ℕ} {r t : ℝ}
  {x : Γ} {C X Y : Finset Γ}
open FrameImprovement (double)
theorem close (p : Board U v k n r) (s : ‖z‖ = 1) :
    |mean p z-⟪z,v⟫| ≤ r := by
  have a := p.rows
  have b := p.cols
  have w : 0 < (k:ℝ)*n := by positivity
  have t (j) (u : j ∈ range n) (i) (e : i ∈ range k) :=
    limits p (mem_range.mp e).le (mem_range.mp u).le s
  have f := sum_le_sum fun j u => sum_le_sum fun i e => (t j u i e).1
  have g := sum_le_sum fun j u => sum_le_sum fun i e => (t j u i e).2
  simp only [sum_const,card_range,nsmul_eq_mul] at f g
  have d : ⟪z,v⟫ ≤ mean p z := by
    rw [mean,le_div_iff₀ w]
    exact le_trans (le_of_eq (by ring)) f
  rw [abs_of_nonneg (sub_nonneg.mpr d),sub_le_iff_le_add,mean,div_le_iff₀ w]
  exact g.trans_eq (by ring)

theorem increase (p : Board U v k n r) (s : Shift p x⁻¹) (u : i < k) (a : j < n) :
    support p i j (U x z) ≤ support p (i+1) j z := by
  refine sup'_le _ _ fun y m => ?_
  apply le_trans _ (le_sup' (fun b => ⟪z,U b v⟫) (s i u j a y m))
  apply le_of_eq
  rw [←(U x).inner_map_map z, double,mul_inv_cancel_left]

theorem gain (p : Board U v k n r) (s : Shift p x⁻¹) (u : ‖z‖ = 1) :
    mean p (U x z)-mean p z ≤ r/k := by
  have a := p.rows
  have b := p.cols
  rw [mean,mean,←sub_div,div_le_iff₀ (by positivity),←sum_sub_distrib]
  apply le_trans (b:=∑ _j ∈ range n, r)
  · apply sum_le_sum
    intro j e
    rw [←sum_sub_distrib]
    have l := mem_range.mp e
    apply le_trans (b:=∑ i ∈ range k, (support p (i+1) j z-support p i j z))
    · exact sum_le_sum fun _ h => sub_le_sub (increase p s (mem_range.mp h) l) le_rfl
    rw [sum_range_sub (fun i => support p i j z)]
    exact (sub_le_sub (limits p le_rfl l.le u).2 (limits p (Nat.zero_le _) l.le u).1).trans_eq
      (by ring)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

theorem balanced (p : Board U v k n r) (s : Shift p x) (q : Shift p x⁻¹) (u : ‖z‖ = 1) :
    |mean p z-mean p (U x z)| ≤ r/k := by
  rw [abs_sub_le_iff]
  have t := gain (x:=x⁻¹) p (by simpa using s) ((U x).norm_map _ |>.trans u)
  rw [double,inv_mul_cancel,map_one] at t
  exact ⟨t,gain p q u⟩
end Growth.WordIntegral
end
@[expose] public noncomputable section
namespace Growth.WordIntegral
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset Module
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 1120000
set_option maxRecDepth 2200
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Γ →* Rot E} {v z : E} {k n i j : ℕ} {r t : ℝ}
  {x : Γ} {C X Y : Finset Γ}
open FrameImprovement (double)
def Moves (U : Γ →* Rot E) (X : Finset Γ) (v : E) (r : ℝ) :=
  ∀ g ∈ X, ‖U g v-v‖ ≤ r

def Carries (C X Y : Finset Γ) (k : ℕ) :=
  ∀ g ∈ C^k, ∀ s ∈ Y, g⁻¹*s*g ∈ X

theorem rectangle [FiniteDimensional ℝ E] (l : Alphabet C) (a : Alphabet X)
    (d : Alphabet Y) (p : Carries C X Y k) (b : 0 < k) (e : 0 < n)
    (s : Moves U (C^k*X^n) v r) :
    ∃ w, ‖w-v‖ ≤ finrank ℝ E*r ∧ Moves U C w (finrank ℝ E*(r/k)) ∧
      Moves U Y w (finrank ℝ E*(r/n)) := by
  let m : Board U v k n r :=
    { sets := fun i j => C^i*X^j
      point := fun _ _ => mem_mul.mpr
        ⟨1,one_mem_pow l.unit,1,one_mem_pow a.unit,one_mul _⟩
      short := by
        intro i u j t g h
        obtain ⟨y,y₀,z,z₀,rfl⟩ := mem_mul.mp h
        exact s _ (mem_mul.mpr ⟨y,l.pad y₀ u,z,a.pad z₀ t,rfl⟩)
      rows := b
      cols := e }
  have row (x) (h : x ∈ C) : Shift m x := by
    intro i _ j _ y hy
    obtain ⟨g,u,z,t,rfl⟩ := mem_mul.mp hy
    exact mem_mul.mpr ⟨x*g,by rw [pow_succ'];exact mul_mem_mul h u,z,t,mul_assoc ..⟩
  have col (x) (h : x ∈ Y) : Shift (flip m) x := by
    intro j _ i r y hy
    obtain ⟨g,u,z,t,rfl⟩ := mem_mul.mp hy
    have w := p g (l.pad u r.le) x h
    exact mem_mul.mpr ⟨g,u,(g⁻¹*x*g)*z,by rw [pow_succ'];exact mul_mem_mul w t,by group⟩
  obtain ⟨v',q,o⟩ := RotationIntegral.average v (continuous m) (fun _ hz => close m hz)
  refine ⟨v',q,fun x h => o _ _ (fun _ hz => balanced m (row x h) (row _ (l.inv _ h)) hz),?_⟩
  intro x h
  apply o
  intro z u
  rw [←transpose m]
  exact balanced _ (col x h) (col _ (d.inv _ h)) u
end Growth.WordIntegral
end

/- Growth project. Smoothing commutators at two word lengths.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TensorBoard
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset Module
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 1120000
set_option maxRecDepth 2200
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Γ →* Rot E} {v z : E} {k n i j : ℕ} {r t : ℝ}
  {x : Γ} {C X Y : Finset Γ}
open FrameImprovement (double)
open BGT.Gap.Power.Rotations.Sketch
open WordIntegral FrameRows CornerBounds ContinuousLinearMap TensorProduct
variable [FiniteDimensional ℝ E] {D N : E →L[ℝ] E} {M : Rot E} {w : E ⊗[ℝ] E}
  {h δ ε K : ℝ} {g : Γ} {P H Q : Submodule ℝ E}
def action (U : Γ →* Rot E) : Γ →* Rot (E ⊗[ℝ] E) where
  toFun g := congrIsometry (U g) (U g)
  map_one' := by
    rw [map_one]
    apply LinearIsometryEquiv.ext
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y a b => rw [map_add,map_add,a,b]
  map_mul' g h := by
    rw [map_mul]
    apply LinearIsometryEquiv.ext
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y a b => rw [map_add,map_add,a,b]

theorem amount (U : Γ →* Rot E) (g : Γ) (w : E ⊗[ℝ] E) :
    ‖mat (action U g w-w)‖ = commError (mat w) (U g) := by
  rw [map_sub,commError_as_conjugate,norm_sub_rev]
  exact congrArg (fun x => ‖mat w-x‖) (mat_act (U g) w)

theorem moves (s : commError D (U g) ≤ δ) (d : (finrank ℝ E:ℝ) ≤ K^2) (a : 0 ≤ K) :
    ‖action U g (vec D) - vec D‖ ≤ K*δ := by
  have v : ‖mat (action U g (vec D) - vec D)‖ ≤ δ := by
    rw [amount,mat_vec]
    exact s
  have b := (norm_nonneg _).trans v
  apply le_of_sq_le_sq _ (mul_nonneg a b)
  rw [mul_pow]
  have z := (vec_bound _).trans
    (mul_le_mul d (pow_le_pow_left₀ (norm_nonneg _) v 2) (sq_nonneg _) (sq_nonneg _))
  rwa [vec_mat] at z

omit [FiniteDimensional ℝ E] in
theorem joined (p : commError D (U g) ≤ δ) (q : commError D (U x) ≤ ε) :
    commError D (U (g*x)) ≤ δ+ε := by
  rw [map_mul,commError_as_conjugate]
  change ‖D-act (U g*U x) D‖ ≤ _
  rw [act_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub D (act (U g) D) _).trans (add_le_add ?_ ?_)
  · rw [commError_as_conjugate] at p
    exact p
  rw [act_isometry]
  rw [commError_as_conjugate] at q
  exact q
end Growth.TensorBoard
end
@[expose] public noncomputable section
namespace Growth.TensorBoard
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset Module
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 1120000
set_option maxRecDepth 2200
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Γ →* Rot E} {v z : E} {k n i j : ℕ} {r t : ℝ}
  {x : Γ} {C X Y : Finset Γ}
open FrameImprovement (double)
open BGT.Gap.Power.Rotations.Sketch
open WordIntegral FrameRows CornerBounds ContinuousLinearMap TensorProduct
variable [FiniteDimensional ℝ E] {D N : E →L[ℝ] E} {M : Rot E} {w : E ⊗[ℝ] E}
  {h δ ε K : ℝ} {g : Γ} {P H Q : Submodule ℝ E}
theorem recover (p : Moves (action U) X w r) :
    Stays U (mat w) X r := by
  intro g u
  rw [←amount]
  exact (mat_op _).trans (p _ u)

theorem average (l : Alphabet C) (a : Alphabet X)
    (b : Alphabet Y) (p : Carries C X Y k) (f : 0 < k) (e : 0 < n)
    (u : Stays U D (C^k) δ) (v : Stays U D (X^n) δ)
    (d : (finrank ℝ E:ℝ) ≤ K) (q : 1 ≤ K) (s : 0 ≤ δ) :
    ∃ T : E →L[ℝ] E, ‖T-D‖ ≤ 2*K^3*δ ∧
      Stays U T C (2*K^3*δ/k) ∧ Stays U T Y (2*K^3*δ/n) := by
  have r := d.trans (le_self_pow₀ q (by decide : 2 ≠ 0))
  have y := (Nat.cast_nonneg _).trans d
  have j : Moves (action U) (C^k*X^n) (vec D) (K*(δ+δ)) := by
    intro g h
    obtain ⟨x,m,z,w,rfl⟩ := mem_mul.mp h
    exact moves (joined (u x m) (v z w)) r y
  obtain ⟨w,h,t,g⟩ := rectangle l a b p f e j
  rw [FrameRows.size,Nat.cast_pow] at h t g
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) d 2)
    (show 0 ≤ K*(δ+δ) by positivity)
  have o := z.trans_eq (show K^2*(K*(δ+δ)) = 2*K^3*δ by ring)
  refine ⟨mat w,?_,QuietBrackets.Stays.up (recover t) ?_,QuietBrackets.Stays.up (recover g) ?_⟩
  · have x := (mat_op _).trans (h.trans o)
    rwa [map_sub,mat_vec] at x
  · rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right o (Nat.cast_nonneg _)
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right o (Nat.cast_nonneg _)

theorem single (a : Alphabet X) (e : 0 < n)
    (v : Stays U D (X^n) δ)
    (d : (finrank ℝ E:ℝ) ≤ K) (q : 1 ≤ K) (s : 0 ≤ δ) :
    ∃ T : E →L[ℝ] E, ‖T-D‖ ≤ 2*K^3*δ ∧ Stays U T X (2*K^3*δ/n) := by
  have b : Alphabet (1 : Finset Γ) := by
    constructor
    · simp
    intro x h
    simp only [mem_one] at h
    simp [h]
  have k : Stays U D ((1 : Finset Γ)^1) δ := by
    intro x h
    simp only [pow_one,mem_one] at h
    simp [h,commError,s]
  have p : Carries 1 X X 1 := by
    intro x h g j
    simp only [pow_one,mem_one] at h
    simpa only [h,inv_one,one_mul,mul_one] using j
  obtain ⟨T,t,_,y⟩ := average b a a p (by decide) e k v d q s
  exact ⟨T,t,y⟩
end Growth.TensorBoard
end

/- Growth project. A rank-preserving cut after compression.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.RoundInside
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
theorem perp (P : Submodule ℝ E) : Pᗮ.starProjection = 1-P.starProjection := by
  ext x
  exact starProjection_orthogonal_val x

theorem increasing (h : ‖P.starProjection-Q.starProjection‖ < 1) :
    finrank ℝ P ≤ finrank ℝ Q := by
  let T := Q.orthogonalProjectionOnto.toLinearMap.comp P.subtype
  have i : Function.Injective T := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro y p
    have t : Q.starProjection (y:E) = 0 := congrArg (fun z : Q => (z:E)) p
    by_contra e
    have w : 0 < ‖(y:E)‖ := by exact norm_pos_iff.mpr (by simpa using e)
    have a := (P.starProjection-Q.starProjection).le_opNorm (y:E)
    rw [sub_apply,starProjection_eq_self_iff.mpr y.property,t,sub_zero] at a
    exact (mul_lt_of_lt_one_left w h).not_ge a
  exact LinearMap.finrank_le_finrank_of_injective i

theorem equal (h : ‖P.starProjection-Q.starProjection‖ < 1) :
    finrank ℝ P = finrank ℝ Q :=
  Nat.le_antisymm (increasing h) (increasing (by rw [norm_sub_rev];exact h))

def gram (D : E →L[ℝ] E) := adjoint D * D

theorem positive (D : E →L[ℝ] E) (v : E) : quad v (gram D) = ‖D v‖^2 := by
  change ⟪adjoint D (D v),v⟫ = _
  rw [D.adjoint_inner_left,real_inner_self_eq_norm_sq]

theorem choose (D : E →L[ℝ] E) (H : Submodule ℝ E) (p : 0 < γ) (l : γ ≤ 1) :
    ∃ (Q : Submodule ℝ E) (B : E →L[ℝ] E), Q ≤ H ∧
        Cut (gram (D*H.starProjection)) γ Q B := by
  obtain ⟨Q,B,c⟩ := BottomTrace.cut (C:=gram (D*H.starProjection))
    (by rw [gram,transpose_mul,adjoint_adjoint]) p l (fun v => by rw [positive];positivity)
  refine ⟨Q,B,?_,c⟩
  rw [←Submodule.orthogonal_orthogonal H]
  intro v e
  rw [Submodule.mem_orthogonal']
  intro x t
  have f := c.floor x
  rw [positive,mul_apply_eq_comp,(H.starProjection_apply_eq_zero_iff).mpr t,map_zero,norm_zero,
    zero_pow (by decide)] at f
  have z : Q.starProjection x = 0 := norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq (by
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact nonpos_of_mul_nonpos_right f p) le_rfl) (norm_nonneg _))
  nth_rw 1 [←starProjection_eq_self_iff.mpr e]
  rw [inner_starProjection_left_eq_right,z,inner_zero_right]
end Growth.RoundInside
end
@[expose] public noncomputable section
namespace Growth.RoundInside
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
theorem both_sides (a : ‖D-P.starProjection‖ ≤ δ) (b : ‖D‖ ≤ 2) :
    ‖gram D-P.starProjection‖ ≤ 3*δ := by
  have e : ‖adjoint D-P.starProjection‖ ≤ δ := by
    simpa only [map_sub,proj_adj] using (adjoint.norm_map (D-P.starProjection)).trans_le a
  have c : gram D-P.starProjection = (adjoint D-P.starProjection)*D+
      P.starProjection*(D-P.starProjection) := by
    rw [gram,sub_mul,mul_sub,(QuietBrackets.screen P).idem]
    abel
  have p := (norm_nonneg _).trans a
  rw [c]
  exact (norm_add_le ..).trans ((add_le_add
    ((norm_mul_le ..).trans (mul_le_mul e b (norm_nonneg _) p))
    ((norm_mul_le ..).trans (mul_le_mul P.starProjection_norm_le a (norm_nonneg _)
      (by norm_num)))).trans_eq (by ring))

theorem compress (a : ‖T-P.starProjection‖ ≤ δ)
    (b : ‖P.starProjection*Hᗮ.starProjection‖ ≤ ρ) :
    ‖T*H.starProjection-P.starProjection‖ ≤ δ+ρ := by
  rw [perp] at b
  rw [show T*H.starProjection-P.starProjection =
    (T-P.starProjection)*H.starProjection-P.starProjection*(1-H.starProjection) by noncomm_ring]
  exact (norm_sub_le ..).trans (add_le_add ((norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) H.starProjection_norm_le).trans a)) b)

theorem gap (e : HighCut D Q B γ) (p : ‖D-P.starProjection‖ ≤ ε) :
    ‖Q.starProjection-P.starProjection‖ ≤ ε*γ⁻¹*γ⁻¹ + (ε+finrank ℝ E*γ) := by
  have a : ‖Pᗮ.starProjection*D‖ ≤ ε := by
    have u : Pᗮ.starProjection*(D-P.starProjection) = Pᗮ.starProjection*D := by
      rw [mul_sub,perp,sub_mul (1 : E →L[ℝ] E) _ P.starProjection,one_mul,
        (QuietBrackets.screen P).idem,sub_self,sub_zero]
    rw [←u]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      Pᗮ.starProjection_norm_le).trans p)
  have b : ‖P.starProjection*Qᗮ.starProjection‖ ≤ ε+finrank ℝ E*γ := by
    rw [show P.starProjection*Qᗮ.starProjection =
        (P.starProjection-D)*Qᗮ.starProjection+D*Qᗮ.starProjection by noncomm_ring]
    refine (norm_add_le ..).trans (add_le_add ?_ e.lower)
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
      Qᗮ.starProjection_norm_le).trans (by rw [norm_sub_rev];exact p))
  rw [show Q.starProjection-P.starProjection =
    Pᗮ.starProjection*Q.starProjection-P.starProjection*Qᗮ.starProjection by
      rw [perp,perp];noncomm_ring]
  exact (norm_sub_le ..).trans (add_le_add (AveragedLine.through e a) b)
end Growth.RoundInside
end
@[expose] public noncomputable section
namespace Growth.RoundInside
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
theorem motion (e : HighCut (gram (T*H.starProjection)) Q B γ)
    (n : ‖T‖ ≤ 2) (p : commError H.starProjection M ≤ η)
    (q : commError T M ≤ ε) :
    commError Q.starProjection M ≤ (finrank ℝ E:ℝ)^2*(γ⁻¹*(4*(2*η+ε))) := by
  have d := commError_mul q p n H.starProjection_norm_le
  rw [mul_one] at d
  have j := (norm_mul_le T H.starProjection).trans
    ((mul_le_of_le_one_right (norm_nonneg _) H.starProjection_norm_le).trans n)
  have f := commError_mul ((commError_adjoint _ _).le.trans d) d
    ((adjoint.norm_map _).le.trans j) j
  have t := (norm_nonneg _).trans e.bound
  apply (e.proj _).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (f.trans_eq (by ring)) t) (sq_nonneg _)

theorem project (a : ‖T-P.starProjection‖ ≤ δ)
    (b : ‖P.starProjection*Hᗮ.starProjection‖ ≤ ρ)
    (u : δ ≤ 1) (p : 0 < γ) (q : γ ≤ 1)
    (z : 3*(δ+ρ)*γ⁻¹*γ⁻¹ + (3*(δ+ρ)+finrank ℝ E*γ) ≤ t) (l : t < 1) :
    ∃ Q ≤ H, finrank ℝ Q = finrank ℝ P ∧ ‖Q.starProjection-P.starProjection‖ ≤ t ∧
      ∀ (M : Rot E) (η ε : ℝ), commError H.starProjection M ≤ η → commError T M ≤ ε →
        commError Q.starProjection M ≤ (finrank ℝ E:ℝ)^2*(γ⁻¹*(4*(2*η+ε))) := by
  have y : ‖T‖ ≤ 2 :=
    (norm_le_norm_sub_add _ _).trans ((add_le_add (a.trans u)
      P.starProjection_norm_le).trans_eq (by norm_num))
  have g := both_sides (compress a b) ((norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) H.starProjection_norm_le).trans y))
  obtain ⟨Q,B,h,c⟩ := choose T H p q
  have r := (gap c.toHighCut g).trans z
  exact ⟨Q,h,equal (r.trans_lt l),r,fun _ _ _ => motion c.toHighCut y⟩
end Growth.RoundInside
end

/- Growth project. Rank-preserving smoothing on one or two families.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.WordSmoothing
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
open RoundInside
variable {a b s : ℝ}
abbrev per (a : ℝ) (n : ℕ) := a⁻¹/(n:ℝ)

structure Scales (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K a : ℝ) : Prop where
  dim : (finrank ℝ E:ℝ) ≤ K
  size : 100 ≤ K
  large : K^1000 ≤ a

theorem Scales.one (s : Scales E K a) : 1 ≤ K := by linarith only [s.size]
theorem Scales.pos (s : Scales E K a) : 0 < K := zero_lt_one.trans_le s.one
theorem Scales.limit (s : Scales E K a) : 1 ≤ a := (one_le_pow₀ s.one).trans s.large
theorem Scales.lower (s : Scales E K a) : 0 < a := zero_lt_one.trans_le s.limit
end Growth.WordSmoothing
end
@[expose] public noncomputable section
namespace Growth.WordSmoothing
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
open RoundInside
variable {a b s : ℝ}
abbrev err (K a : ℝ) := 2*K^3*(a^2)⁻¹

theorem Scales.small (s : Scales E K a) : err K a ≤ (K^100)⁻¹ := by
  have p := s.pos
  have q := s.lower
  rw [err,mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply le_trans _ (le_self_pow₀ s.limit (by decide : 2 ≠ 0))
  apply le_trans _ s.large
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 2 ≤ K by linarith only [s.size]) (pow_nonneg p.le _)) (pow_nonneg p.le _))
  rw [←pow_succ',←pow_add]
  exact pow_le_pow_right₀ s.one (by decide)

theorem Scales.enough (s : Scales E K a) :
    3*(err K a+(K^100)⁻¹)*((K^20)⁻¹)⁻¹*((K^20)⁻¹)⁻¹+
      (3*(err K a+(K^100)⁻¹)+finrank ℝ E*(K^20)⁻¹) ≤ (K^10)⁻¹ := by
  have p := s.pos
  rw [inv_inv]
  apply le_trans (b:=3*((K^100)⁻¹+(K^100)⁻¹)*K^20*K^20+
    (3*((K^100)⁻¹+(K^100)⁻¹)+K*(K^20)⁻¹))
  · have x := s.small
    have y := s.dim
    gcongr
  have x : (K^100)⁻¹ ≤ (K^19)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ s.one (by decide))
  have y : (K^60)⁻¹ ≤ (K^19)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ s.one (by decide))
  have z : 13*(K^19)⁻¹ ≤ (K^10)⁻¹ := by
    rw [mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right (show 13 ≤ K by linarith only [s.size])
      (pow_nonneg p.le _))
    rw [←pow_succ']
    exact pow_le_pow_right₀ s.one (by decide)
  rw [show 3*((K^100)⁻¹+(K^100)⁻¹)*K^20*K^20 = 6*(K^60)⁻¹ by field_simp;ring,
    show K*(K^20)⁻¹ = (K^19)⁻¹ by field_simp]
  linarith only [x,y,z]

theorem Scales.e (s : Scales E K a) : (K^10)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ ((show 1 < K by linarith only [s.size]).trans_le
    (le_self_pow₀ s.one (by decide)))
end Growth.WordSmoothing
end
@[expose] public noncomputable section
namespace Growth.WordSmoothing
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
open RoundInside
variable {a b s : ℝ}
theorem Scales.pay (s : Scales E K a) (n : ℕ) :
    (finrank ℝ E:ℝ)^2*(((K^20)⁻¹)⁻¹*(4*(2*per (a^2) n+err K a/n))) ≤ per a n := by
  have p := s.pos
  have q := s.lower
  have z := pow_le_pow_left₀ (Nat.cast_nonneg _) s.dim 2
  rw [inv_inv,per,per,err]
  apply le_trans (mul_le_mul_of_nonneg_right z (by positivity))
  simp only [←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have x : 2 + 2*K^3 ≤ K^4 := by
    have t := mul_le_mul_of_nonneg_right s.size (pow_nonneg p.le 3)
    rw [pow_succ' K 3]
    linarith only [t,one_le_pow₀ (n:=3) s.one]
  rw [←add_mul,←mul_assoc,←mul_assoc,←mul_assoc,mul_inv_le_iff₀ (by positivity),
    inv_mul_eq_div,show a^2/a=a by field_simp]
  apply le_trans _ s.large
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (show 4 ≤ K by linarith only [s.size]) (by positivity)) x (by positivity) (by positivity))
  rw [←pow_add,←pow_succ,←pow_add]
  exact pow_le_pow_right₀ s.one (by decide)

theorem Scales.improve (s : Scales E K a)
    (r : ‖T-P.starProjection‖ ≤ err K a)
    (h : ‖P.starProjection*Hᗮ.starProjection‖ ≤ (K^100)⁻¹) :
    ∃ Q ≤ H, finrank ℝ Q = finrank ℝ P ∧ ‖Q.starProjection-P.starProjection‖ ≤ (K^10)⁻¹ ∧
      ∀ (M : Rot E) (n : ℕ), commError H.starProjection M ≤ per (a^2) n →
        commError T M ≤ err K a/n → commError Q.starProjection M ≤ per a n := by
  have y := s.pos
  obtain ⟨Q,b,c,d,e⟩ := project r h
    (s.small.trans (inv_le_one_of_one_le₀ (one_le_pow₀ s.one)))
    (inv_pos.mpr (pow_pos y 20)) (inv_le_one_of_one_le₀ (one_le_pow₀ s.one)) s.enough s.e
  exact ⟨Q,b,c,d,fun M n u v => (e M _ _ u v).trans (s.pay n)⟩
end Growth.WordSmoothing
end
@[expose] public noncomputable section
namespace Growth.WordSmoothing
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
open RoundInside
variable {a b s : ℝ}
theorem smooth (s : Scales E K a) (l : Alphabet X) (b : 0 < n)
    (u : Stays U P.starProjection (X^n) (a^2)⁻¹)
    (v : Stays U H.starProjection X (per (a^2) n))
    (h : ‖P.starProjection*Hᗮ.starProjection‖ ≤ (K^100)⁻¹) :
    ∃ Q ≤ H, finrank ℝ Q = finrank ℝ P ∧ ‖Q.starProjection-P.starProjection‖ ≤ (K^10)⁻¹ ∧
      Stays U Q.starProjection X (per a n) := by
  obtain ⟨T,r,e⟩ := TensorBoard.single l b u s.dim s.one (by positivity)
  obtain ⟨Q,j,k,t,p⟩ := s.improve r h
  exact ⟨Q,j,k,t,fun x m => p _ _ (v x m) (e x m)⟩

theorem split (s : Scales E K a) (l : Alphabet C) (b : Alphabet X)
    (d : Alphabet Y) (f : Carries C X Y k) (p : 0 < k) (q : 0 < n)
    (u : Stays U P.starProjection (C^k) (a^2)⁻¹)
    (v : Stays U P.starProjection (X^n) (a^2)⁻¹)
    (h : Stays U H.starProjection C (per (a^2) k))
    (w : Stays U H.starProjection Y (per (a^2) n)) (j : P ≤ H) :
    ∃ Q ≤ H, finrank ℝ Q = finrank ℝ P ∧ Stays U Q.starProjection C (per a k) ∧
      Stays U Q.starProjection Y (per a n) := by
  obtain ⟨T,r,g,e⟩ := TensorBoard.average l b d f p q u v s.dim s.one (by positivity)
  have i : P.starProjection*Hᗮ.starProjection = 0 := by
    ext x
    apply (P.starProjection_apply_eq_zero_iff).mpr
    exact orthogonal_le j (Hᗮ.starProjection_apply_mem x)
  have y := s.pos
  obtain ⟨Q,z,c,_,a⟩ := s.improve (H:=H) r (by rw [i,norm_zero];positivity)
  exact ⟨Q,z,c,fun x m => a _ _ (h x m) (g x m),fun x m => a _ _ (w x m) (e x m)⟩
end Growth.WordSmoothing
end

/- Growth project. Averaging the fixed projection over the original alphabet.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LargerFixed
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
open AveragedLine
theorem retain (H Q : Submodule ℝ E) :
    ‖H.starProjection*Q.starProjection‖^2 ≤ MeanAction.fee Q H.starProjection := by
  have e (A : E →L[ℝ] E) : ‖A‖^2 ≤ realTr (adjoint A*A) := by
    have t := mat_op (vec A)
    rw [mat_vec] at t
    rw [←vec_square]
    exact pow_le_pow_left₀ (norm_nonneg _) t _
  apply (e _).trans_eq
  change _ = realTr (H.starProjection*Q.starProjection)
  rw [transpose_mul,proj_adj,proj_adj,
    show Q.starProjection*H.starProjection*(H.starProjection*Q.starProjection) =
        Q.starProjection*(H.starProjection*Q.starProjection) by
      rw [←mul_assoc,mul_assoc Q.starProjection,(QuietBrackets.screen H).idem,mul_assoc],
    realTr_comm, mul_assoc,(QuietBrackets.screen Q).idem]

theorem carry_space (d : Fixed (fun i => U (f i)) H.starProjection C a)
    (c : Cut C g P B) (p : 0 < a) (q : a ≤ 1)
    (m : ∀ i, f i ∈ R) (o : (1:Γ) ∈ R)
    (h : ‖N‖ ≤ 2) (l : 0 ≤ x) (r : ∀ y ∈ R^n, ‖N*op (U y)*H.starProjection‖ ≤ x) :
    ‖N*P.starProjection‖ ≤ (x+(1-a)^n*2)*g⁻¹*g⁻¹ := by
  apply through c.toHighCut
  have t : (1:Rot E) ∈ R.image U := mem_image.mpr ⟨1,o,map_one U⟩
  have y := carry (N:=N) (n:=n) d p q (R.image U) t
    (fun i => mem_image_of_mem _ (m i)) l
  refine (y ?_).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (norm_nonneg _) H.starProjection_norm_le).trans h)
    (pow_nonneg (sub_nonneg.mpr q) _)))
  intro O b
  rw [←image_pow] at b
  obtain ⟨u,v,rfl⟩ := mem_image.mp b
  exact r _ v
end Growth.LargerFixed
end
@[expose] public noncomputable section
namespace Growth.LargerFixed
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
open AveragedLine
theorem average [Nontrivial E] (l : Alphabet R)
    (p : Price (finrank ℝ E) K a g δ η) (H : Submodule ℝ E) :
    ∃ P : Submodule ℝ E, ‖H.starProjection*Pᗮ.starProjection‖ ≤ η ∧
      Stays U P.starProjection R (K*δ) ∧
      ∀ (N : E →L[ℝ] E) (n : ℕ) (x : ℝ), ‖N‖ ≤ 2 → 0 ≤ x →
        (∀ y ∈ R^n, ‖N*op (U y)*H.starProjection‖ ≤ x) →
        ‖N*P.starProjection‖ ≤ (x+(1-a)^n*2)*g⁻¹*g⁻¹ := by
  obtain ⟨I,i,e,f,j,s⟩ := SampleBasis.sample (coeff U (fun _ => (0:E)))
    (show R.Nonempty from ⟨1,l.unit⟩) l.inv
  rw [MovingCenter.pair_rank] at j
  have t : (Fintype.card I:ℝ) ≤ K := le_trans (by exact_mod_cast j) p.number
  have w := MovingCenter.control s t 0
  obtain ⟨C,h,_⟩ := RotationMean.build (fun i => U (f i)) H.starProjection p.mass p.limit
  have y := h.symm p.mass p.limit (proj_adj _)
  obtain ⟨P,B,c⟩ := BottomTrace.cut y p.floor p.small
    (MeanAction.positive h p.mass p.limit (fun v => by change 0 ≤ ⟪H.starProjection v,v⟫;rw [proj_sq];positivity))
  refine ⟨P,?_,w.comm P.starProjection p.high ?_,fun _ _ _ k l₀ r =>
    carry_space h c p.mass p.limit s.mem l.unit k l₀ r⟩
  · have o : 1 ≤ K := by
      linarith only [p.number,sq_nonneg (finrank ℝ E:ℝ), Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)]
    have z := (retain H Pᗮ).trans (c.cost h p.mass p.limit)
    have := p.floor
    exact le_of_sq_le_sq (z.trans ((le_mul_of_one_le_left (by positivity) o).trans p.lost)) p.fit
  intro j
  have d := c.move h p.mass p.limit j
  have x := H.starProjection_norm_le
  have := p.mass
  have q := (Nat.cast_nonneg _).trans t
  apply le_of_sq_le_sq _ p.high
  apply d.trans
  apply le_trans _ p.turn
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul t _ (by positivity) q
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) x)
end Growth.LargerFixed
end
@[expose] public noncomputable section
namespace Growth.LargerFixed
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
open AveragedLine
open QuietBrackets FrameSpace
variable {x₀ y₀ : Γ} {i j : ℕ}

theorem local_move (l : Alphabet R) (h : Quiet (ball R x₀ j) U H ε)
    (m : y₀ ∈ ball R x₀ i) (q : n+i ≤ j) :
    ∀ z ∈ R^n, ‖(op (U y₀)-1)*op (U z)*H.starProjection‖ ≤ ε := by
  intro z r
  have w := h _ (shifted l ((l.power _).inv _ r) q m)
  rw [inv_inv] at w
  rw [←op_left (U z⁻¹),←mul_assoc,←mul_assoc,mul_sub,mul_one,sub_mul,
    ←map_mul,←map_mul,←map_mul,←map_mul,←map_mul,←map_mul,inv_mul_cancel,map_one,map_one]
  exact w

theorem buffer [Nontrivial E] (l : Alphabet R)
    (p : Price (finrank ℝ E) K a g δ η) (h : Quiet (ball R x₀ j) U H ε)
    (q : n+i ≤ j) (u : 0 ≤ ε) :
    ∃ P : Submodule ℝ E, ‖H.starProjection*Pᗮ.starProjection‖ ≤ η ∧
      Stays U P.starProjection R (K*δ) ∧
      Quiet (ball R x₀ i) U P ((ε+(1-a)^n*2)*g⁻¹*g⁻¹) := by
  obtain ⟨P,t,e,f⟩ := average (U:=U) l p H
  exact ⟨P,t,e,fun _ m => f _ n ε (CornerBounds.crude _) u (local_move l h m q)⟩
end Growth.LargerFixed
end

/- Growth project. Smoothing inside the original complement controls the new complement.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FixedBuffer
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
open Prescription TrialPrices WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction BGT.Gap.Power.Rotations.Sketch
abbrev A (c : Window) := f c 976000
abbrev Λ (c : Window) := fast c 976000^10000000
abbrev light (c : Window) := (f c 999850)⁻¹
abbrev loose (c : Window) := ((A c)^2)⁻¹
abbrev bigStep (c : Window) := f c 998000

theorem scales (d : Ground c S D L R σ U U) : Scales E (M c) (A c) :=
  ⟨d.dim.trans (WordScales.bound c.time (by norm_num) (by norm_num)),
    (by norm_num : (100:ℝ) ≤ 10000).trans (Prescription.tall c),
    fixed c (by norm_num) (by norm_num) _ (by decide)⟩

theorem ap (c : Window) : 0 < A c := fp ..
theorem ao (c : Window) : 1 ≤ A c := fo ..
theorem le_z (h : Sized c) : A c ≤ (c.z:ℝ) := Nat.cast_le.mpr (below h (by norm_num))
theorem hot (c : Window) : 0 < light c := inv_pos.mpr (fp ..)

theorem reserve (h : Sized c) :
    (2*MarkedLayer.stop c+(1-prob c)^steps c*2)*(TrialPrices.cut c)⁻¹*(TrialPrices.cut c)⁻¹ ≤
      quiet c := by
  have z := c.pos
  have v : 1 ≤ (c.z:ℝ) := by linarith only [c.cast]
  have j : yard c ≤ (c.z:ℝ) := Nat.cast_le.mpr (below h (by norm_num))
  have t := TrialPrices.failure h
  have p : 0 ≤ MarkedLayer.stop c := by unfold MarkedLayer.stop;positivity
  have b : 0 < yard c := TrialPrices.positive c
  rw [TrialPrices.cut,inv_inv]
  apply le_trans (b:=(4*MarkedLayer.stop c)*(c.z:ℝ)^8*(c.z:ℝ)^8)
  · gcongr
    linarith only [t]
  have y : 4 ≤ (c.z:ℝ) := by linarith only [c.cast]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right y p) (by positivity)) (by positivity))
  rw [show (c.z:ℝ)*MarkedLayer.stop c*(c.z:ℝ)^8*(c.z:ℝ)^8 =
    (c.z:ℝ)^17*MarkedLayer.stop c by ring]
  exact FrameSupply.tail v (by decide)
end Growth.FixedBuffer
end
@[expose] public noncomputable section
namespace Growth.FixedBuffer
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
open Prescription TrialPrices WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction BGT.Gap.Power.Rotations.Sketch
structure Augment (c : Window) (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E) (x : Γ)
    (T : ℕ) (H J : Submodule ℝ E) : Prop where
  ready : Ready c R σ U x T H
  fixes : Quiet (ball R x (3*T)) U J (quiet c)
  moves : Stays U J.starProjection R (light c)
  loss : ‖H.starProjection*Jᗮ.starProjection‖ ≤ (M c^100)⁻¹

theorem augment (s : Source c S D L R σ U) (r : Ready c R σ U x₀ T H) :
    ∃ J, Augment c R σ U x₀ T H J := by
  have h := s.sized
  have d := s.ground
  have : Nontrivial E := finrank_pos_iff.mp (FrameBank.nonzero d)
  have k : steps c ≤ T :=
    (WordScales.order c.time (by norm_num : (999920:ℝ) ≤ 999940)).trans r.lower
  have z := c.pos
  obtain ⟨J,u,v,w⟩ := LargerFixed.buffer d.first
    (TrialPrices.basic h d.dim (Nat.cast_nonneg _)) r.fixes (by omega : steps c+3*T ≤ 4*T)
    (by unfold MarkedLayer.stop;positivity)
  refine ⟨J,r,fun y m => (w y m).trans (reserve h),QuietBrackets.Stays.up v ?_,u.trans ?_⟩
  · simpa only [pow_one] using saving c (by norm_num : (0:ℝ) ≤ 989000)
      (by norm_num : (989000:ℝ) ≤ 999850) (by norm_num : (999850:ℝ)+1 ≤ 999860) 1 (by decide)
  exact inv_anti₀ (pow_pos (mp c) _) (fixed c (by norm_num) (by norm_num) _ (by decide))

theorem comm (p : Quiet X U H η) :
    Stays U H.starProjection X (2*η) := by
  intro x m
  have a := p x m
  have b := (CocycleDrop.left_move U x H).trans_le a
  rw [commError,show H.starProjection*op (U x)-op (U x)*H.starProjection =
    H.starProjection*(op (U x)-1)-(op (U x)-1)*H.starProjection by noncomm_ring]
  exact (norm_sub_le ..).trans ((add_le_add b a).trans_eq (two_mul _).symm)

theorem complement (u : Stays U H.starProjection X η) :
    Stays U Hᗮ.starProjection X η := by
  intro y v
  rw [RoundInside.perp,commError,sub_mul,mul_sub,one_mul,mul_one,sub_sub_sub_comm,
    sub_self,zero_sub,norm_neg]
  exact u y v

theorem overlap (h : P ≤ Jᗮ) (p : ‖H.starProjection*Jᗮ.starProjection‖ ≤ η) :
    ‖P.starProjection*Hᗮᗮ.starProjection‖ ≤ η := by
  simp only [Submodule.orthogonal_orthogonal]
  rw [←ContinuousLinearMap.adjoint.norm_map
    (P.starProjection*H.starProjection),transpose_mul,
    proj_adj,proj_adj]
  have y : Jᗮ.starProjection*P.starProjection = P.starProjection := by
    ext v
    exact Submodule.starProjection_eq_self_iff.mpr (h (P.starProjection_apply_mem v))
  nth_rw 1 [←y]
  rw [←mul_assoc]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    P.starProjection_norm_le).trans p)
end Growth.FixedBuffer
end
@[expose] public noncomputable section
namespace Growth.FixedBuffer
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
open Prescription TrialPrices WordSmoothing
variable {T : ℕ} {H J P Q : Submodule ℝ E} {X Y : Finset Γ} {x₀ : Γ} {δ η : ℝ}
open TransportCuts MeanAction BGT.Gap.Power.Rotations.Sketch
theorem light_cost (h : Sized c) (b : n ≤ c.z^2) (e : c.z ≤ n) :
    2*quiet c ≤ per (A c^2) n := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (c.zp.trans_le e)
  have z := c.pos
  have a := ap c
  rw [per,div_eq_mul_inv,←mul_inv,Prescription.quiet,mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  have t : 2 ≤ (c.z:ℝ) := by linarith only [c.cast]
  have q := le_z h
  have f : (n:ℝ) ≤ (c.z:ℝ)^2 := by exact_mod_cast b
  apply le_trans (b:=(c.z:ℝ)*((c.z:ℝ)^2*(c.z:ℝ)^2))
  · gcongr
  rw [←pow_add,←pow_succ']
  exact c.mono (by decide)

theorem payment (h : Sized c) (r : c.z ≤ n) :
    per (A c) n ≤ angle c n ∧ per (A c) n ≤ slack c := by
  have p := c.zp.trans_le r
  have a := ap c
  have k := mp c
  rw [Prescription.angle,per,div_eq_mul_inv,←mul_inv]
  refine ⟨inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right
    (fixed c (by norm_num) (by norm_num) _ (by decide)) (Nat.cast_nonneg _)),?_⟩
  exact inv_anti₀ (fp ..) (((Nat.cast_le.mpr ((within h (by norm_num)).trans r))).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (ao c)))

theorem improve (s : Source c S D L R σ U) (u : Augment c R σ U x₀ T H J)
    (r : c.z ≤ n) (v : n ≤ c.z^2)
    (p : P ≤ Jᗮ) (q : Stays U P.starProjection ((ball R x₀ (2*T))^n) (loose c)) :
    (finrank ℝ P:ℝ) > big c ∨
      ∃ Q : Submodule ℝ E, ‖Q.starProjection-P.starProjection‖ ≤ (M c^10)⁻¹ ∧
        CocycleDrop.Checked U (ball R x₀ (2*T)) Q (MarkedTrial.small c) (angle c n) (quiet c) := by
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
  refine .inr ⟨Q,x,.inr ⟨?_,QuietBrackets.Stays.up y (payment h r).1⟩⟩
  by_contra! k
  exact u.ready.avoids Q b ⟨k.le,by rw [e];exact le_of_not_gt j,
    QuietBrackets.Stays.up y (payment h r).2⟩
end Growth.FixedBuffer
end
