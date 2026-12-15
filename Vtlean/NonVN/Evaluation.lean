import Vtlean.NonVN.Operators
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Commutator motion without the norm of the evaluation vector

Apply the algebraic identity before evaluating. Each surviving term has
one small left factor and one orbit increment, so constants cancel.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

namespace Compression
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (p : Compression G (E →L[ℝ] E))
variable {S : Finset G} {v : E} {L R δ W M ρ A : ℝ}

def orbit (v : E) (x : G) := p.P (p.act x v - v)

def orbitSize (v : E) (x : G) := ‖p.act x v - v‖

theorem orbit_mul (v : E) (x y : G) :
    p.orbitSize v (x*y) ≤ p.orbitSize v y + p.orbitSize v x := by
  have he : p.act (x*y) v - v = p.act x (p.act y v - v) + (p.act x v - v) := by
    rw [map_mul,mul_apply_eq_comp,map_sub]
    abel
  unfold orbitSize
  rw [he]
  exact norm_add_le_of_le (((p.act x).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (p.act_le x))) le_rfl

theorem orbit_word (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hL : 0 ≤ L)
    (h : ∀ t ∈ S, p.orbitSize v t ≤ L) (hR : 0 ≤ R) {x : G} (hx : x ∈ ball S R) :
    p.orbitSize v x ≤ R*L := by
  obtain ⟨w,hw,hl,rfl⟩ := (mem_ball_iff hR).mp hx
  apply le_trans _ (mul_le_mul_of_nonneg_right hl hL)
  clear hx hl
  induction w with
  | nil => simp [orbitSize]
  | cons t w ih =>
    rw [List.forall_mem_cons] at hw
    have ht : t ∈ S := hw.1.elim id (fun h => inv_inv t ▸ hs _ h)
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (p.orbit_mul v _ _).trans (add_le_add (ih hw.2) (h _ ht))

theorem orbit_delta (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hL : 0 ≤ L)
    (h : ∀ t ∈ S, p.orbitSize v t ≤ L)
    (hW : 0 ≤ W) (hR : 0 ≤ R) {a x : G} (ha : a ∈ ball S W) (hx : x ∈ ball S R) :
    ‖(p.act a-1) (p.act x v)‖ ≤ (W+2*R)*L := by
  have he : (p.act a-1) (p.act x v) = (p.act (a*x) v-v) - (p.act x v-v) := by
    rw [map_mul,mul_apply_eq_comp,sub_apply,
      one_apply_eq_self]
    abel
  rw [he]
  exact (norm_sub_le_of_le
    (p.orbit_word hs hL h (add_nonneg hW hR) (mem_ball_mul hW hR ha hx))
    (p.orbit_word hs hL h hR hx)).trans (le_of_eq (by ring))

theorem moved_delta (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ S, p.loss t ≤ δ) (hR : 0 ≤ R)
    {q a : G} (hq : q ∈ ball S R) (ha : p.move a ≤ A) :
    ‖p.P*p.act q*(p.act a-1)‖ ≤ A + 2*R*δ := by
  apply (p.split_bound _ _ (p.proj_act _)).trans
  exact add_le_add ha ((mul_le_mul (p.word_loss hs hδ hd hR hq)
    (p.delta_norm a) (norm_nonneg _) (mul_nonneg hR hδ)).trans (le_of_eq (by ring)))

theorem orbit_difference (v : E) (a b g x : G) :
    p.orbit v (g⁻¹*bracket a b*g*x) - p.orbit v x =
      let q := g⁻¹*a⁻¹*b⁻¹
      let u := p.act (g*x) v
      (p.P*p.act q*(p.act a-1)) ((p.act b-1) u) -
        (p.P*p.act q*(p.act b-1)) ((p.act a-1) u) := by
  have he : p.orbit v (g⁻¹*bracket a b*g*x) - p.orbit v x =
      p.P ((p.act (g⁻¹*bracket a b*g)-1) (p.act x v)) := by
    unfold orbit
    rw [←map_sub, map_mul, mul_apply_eq_comp,
      sub_apply,one_apply_eq_self,sub_sub_sub_cancel_right]
  rw [he,p.bracket_difference,p.delta_difference]
  simp only [map_mul,mul_apply_eq_comp,sub_apply,map_sub]

/-- Uniform bound on the change in a projected coefficient. The estimate
is independent of ‖v‖, even when the unprojected orbit has large diameter. -/
theorem orbit_motion (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ S, p.loss t ≤ δ) (hL : 0 ≤ L)
    (h : ∀ t ∈ S, p.orbitSize v t ≤ L)
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hρ : 0 ≤ ρ) {a b g x : G}
    (ha : a ∈ ball S W) (hb : b ∈ ball S W) (hg : g ∈ ball S M) (hx : x ∈ ball S ρ)
    (hA : 0 ≤ A) (ham : p.move a ≤ A) (hbm : p.move b ≤ A) :
    dist (p.orbit v (g⁻¹*bracket a b*g*x)) (p.orbit v x) ≤
      2*(A+2*(M+2*W)*δ)*((W+2*(M+ρ))*L) := by
  have hq : g⁻¹*a⁻¹*b⁻¹ ∈ ball S (M+2*W) := by
    rw [show M+2*W=M+W+W by ring]
    exact mem_ball_mul (by positivity) hW
      (mem_ball_mul hM hW (mem_ball_inv hg) (mem_ball_inv ha)) (mem_ball_inv hb)
  have hgx := mem_ball_mul hM hρ hg hx
  rw [dist_eq_norm,p.orbit_difference]
  dsimp only
  have h₁ := p.moved_delta hs hδ hd (by positivity) hq ham
  have h₂ := p.moved_delta hs hδ hd (by positivity) hq hbm
  have h₃ := p.orbit_delta hs hL h hW (add_nonneg hM hρ) ha hgx
  have h₄ := p.orbit_delta hs hL h hW (add_nonneg hM hρ) hb hgx
  apply (norm_sub_le _ _).trans
  rw [mul_assoc (2:ℝ), two_mul]
  exact add_le_add
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₁ h₄ (norm_nonneg _) (by positivity)))
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₂ h₃ (norm_nonneg _) (by positivity)))

end Compression

end Vtlean.NonVN
