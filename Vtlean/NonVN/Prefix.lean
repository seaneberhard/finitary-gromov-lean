import Vtlean.NonVN.Covariance
import Vtlean.NonVN.Times
import Vtlean.NonVN.OneStep

/-!
# Retaining step energy at good prefixes

Estimating the inverse rotation on a projected vector avoids needing an
identity between the two singular spectra of a compression.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking Info
variable {S : Finset G} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Compression
variable (p : Compression G (E →L[ℝ] E))
variable {x : G} {D L B R r : ℝ}

/-- Forget the compression while keeping its exact action. -/
def rotation : Rotation G E := ⟨p.act,p.act_le⟩

theorem proj_le (v : E) : ‖p.P v‖ ≤ ‖v‖ :=
  (p.P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) p.proj)

/-- Recover the projected norm at the origin with a loss only through
the off-diagonal block of the inverse prefix. -/
theorem retain (x : G) (u : E) :
    ‖p.P u‖ ≤ ‖p.P (p.act x u)‖ + p.loss x⁻¹ * ‖u‖ := by
  have he : p.P u = (p.P*p.act x⁻¹) (p.P (p.act x u)) +
      (p.P*p.act x⁻¹*(1-p.P)) (p.act x u) := by
    have hu := congrArg (fun A : E →L[ℝ] E => A u) (p.split (p.P*p.act x⁻¹) (p.act x))
    rw [mul_assoc p.P (p.act x⁻¹),←map_mul,inv_mul_cancel,map_one,mul_one] at hu
    exact hu
  have hu : ‖p.act x u‖ = ‖u‖ := p.rotation.preserves x u
  rw [he]
  refine norm_add_le_of_le (((p.P*p.act x⁻¹).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (p.proj_act _))) ?_
  exact ((p.P*p.act x⁻¹*(1-p.P)).le_opNorm _).trans (by rw [hu]; exact le_rfl)

theorem retain_sq (x : G) (u v : E) :
    ‖p.P u‖^2 ≤ 4*‖p.P (p.act x v)‖^2 + 4*‖v-u‖^2 + 2*(p.loss x⁻¹)^2*‖u‖^2 := by
  have he : ‖p.P (p.act x u)‖ ≤ ‖p.P (p.act x v)‖ + ‖v-u‖ := by
    apply (norm_le_norm_add_norm_sub (p.P (p.act x v)) (p.P (p.act x u))).trans
    rw [←map_sub,←map_sub]
    exact add_le_add le_rfl ((p.proj_le _).trans (p.rotation.norm_le _ _))
  have hu := pow_le_pow_left₀ (norm_nonneg _) (p.retain x u) 2
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  nlinarith [sq_nonneg (‖p.P (p.act x u)‖-p.loss x⁻¹*‖u‖),
    sq_nonneg (‖p.P (p.act x v)‖-‖v-u‖)]

theorem retain_avg (v : E) {n : ℕ}
    (hD : 1 ≤ D) (hL : 0 ≤ L)
    (hen : avg S (fun t => ‖p.rotation.delta v t‖^2) = 1)
    (hτ : D*L/2 ≤ avg S (fun t => ‖p.P (p.rotation.delta v t)‖^2))
    (herr : avg S (fun t => ‖p.rotation.jump S v n t - p.rotation.delta v t‖^2) ≤ L/64)
    (hprefix : (p.loss x⁻¹)^2 ≤ L/64) :
    D*L/16 ≤ avg S (fun t => ‖p.P (p.act x (p.rotation.jump S v n t))‖^2) := by
  have hh := avg_le (S:=S) (fun t _ =>
    p.retain_sq x (p.rotation.delta v t) (p.rotation.jump S v n t))
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_mul,hen] at hh
  nlinarith [mul_le_mul_of_nonneg_right hD hL]

/-- Pay for a single usable prefix. Here n counts the steps still to
take *after* the revealed letter. -/
theorem credit [CompleteSpace E] (v : E) (h : Marking S) {n : ℕ}
    (hr : 0 ≤ r) (hx : x ∈ ball S r) (hR : r+↑(n+1) ≤ R)
    (hD : 1 ≤ D) (hL : 0 ≤ L)
    (hen : avg S (fun t => ‖p.rotation.delta v t‖^2) = 1)
    (hτ : D*L/2 ≤ avg S (fun t => ‖p.P (p.rotation.delta v t)‖^2))
    (herr : avg S (fun t => ‖p.rotation.jump S v n t - p.rotation.delta v t‖^2) ≤ L/64)
    (hprefix : (p.loss x⁻¹)^2 ≤ L/64)
    (hB : B^2 ≤ 64*((n:ℝ)+1)*L)
    (hsize : (S.card:ℝ) ≤ 64*((n:ℝ)+1)*L)
    (hc : p.rotation.Cap S v (n+1) (64*((n:ℝ)+1)*L))
    (hc' : p.rotation.Cap S v n (64*((n:ℝ)+1)*L)) :
    Credit (ball S R) S (h.prob (n+1) x) (uniform S)
      (fun t => h.prob n (x*t)) (p.orbit v) B ((D/100000)/((n:ℝ)+1)) := by
  have hV : 0 ≤ 64*((n:ℝ)+1)*L := by positivity
  have he : ∀ t ∈ S, mean (ball S R) (h.prob n (x*t)) (p.orbit v) -
      mean (ball S R) (h.prob (n+1) x) (p.orbit v) = p.P (p.act x (p.rotation.jump S v n t)) :=
    fun _ ht => p.rotation.projected_shift h v p.P n hr hx hR ht
  refine .inr ⟨_,hB,?_,?_,?_,?_⟩
  · exact Rotation.project_variance (pmf_law (h.walk_support hr hx hR)) p.P p.proj v
      (p.rotation.state v) hV (p.rotation.state_variance h v _ hr hx hR hc)
  · intro t ht
    have hxt := mem_ball_mul hr zero_le_one hx (subset_ball le_rfl ht)
    have hu : r+1+n ≤ R := by rw [Nat.cast_succ] at hR; linarith
    exact Rotation.project_variance (pmf_law (h.walk_support (by positivity) hxt hu)) p.P p.proj v
      (p.rotation.state v) hV (p.rotation.state_variance h v _ (by positivity) hxt hu hc')
  · intro t ht
    rw [he t ht]
    apply (pow_le_pow_left₀ (norm_nonneg _) ((p.proj_le _).trans (p.rotation.norm_le _ _)) 2).trans
    exact (p.rotation.jump_bound h v n hen.le ht).trans hsize
  · have hf := p.retain_avg v hD hL hen hτ herr hprefix
    apply le_trans _ (hf.trans (le_of_eq _))
    · have hd : 0 ≤ D := by linarith
      field_simp
      nlinarith [mul_nonneg hd hL]
    · unfold avg
      refine Finset.sum_congr rfl fun t ht => ?_
      dsimp only
      rw [he t ht]

/-- Analytic estimates sufficient for a single scale. No separated
vectors or probability estimates are part of these hypotheses. -/
structure Band (S : Finset G) (v : E) (ρ F L δ : ℝ) : Prop where
  rank_pos : 1 ≤ (p.rank : ℝ)
  floor : 1/F ≤ L
  step_count : (S.card:ℝ) ≤ F
  energy : avg S (fun t => ‖p.rotation.delta v t‖^2) = 1
  capture : p.rank*L/2 ≤ avg S (fun t => ‖p.P (p.rotation.delta v t)‖^2)
  nonneg : 0 ≤ δ
  leak : ∀ t ∈ S, p.loss t ≤ δ
  small : (ρ*δ)^2 ≤ L/64
  error : ∀ n < lastTime ρ F,
    avg S (fun t => ‖p.rotation.jump S v n t - p.rotation.delta v t‖^2) ≤ L/64
  cap : ∀ m ≤ lastTime ρ F, firstCut ρ F < m →
    p.rotation.Cap S v m (64*m*L) ∧ p.rotation.Cap S v (m-1) (64*m*L)

theorem values_of_band [CompleteSpace E] (v : E) (h : Marking S) {ρ F δ V : ℝ}
    (ht : Times ρ F R) (hvol : log ((ball S R).card:ℝ) ≤ V)
    (hV : 1 ≤ V) (hF : 8*(1+V) ≤ F) (hlog : 1200000 ≤ log F)
    (b : p.Band S v ρ F L δ) :
    ∃ M : Finset G, M ⊆ ball S (ρ/2) ∧ exp ((1/400000)*p.rank*log F) ≤ (M.card:ℝ) ∧
      ∀ z ∈ M, ∀ z' ∈ M, z ≠ z' → 3*(ρ/F^3) < dist (p.orbit v z) (p.orbit v z') := by
  apply many_values h ht hvol hV hF hlog b.rank_pos
  intro i hi hm y hy hshort
  let n := lastTime ρ F-(i+1)
  have hn : lastTime ρ F-i = n+1 := by unfold n; omega
  have hm' : n+1 ≤ lastTime ρ F := by omega
  rw [hn] at hm ⊢
  have hL : 0 ≤ L := (div_nonneg zero_le_one ht.F_pos.le).trans b.floor
  have hlen : (i:ℝ)+↑(n+1) ≤ R :=
    le_trans (by exact_mod_cast (show i+(n+1) ≤ lastTime ρ F by omega)) ht.end_le
  have hprefix : (p.loss y⁻¹)^2 ≤ L/64 := by
    have hh := p.word_loss h.symm b.nonneg b.leak (by linarith [ht.pos] : 0 ≤ ρ/2)
      (mem_ball_inv hshort)
    have he := hh.trans (mul_le_mul_of_nonneg_right (by linarith [ht.pos] : ρ/2 ≤ ρ) b.nonneg)
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans b.small
  have hB := ht.rounding_cost hm b.floor
  have hsize := b.step_count.trans (ht.rank_cost hm b.floor)
  obtain ⟨h₁,h₂⟩ := b.cap (n+1) hm' hm
  rw [Nat.add_sub_cancel] at h₂
  rw [Nat.cast_succ] at hB hsize h₁ h₂ ⊢
  exact p.credit v h (Nat.cast_nonneg _) hy hlen b.rank_pos hL b.energy b.capture
    (b.error n (by omega)) hprefix hB
    (hsize.trans (by nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) hL])) h₁ h₂

theorem energy_sum (v : E) (h : Marking S)
    (hen : avg S (fun t => ‖p.rotation.delta v t‖^2) = 1) :
    (∑ t ∈ S, (p.orbitSize v t)^2) = S.card := by
  unfold avg uniform at hen
  rw [←Finset.mul_sum] at hen
  have he := congrArg ((S.card:ℝ) * ·) hen
  rw [←mul_assoc,mul_inv_cancel₀ h.card_pos.ne',one_mul,mul_one] at he
  exact he

end Compression

end Vtlean.NonVN
