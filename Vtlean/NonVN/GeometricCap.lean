import Vtlean.NonVN.FiniteEnergy
import Vtlean.NonVN.Covariance

/-!
# Bounding covariance by a finite geometric mixture

Only the finite resolvent recursion is needed. The direction z ranges
over the ambient Hilbert space, without a finite-dimensional assumption.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Rotation
variable (a : Rotation G E) {t L η : ℝ}

theorem jump_direction (v z : E) (n : ℕ)
    (hu : avg S (fun s => ‖a.jump S v n s-a.delta v s‖^2) ≤ η) :
    avg S (fun s => ⟪z,a.jump S v n s⟫^2) ≤ 2*a.energy S v z + 2*η*‖z‖^2 := by
  calc
    _ ≤ avg S (fun s => 2*⟪z,a.delta v s⟫^2 +
        2*‖a.jump S v n s-a.delta v s‖^2 * ‖z‖^2) := by
      refine avg_le fun s _ => ?_
      have h := coordinate_bound z (a.jump S v n s-a.delta v s)
      rw [inner_sub_right] at h
      nlinarith [sq_nonneg (⟪z,a.jump S v n s⟫ - 2*⟪z,a.delta v s⟫)]
    _ ≤ _ := by
      rw [avg_add,avg_mul,avg_mul_right,avg_mul,energy]
      gcongr

theorem cov_geometric (h : Marking S) (v : E) (ht : 1 ≤ t) (m : ℕ)
    (hl : ∀ z, a.geometric S v t m z ≤ L*‖z‖^2)
    (he : ∀ n < m, avg S (fun s => ‖a.jump S v n s-a.delta v s‖^2) ≤ η)
    (z : E) : a.cov S v m z ≤ 2*t*a.geometric S v t m z + 2*m*(L+η)*‖z‖^2 := by
  induction m generalizing z with
  | zero => simp [cov,geometric]
  | succ m ih =>
    have hb (y : E) := (a.geometric_mono S v ht (Nat.le_succ m) y).trans (hl y)
    have hr : a.rotate S (a.geometric S v t m) z ≤ L*‖z‖^2 := by
      apply le_trans _ (avg_const h _).le
      exact avg_le fun s _ => by simpa only [a.preserves] using hb (a.act s⁻¹ z)
    rw [cov,avg_add]
    apply le_trans (add_le_add (b:=
      avg S (fun s => 2*t*a.geometric S v t m (a.act s⁻¹ z) + 2*m*(L+η)*‖z‖^2))
      (avg_le fun s _ => by
        simpa only [a.preserves] using ih hb (fun n hn => he n (by omega)) (a.act s⁻¹ z))
      (a.jump_direction v z m (he m (by omega))))
    rw [avg_add,avg_mul,avg_const h,←rotate,Nat.cast_succ]
    linarith only [hr, a.geometric_eq S v ht m z]

theorem cap_geometric (h : Marking S) (v : E) (ht : 1 ≤ t)
    {m N : ℕ} (hm : m ≤ N) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hl : ∀ z, a.geometric S v t N z ≤ L*‖z‖^2)
    (he : ∀ n < m, avg S (fun s => ‖a.jump S v n s-a.delta v s‖^2) ≤ η)
    {M B : ℝ} (hmM : (m:ℝ) ≤ M) (htM : t ≤ M) (hB : M*(4*L+2*η) ≤ B) :
    a.Cap S v m B := by
  intro z
  have hb (y : E) := (a.geometric_mono S v ht hm y).trans (hl y)
  have ht₀ : 0 ≤ t := by linarith
  apply (a.cov_geometric h v ht m hb he z).trans
  calc
    _ ≤ 2*M*(L*‖z‖^2) + 2*M*(L+η)*‖z‖^2 := by
      have hh := hb z
      have hm' : 0 ≤ M := ht₀.trans htM
      exact add_le_add
        ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*t)).trans
          (by gcongr))
        (by gcongr)
    _ = M*(4*L+2*η)*‖z‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (sq_nonneg _)

theorem test_lower {x d : ℝ} (h : Marking S) (hx : 40 ≤ x) (hd : 1 ≤ d)
    (hb : log ((ball S (exp x)).card:ℝ) ≤ d*x) (v : E)
    (hen : avg S (fun s => ‖a.delta v s‖^2) = 1)
    (he : 8*exp (13/20*x)*‖v-a.step S v‖^2 ≤ 1/(1000000*d))
    (hr : 1000000*d*S.card ≤ exp (3/5*x)) (ht : 1 ≤ t) (ht' : t ≤ exp (3/5*x))
    {N : ℕ} (hN : exp (13/20*x) ≤ (N:ℝ)) :
    1/(10000*d) ≤ level (a.geometric S v t N) := by
  have hf := a.finite_geometric h v hen.le ht N
  let L := level (a.geometric S v t N)
  let η := 1/(1000000*d)
  have hd' : 0 < d := by linarith
  have hp : 0 ≤ L := hf.level_pos
  have hη : 0 ≤ η := by unfold η; positivity
  have hη' : 1000000*d*η = 1 := by unfold η; field_simp
  have hη'' : η ≤ 1/1000000 := by nlinarith
  obtain ⟨n,hn,hn',hi⟩ := a.test_time h hx hd hb v hen
  let M := (n:ℝ)+1
  have hM : 0 < M := by unfold M; positivity
  have herr {i : ℕ} (h : (i:ℝ)+1 ≤ M) :
      8*((i:ℝ)+1)*‖v-a.step S v‖^2 ≤ η :=
    le_trans (by gcongr; exact h.trans hn') he
  have hcap (m : ℕ) (hm : (m:ℝ) ≤ M) : a.Cap S v m (M*(4*L+2*η)) := by
    refine a.cap_geometric h v ht (Nat.cast_le.mp (hm.trans (hn'.trans hN))) hp hη
      hf.at_level ?_ hm (ht'.trans hn.le) le_rfl
    intro i hi
    exact (a.jump_error h v i).trans (herr (le_trans (by exact_mod_cast hi) hm))
  have htst := hi (M*(4*L+2*η)) (by positivity) (hcap _ (by rw [Nat.cast_succ]))
    (hcap _ (by unfold M; linarith))
  have hlow : M*(1/2-η) ≤ 2*(2*(M*(4*L+2*η))+S.card)*(40*d) :=
    le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (herr (i:=n) le_rfl) _) hM.le) htst
  change 1/(10000*d) ≤ L
  rw [div_le_iff₀ (by positivity)]
  by_contra! hbad
  have hr' : 1000000*d*S.card ≤ M := hr.trans hn.le
  linarith only [hlow,hM,hr',congrArg (M*·) hη',mul_lt_mul_of_pos_left hbad hM,
    mul_le_mul_of_nonneg_left hη'' hM.le]

end Rotation

end Vtlean.NonVN
