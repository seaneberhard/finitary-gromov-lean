/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WindowCap
public import PowerGap.ArcNet
public import PowerGap.FixedWindow

/-! Telescope with an arbitrary bound on the terminal mesh. The crude version needs only ambient dimension and the fine cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

theorem Design.terminal_crude (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (2*e+55) 4578005 ≤ e+k+m)
    (room : j ≤ t^852650) (mesh : Mesh J ((relatives S R)^orbitLength t q j) b₀) :
    b₀.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  let := Ready.nontrivial p
  have low : fixedR t ≤ 1 := dyadic_small _ _
  refine local_window_cap (v:=4578004) big scale.upto scale.lower fee
    (fun U x V y uv => low.trans_lt (mesh.apart U x V y uv)) ?_
  refine p.cap _ (orbit_limit big d.length room) _ mesh.subset ?_
  intro U x V y uv
  exact ((fixed_margin big p.index p.stage d.error room).trans low).trans_lt
    ((mesh.apart U x V y uv).trans_le (separation_le U V))

theorem Design.telescope_mesh (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (low : 54 ≤ k) (z : ℕ)
    (fee : ∀ b : Finset (Rot E), Mesh J ((relatives S R)^orbitLength t q (z+t^m)) b →
      b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m))
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ a c : Finset (Rot E),
      Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  let := Ready.nontrivial p
  choose f hf using fun j => mesh_exists p.units ((relatives S R)^orbitLength t q j)
  have ne : 1 ≤ (f z).card := card_pos.mpr
    ((hf z).nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩)
  have cost := fee _ (hf _)
  obtain ⟨v,l,c⟩ := telescope_card (f := fun k => (f (z+k)).card)
    (N := t^m) (A := finrank ℝ E*t^(k-1)) (pow_pos (by omega) _) (by simpa using ne) cost
  rw [← add_assoc] at c
  have g : ArcScale t e (finrank ℝ E) := ⟨scale.lo,scale.lower,scale.upto,p.dim⟩
  have b' : Mesh J ((relatives S R)^(32*orbitLength t q (z+v))) (f (z+v+1)) :=
    by rw [← orbit_succ]; exact hf _
  obtain ⟨a,w,hc⟩ := d.arc_net p g (by omega : z+v ≤ z+t^m) b b'
  refine ⟨z+v,by omega,by omega,f (z+v),a,hf _,w,?_⟩
  refine hc.trans ((Nat.mul_le_mul_left _ c).trans ?_)
  rw [← mul_assoc,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have r := arc_price big low (finrank_pos (R := ℝ) (M := E))
  refine (Nat.add_le_add_right r _).trans ?_
  rw [← two_mul,← mul_left_comm (finrank ℝ E)]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (show 2 ≤ t by omega))).trans
    (by rw [← pow_succ',Nat.sub_add_cancel (by omega)])

theorem Design.arc_window (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (2*e+55) 4578005 ≤ e+k+m)
    (low : 54 ≤ k) (z : ℕ) (room : z+t^m ≤ t^852650)
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ a c : Finset (Rot E),
      Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  exact d.telescope_mesh p scale low z (fun _ => d.terminal_crude p scale fee room) b

end Sketch
end BGT.Gap.Power.Rotations
