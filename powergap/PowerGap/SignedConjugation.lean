/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PackingRecords
public import PowerGap.AdTrace
public import PowerGap.Marginal

/-! A fair sign symmetrizes the drift of an independent random conjugation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}

def lawPool (law : Law E) : Pool (Mark E) := ⟨law.atoms,law.mass,law.pos,law.total⟩

def fair : Pool Bool where
  supp := univ
  weight _ := 1/2
  pos _ _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

def sample (law : Law E) := (lawPool law).pair fair

abbrev Draw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Mark E × Bool

theorem fair_avg {V : Type} [AddCommGroup V] [Module ℝ V] (f : Bool → V) :
    fair.avg f = (1/2:ℝ) • (f true + f false) := by
  simp only [Pool.avg,fair,Fintype.sum_bool,smul_add]

def flip (a : Draw E) (X : Rot E) := if a.2 then X⁻¹ else X

def signed (X : Rot E) (a : Draw E) := a.1.2 * flip a X * a.1.2⁻¹

def action (a : Draw E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  op (adRot a.1.2 * (if a.2 then commIsometry ℝ E E else 1))

def vector (X : Rot E) := point X - point 1

theorem action_iso (law : Law E) : Preserves (sample law) (action (E := E)) := by
  intro a _ v
  exact (adRot a.1.2 * (if a.2 then commIsometry ℝ E E else 1)).norm_map v

theorem swap_point (X : Rot E) :
    commIsometry ℝ E E (point X) = point X⁻¹ := by
  unfold point frame
  rw [map_smul]
  congr 1
  apply mat_injective
  rw [mat_swap,mat_vec,mat_vec,adj_op_inv]

theorem action_point (X : Rot E) (a : Draw E) : action a (point X) = point (signed X a) := by
  unfold action signed flip
  split
  · change adRot a.1.2 (commIsometry ℝ E E (point X)) = _
    rw [swap_point,point,ad_word]
    rfl
  · change adRot a.1.2 (point X) = _
    rw [point,ad_word]
    rfl

theorem action_vector (X : Rot E) (a : Draw E) : action a (vector X) = vector (signed X a) := by
  rw [vector,map_sub,action_point,action_point,show signed 1 a = 1 by simp [signed,flip]]
  rfl

theorem vector_sub (X Y : Rot E) : ‖vector X-vector Y‖ = separation X Y := by
  rw [vector,vector,sub_sub_sub_cancel_right]
  rfl

theorem vector_eq (X : Rot E) : vector X = frame (op X-1) := by
  rw [frame_sub,vector,point,point,map_one]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
