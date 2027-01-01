module

public import PlanarHom.PlanarTrimmedSquarePort
public import SymPlGH.Bridge.RotationWheelMeasuredOrder

/-!
# Literal rotation rows at measured original cuts

A trimming port and its corresponding directed occurrence have the same
edge name, with opposite Boolean conventions for its ends. A positive ray
agreement with the clipped spokes determines the actual circle heights.
The measured order therefore reads the rotation row up to the direction
of the local circle chart.
-/

@[expose] public section

noncomputable section

open Set unitInterval
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.CirclePoleChart PlanarHom.DiskSquareMap
open SymPlGH.Source SymPlGH.Bridge.RotationContour

namespace PlanarHom.MultiGraph.PlaneDrawing.Trimming

variable {V E : Type} {G : MultiGraph V E}
  {old : PlaneDrawing G} {r : ℝ} (T : old.Trimming r) (v : V)

/-- The ports at a vertex are its host darts. -/
def originalDart : T.PortAt v ≃ HostDart G v where
  toFun p := ⟨(p.val.1,!p.val.2),by
    rcases p with ⟨⟨e,b⟩,own⟩
    cases b <;> exact own⟩
  invFun a := ⟨(a.val.1,!a.val.2),by
    rcases a with ⟨⟨e,b⟩,own⟩
    cases b <;> exact own⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv a := by apply Subtype.ext; simp

/-- The original dart of a trimming port is its reversed half-edge. -/
@[simp] theorem originalDart_val (p : T.PortAt v) :
    (T.originalDart v p).val = (p.val.1,!p.val.2) := rfl

/-- The trimming port of an original dart is its reversed half-edge. -/
@[simp] theorem originalDart_symm_val (a : HostDart G v) :
    ((T.originalDart v).symm a).val = (a.val.1,!a.val.2) := rfl

/-- Positive multiples of the same unit ray determine the same cut direction. -/
theorem squarePortDirection_of_positive_ray (hr : 0 < r) (p : T.PortAt v)
    {u : Plane} (unit : rayLength u = 1) {s : ℝ} (positive : 0 < s)
    (ray : T.port p.val - old.point v = s • u) :
    T.squarePortDirection v p = u := by
  have length : ‖r⁻¹ • (s • u)‖ = 1 := by
    rw [← ray,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    have distCut := T.port_distance p.val
    rw [p.property,dist_eq_norm] at distCut
    rw [distCut,inv_mul_cancel₀ hr.ne']
  have scale : r⁻¹ • (s • u) = (r⁻¹ * s) • u := smul_smul _ _ _
  unfold squarePortDirection
  rw [ray,roundMap,length,scale,rayLength_smul,abs_of_pos (mul_pos (inv_pos.mpr hr) positive),
    unit,mul_one,smul_smul,div_mul_cancel₀ _ (mul_ne_zero (inv_ne_zero hr.ne') positive.ne'),one_smul]

end PlanarHom.MultiGraph.PlaneDrawing.Trimming

namespace SymPlGH.Bridge.RotationWheel

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
  [DecidableEq (Dart E)] (R : RotationRows G)
  {d : PolygonalDrawing (graph R)} {D : d.TwoSidedStripData} {positive : Bool}
  {rays : Dart (Edge E) → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
  (C : CircleClipping F (ContinuousMap.id unitInterval))
  {old : PlaneDrawing G} {r : ℝ} (T : old.Trimming r) (v : V)
  (H : HostFanChart F (.inr v))

/-- The original and clipped-wheel ports lie on corresponding positive rays. -/
def OriginalCutRayAgreement : Prop :=
  ∀ p : T.PortAt v, ∃ s > (0 : ℝ), T.port p.val - old.point v =
    s • normalizedFan F (spokeCenter (T.originalDart v p).val) 0

/-- The measured height is the height of the normalized fan at the spoke centre. -/
theorem measuredHeight_eq_height (a : HostDart G v) :
    measuredHeight R H a = height H.pole (normalizedFan F (spokeCenter a.val) 0) := by
  let spoke := centrePort R a
  have known := H.realizes spoke 0
  have canonical := height_realizes H.pole_circle (normalizedFan_circle F spoke.val 0)
    (H.gap spoke 0)
  exact congrArg Prod.snd (diskMap_injOn
    (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl) (known.trans canonical.symm))

include C in
/-- The sorted order of the measured original ports gives exactly the supplied
rotation successor or its inverse. The ray agreement concerns the actual
trimming positions and needs no prior ordering of their heights. -/
theorem original_cut_rotation (hr : 0 < r) (fit : OriginalCutRayAgreement R T v (F := F)) :
    let n := (R.row v).length
    ∃ order : Fin n ≃ T.PortAt v,
      rayLength H.pole = 1 ∧
      (∀ p, T.squarePortDirection v p ≠ H.pole) ∧
      StrictMono (fun i => height H.pole (T.squarePortDirection v (order i))) ∧
      (Function.Semiconj (fun i => (T.originalDart v (order i)).val)
          (finRotate n) R.rotation ∨
        Function.Semiconj (fun i => (T.originalDart v (order i)).val)
          (finRotate n) R.rotation.symm) := by
  dsimp only
  have direction (p : T.PortAt v) :
      T.squarePortDirection v p = normalizedFan F (spokeCenter (T.originalDart v p).val) 0 := by
    obtain ⟨s,positive,ray⟩ := fit p
    exact T.squarePortDirection_of_positive_ray v hr p (normalizedFan_circle F _ _) positive ray
  obtain ⟨rank,sorted,strict,read,orientation⟩ := measured_original_row R C H
  let order := rank.symm.trans ((rowPort R v).trans (T.originalDart v).symm)
  have port (i : Fin (R.row v).length) : T.originalDart v (order i) = rowPort R v (rank.symm i) := by
    simp [order]
  refine ⟨order,H.pole_circle,fun p => ?_,?_,?_⟩
  · rw [direction]
    exact H.gap (centrePort R (T.originalDart v p)) 0
  · have values (i : Fin (R.row v).length) :
        height H.pole (T.squarePortDirection v (order i)) = sorted i := by
      rw [direction,port,← measuredHeight_eq_height R v H,← read,rank.apply_symm_apply]
    intro i j ij
    change height H.pole (T.squarePortDirection v (order i)) <
      height H.pole (T.squarePortDirection v (order j))
    rw [values,values]
    exact strict ij
  · have step (i : Fin (R.row v).length) :
        (rowPort R v (finRotate (R.row v).length i)).val = R.rotation (rowPort R v i).val :=
      congrArg Subtype.val (rowPort_succ R v i)
    rcases orientation with forward | backward
    · left
      intro i
      change (T.originalDart v (order (finRotate _ i))).val =
        R.rotation (T.originalDart v (order i)).val
      have advance : rank.symm (finRotate (R.row v).length i) =
          finRotate (R.row v).length (rank.symm i) := by
        apply rank.injective
        rw [rank.apply_symm_apply,forward,rank.apply_symm_apply]
      rw [port,port,advance,step]
    · right
      intro i
      change (T.originalDart v (order (finRotate _ i))).val =
        R.rotation.symm (T.originalDart v (order i)).val
      have advance : finRotate (R.row v).length (rank.symm (finRotate (R.row v).length i)) =
          rank.symm i := by
        apply rank.injective
        rw [backward,rank.apply_symm_apply,Equiv.symm_apply_apply,rank.apply_symm_apply]
      apply R.rotation.injective
      rw [Equiv.apply_symm_apply,port,port,← step,advance]

end SymPlGH.Bridge.RotationWheel
