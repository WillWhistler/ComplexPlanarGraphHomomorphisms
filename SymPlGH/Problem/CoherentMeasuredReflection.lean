module

public import SymPlGH.Problem.Checkerboard.CheckerboardCoherentRotation
public import SymPlGH.Problem.OrientedRibbonCharts
public import SymPlGH.Source.OrientedCyclePairing
public import PlanarHom.PlaneDrawingMap

/-!
# Choose one orientation for the original measured checkerboard drawing

A reflection of the whole plane reverses every measured height order
and carries each named original curve and ray to its reflected image.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom MultiGraph Kasteleyn PlaneOrientation CirclePoleChart PlanarityCircleCrossing
open PlanarityLRRealization RadialPottsAssemblyGeometry PlanarHom.HardcoreLogicGadgets
open SymPlGH.Source.Permutation unitInterval

theorem height_reflectHeight (p q : Plane) :
    height (reflectHeight p) (reflectHeight q) = -height p q := by
  have read : rotate (reflectHeight p) (reflectHeight q) = (-(rotate p q).1,(rotate p q).2) := by
    apply Prod.ext <;> simp only [rotate,reflectHeight_apply,neg_mul,mul_neg] <;> ring
  change (halfPlaneMap (rotate (reflectHeight p) (reflectHeight q))).2 = _
  rw [read]
  change (2 * -(rotate p q).1) / ((1 - (rotate p q).2)^2 + (-(rotate p q).1)^2) =
    -(2 * (rotate p q).1 / ((1 - (rotate p q).2)^2 + (rotate p q).1^2))
  rw [neg_sq,mul_neg,neg_div]

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)] {R : RotationRows G}

namespace MeasuredRotationRow

variable {h : Dart E → ℝ} {v : V} (A : MeasuredRotationRow R h v)

theorem reflect_forward (back : A.Backward) : Function.Semiconj (A.rank.trans Fin.revPerm)
    (finRotate (R.row v).length) (finRotate (R.row v).length) := by
  intro i
  change (A.rank (finRotate _ i)).rev = finRotate _ (A.rank i).rev
  rw [back i]
  have read := finRotate_symm_apply_rev (R.row v).length ((finRotate (R.row v).length).symm (A.rank i))
  rw [Equiv.apply_symm_apply] at read
  exact ((Equiv.eq_symm_apply _).mp read.symm).symm

theorem reflect_backward (forward : A.Forward) : Function.Semiconj (A.rank.trans Fin.revPerm)
    (finRotate (R.row v).length) (finRotate (R.row v).length).symm := by
  intro i
  change (A.rank (finRotate _ i)).rev = (finRotate (R.row v).length).symm (A.rank i).rev
  rw [forward i,finRotate_symm_apply_rev]

/-- Reflect the actual heights and reverse their rank numbers. -/
def reflect {h' : Dart E → ℝ} (negate : ∀ a, h' a = -h a) : MeasuredRotationRow R h' v where
  rank := A.rank.trans Fin.revPerm
  sorted := fun i => -A.sorted i.rev
  increasing := fun _ _ lt => neg_lt_neg (A.increasing (Fin.rev_lt_rev.mpr lt))
  reads := fun i => by
    change -A.sorted (A.rank i).rev.rev = h' ((R.row v).get i)
    rw [Fin.rev_rev,A.reads,negate]
  order := A.order.elim (fun f => Or.inr (A.reflect_backward f)) (fun b => Or.inl (A.reflect_forward b))

end MeasuredRotationRow

namespace MeasuredPlaneDrawing

variable (D : MeasuredPlaneDrawing R)

def reflectedDrawing : PlaneDrawing G :=
  mapPlaneDrawing D.drawing ⟨reflectHeight,reflectHeight.continuous⟩ reflectHeight.injective

theorem reflectedDrawing_dartPath (a : Dart E) (t : I) :
    D.reflectedDrawing.dartPath a t = reflectHeight (D.drawing.dartPath a t) := by
  rcases a with ⟨e,side⟩
  cases side <;> rfl

theorem reflection_add (p q : Plane) : reflectHeight (p + q) = reflectHeight p + reflectHeight q := by
  apply Prod.ext <;> simp [reflectHeight_apply,add_comm]

/-- Reflect the full drawing and its measured rows by one plane map. -/
def reflected : MeasuredPlaneDrawing R where
  drawing := D.reflectedDrawing
  ray := reflectHeight ∘ D.ray
  pole := reflectHeight ∘ D.pole
  unit := fun a => (rayLength_reflectHeight _).trans (D.unit a)
  away := fun a same => D.away a (reflectHeight.injective same)
  germ := fun a => by
    obtain ⟨ε,k,positive,speed,read⟩ := D.germ a
    refine ⟨ε,k,positive,speed,fun t inside => ?_⟩
    change D.reflectedDrawing.dartPath a t = reflectHeight (D.drawing.point (G.dartPair a).1) +
      (k * (t : ℝ)) • reflectHeight (D.ray a)
    rw [D.reflectedDrawing_dartPath,read t inside,reflection_add,reflectHeight_smul]
  poleCircle := fun v => (rayLength_reflectHeight _).trans (D.poleCircle v)
  row := fun v => (D.row v).reflect (fun a => height_reflectHeight _ _)

/-- A backward row becomes forward under reflection of the full drawing. -/
theorem reflected_forward (v : V) (back : (D.row v).Backward) : (D.reflected.row v).Forward := by
  change Function.Semiconj ((D.row v).rank.trans Fin.revPerm) _ _
  exact (D.row v).reflect_forward back

/-- The coherent alternative chooses either the given drawing or
one global reflection to read the printed orientation at every owner. -/
theorem exists_forward_of_coherent
    (coherent : (∀ v, (D.row v).Forward) ∨ ∀ v, (D.row v).Backward) :
    ∃ C : MeasuredPlaneDrawing R, ∀ v, (C.row v).Forward := by
  rcases coherent with forward | backward
  · exact ⟨D,forward⟩
  · exact ⟨D.reflected,fun v => D.reflected_forward v (backward v)⟩

end MeasuredPlaneDrawing
end SymPlGH.Bridge.RotationWheel

namespace SymPlGH.Source.MapCode

open PlanarHom.MultiGraph PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationWheel

end SymPlGH.Source.MapCode
