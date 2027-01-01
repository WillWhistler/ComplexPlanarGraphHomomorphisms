module

public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.RadialSectors

/-!
# One measured direction at each literal face corner

Read consecutive angular ranks in the original vertex chart. A face
walk can visit a vertex more than once and still uses a different
gap at every visit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry PlanarHom.CirclePoleChart
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData (HostDart)
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)] {R : RotationRows G}

namespace MeasuredPlaneDrawing

variable (D : MeasuredPlaneDrawing R) (v : V)

/-- The rank of a host dart in its row. -/
def portRank (a : HostDart G v) : Fin (R.row v).length :=
  (D.row v).rank ((rowPort R v).symm a)

/-- The sorted height row at vertex `v`, read at the port rank of a dart, is the height of that
    dart's ray measured from the vertex pole. -/
theorem height_atRank (a : HostDart G v) :
    (D.row v).sorted (D.portRank v a) = height (D.pole v) (D.ray a.val) := by
  have read := (D.row v).reads ((rowPort R v).symm a)
  change (D.row v).sorted (D.portRank v a) = D.dartHeight ((rowPort R v ((rowPort R v).symm a)).val) at read
  rw [Equiv.apply_symm_apply] at read
  simpa only [MeasuredPlaneDrawing.dartHeight,a.property] using read

def MeasuredFaceCornerDirections.nextPort (a : HostDart G v) : HostDart G v :=
  ⟨R.rotation a.val,(R.rotation_host a.val).trans a.property⟩
open MeasuredFaceCornerDirections

private theorem nextPort_index (a : HostDart G v) :
    (rowPort R v).symm (nextPort (R := R) v a) = finRotate (R.row v).length ((rowPort R v).symm a) := by
  apply (rowPort R v).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [rowPort_succ,Equiv.apply_symm_apply]
  rfl

/-- The first boundary ray of the literal corner in increasing chart order.
The opposite read starts at the next original dart. -/
def faceCornerStart (a : HostDart G v) : HostDart G v :=
  if (D.row v).Forward then a else nextPort (R := R) v a

/-- The last boundary ray of the same literal corner. -/
def faceCornerFinish (a : HostDart G v) : HostDart G v :=
  if (D.row v).Forward then nextPort (R := R) v a else a

/-- The face corner start map at a vertex is injective. -/
theorem faceCornerStart_injective : Function.Injective (D.faceCornerStart v) := by
  by_cases direction : (D.row v).Forward
  · intro a b same
    simpa only [faceCornerStart,ite_eq_left direction] using same
  · intro a b same
    simp only [faceCornerStart,ite_eq_right direction] at same
    exact Subtype.ext (R.rotation.injective (congrArg Subtype.val same))

/-- The port rank of a face corner's finishing dart is the rotation by one of the port rank of its
    starting dart. -/
theorem faceCorner_ranks (a : HostDart G v) :
    D.portRank v (D.faceCornerFinish v a) =
      finRotate (R.row v).length (D.portRank v (D.faceCornerStart v a)) := by
  by_cases direction : (D.row v).Forward
  · simp only [faceCornerStart,faceCornerFinish,ite_eq_left direction,portRank,nextPort_index]
    exact direction _
  · have reverse := (D.row v).order.resolve_left direction
    simp only [faceCornerStart,faceCornerFinish,ite_eq_right direction,portRank,nextPort_index]
    rw [reverse _,Equiv.apply_symm_apply]

end MeasuredPlaneDrawing
end SymPlGH.Bridge.RotationWheel
