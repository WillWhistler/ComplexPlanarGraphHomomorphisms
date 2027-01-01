module

public import SymPlGH.Source.Map.MapRootedAttachmentIncidence
public import SymPlGH.Bridge.RotationRowsFromOrbits
public import SymPlGH.Problem.RotationWheelOriginalCut

/-!
# Measured cuts of an aligned numbered map

The incidence alignment names the original ends and vertices.
Realizing its rotation on the same graph keeps those names,
including the vertex carrier's isolated sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.EdgeOccurrenceAlignment

open SymPlGH.Source.Permutation SymPlGH.Bridge.RotationContour
open SymPlGH.Bridge.RotationWheel
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.CirclePoleChart

variable {V E : Type} {G : MultiGraph V E}
  {code : MapCode} {well : code.WellFormed}
  (align : EdgeOccurrenceAlignment code well G)

/-- The alignment uses source bit false; the rotation rows use true. -/
def rotationDartNumber : Dart E ≃ Fin code.dartCount :=
  (reversePerm E).trans align.dart.symm

/-- The aligned dart of the rotation dart number of `a` is the reverse of `a`. -/
@[simp] theorem dart_rotationDartNumber (a : Dart E) :
    align.dart (align.rotationDartNumber a) = reversePerm E a :=
  align.dart.apply_symm_apply _

/-- The dart numbered by the rotation alignment starts at the first vertex of the corresponding
    dart pair of the host. -/
theorem rotationDartNumber_host (a : Dart E) :
    G.dartVertex (align.dart (align.rotationDartNumber a)) = (G.dartPair a).1 := by
  rw [dart_rotationDartNumber]
  rcases a with ⟨e,b⟩
  cases b <;> rfl

def typedTurn : Equiv.Perm (Dart E) :=
  (align.rotationDartNumber.trans (code.rotationPermutation well)).trans
    align.rotationDartNumber.symm

theorem typedTurn_number (a : Dart E) :
    align.rotationDartNumber (align.typedTurn a) =
      code.rotationPermutation well (align.rotationDartNumber a) :=
  align.rotationDartNumber.apply_symm_apply _

variable [Fintype E] [DecidableEq (Dart E)]

/-- The supplied map's rotation rows on the original graph's actual vertices. -/
def rotationRows : RotationRows G :=
  RotationRows.ofHostOrbits G align.typedTurn (fun a b => by
    rw [sameCycle_congr align.rotationDartNumber align.typedTurn_number,
      align.sameCycle_iff,align.rotationDartNumber_host,align.rotationDartNumber_host])

variable {old : PlaneDrawing G} {r : ℝ} (T : old.Trimming r) (v : V)

/-- Read the original numeric addresses at the actual ports of this cut. -/
def cutDartNumber : T.PortAt v ≃ {a : Fin code.dartCount // G.dartVertex (align.dart a) = v} :=
  (T.originalDart v).trans (Equiv.subtypeEquiv align.rotationDartNumber
    (fun a => by rw [align.rotationDartNumber_host]))

omit [Fintype E] [DecidableEq (Dart E)] in
/-- The cut dart number of an original dart is its rotation dart number. -/
@[simp] theorem cutDartNumber_val (p : T.PortAt v) :
    (align.cutDartNumber T v p).val = align.rotationDartNumber (T.originalDart v p).val := rfl

end SymPlGH.Source.MapCode.EdgeOccurrenceAlignment
