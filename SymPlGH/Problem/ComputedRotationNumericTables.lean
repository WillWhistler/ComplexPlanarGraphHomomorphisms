module

public import SymPlGH.Problem.ComputedRotationPlane
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumNumericTables
public import PlanarHom.PlanarityLRDirectMachines

/-!
# Numeric tables of the computed LR map

The graph code determines two total successor tables. On a valid graph,
these are exactly the rotation and pairing tables of the computed
numbered map. The input to the table functions carries no embedding or
validity proof.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.PlanarityLRConstraints
open PlanarHom.PlanarityLRDirect
open PlanarHom.RadialPotts.Assembly

noncomputable section

/-- The literal raw dart at a numbered table index. -/
def decodedDart (g : MixedCode)
    (index : Fin (2 * g.edges.length)) :
    PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length) :=
  (dartIndexEquiv g.edges.length).symm index

/-- Rotation successor at a numeric index, computed using LR output bits
and the raw occurrence rotation program. -/
def computedNumericRotationEntry (g : MixedCode)
    (index : Fin (2 * g.edges.length)) : ℕ :=
  let raw := PlanarHom.PlanarityLRDirect.directRotation g
    (decideAligned g).2
    ((decodedDart g index).1.val, (decodedDart g index).2)
  2 * raw.1 + if raw.2 then 1 else 0

/-- The opposite dart of the same occurrence in the same numbering. -/
def computedNumericPairingEntry (g : MixedCode)
    (index : Fin (2 * g.edges.length)) : ℕ :=
  (dartIndexEquiv g.edges.length
    (reversePerm (Fin g.edges.length) (decodedDart g index))).val

/-- Exact raw numeric successor rows, defined on every mixed code. -/
def computedNumericTables (g : MixedCode) : List ℕ × List ℕ :=
  (List.ofFn (computedNumericRotationEntry g),
    List.ofFn (computedNumericPairingEntry g))

/-- The rotation table has two entries per edge. -/
@[simp] theorem computedNumericTables_rotation_length (g : MixedCode) :
    (computedNumericTables g).1.length = 2 * g.edges.length := by
  simp [computedNumericTables]

/-- The pairing table has two entries per edge. -/
@[simp] theorem computedNumericTables_pairing_length (g : MixedCode) :
    (computedNumericTables g).2.length = 2 * g.edges.length := by
  simp [computedNumericTables]

set_option maxHeartbeats 400000 in
/-- Raw computed rotation and typed LR rotation give the same table entry. -/
theorem computedNumericRotationEntry_eq_map
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (index : Fin (2 * g.edges.length)) :
    computedNumericRotationEntry g index =
      ((computedRotationMap g hg).rotation index).val := by
  let dart := decodedDart g index
  have hi : dartIndexEquiv g.edges.length dart = index :=
    Equiv.apply_symm_apply _ index
  have hraw := directRotationRows_erase g hg (decideAligned g).2 dart
  calc
    computedNumericRotationEntry g index =
        2 * (directRotation g (decideAligned g).2 (eraseDart dart)).1 +
          (if (directRotation g (decideAligned g).2 (eraseDart dart)).2
            then 1 else 0) := rfl
    _ = (dartIndexEquiv g.edges.length
        ((directRotationRows g hg (decideAligned g).2).rotation dart)).val := by
          rw [← hraw]
          exact (dartIndexEquiv_val
            ((directRotationRows g hg (decideAligned g).2).rotation dart)).symm
    _ = ((computedRotationMap g hg).rotation index).val := by
          have hstep :
              (dartIndexEquiv g.edges.length
                ((directRotationRows g hg (decideAligned g).2).rotation dart)).val =
                ((computedRotationMap g hg).rotation
                  (dartIndexEquiv g.edges.length dart)).val :=
            congrArg Fin.val (computedRotationMap_rotation_apply g hg dart).symm
          rw [hi] at hstep
          exact hstep

/-- Pairing is exactly the typed reversal at every numeric entry. -/
theorem computedNumericPairingEntry_eq_map
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (index : Fin (2 * g.edges.length)) :
    computedNumericPairingEntry g index =
      ((computedRotationMap g hg).pairing index).val := by
  let dart := decodedDart g index
  have hi : dartIndexEquiv g.edges.length dart = index :=
    Equiv.apply_symm_apply _ index
  calc
    computedNumericPairingEntry g index =
        (dartIndexEquiv g.edges.length
          (reversePerm (Fin g.edges.length) dart)).val := rfl
    _ = ((computedRotationMap g hg).pairing
        (dartIndexEquiv g.edges.length dart)).val :=
          congrArg Fin.val
            (computedRotationMap_pairing_apply g hg dart).symm
    _ = ((computedRotationMap g hg).pairing index).val := by rw [hi]

/-- The total raw rows are exactly the two numeric successor tables of
the proof-side computed map. -/
theorem computedNumericTables_eq_rawPottsTables
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    computedNumericTables g =
      SymPlGH.Problem.Potts.rawPottsTables
        (computedRotationMap g hg) := by
  apply Prod.ext
  · change List.ofFn (computedNumericRotationEntry g) =
      List.ofFn (fun index : Fin (2 * g.edges.length) =>
        ((computedRotationMap g hg).rotation index).val)
    exact congrArg List.ofFn (funext (computedNumericRotationEntry_eq_map g hg))
  · change List.ofFn (computedNumericPairingEntry g) =
      List.ofFn (fun index : Fin (2 * g.edges.length) =>
        ((computedRotationMap g hg).pairing index).val)
    exact congrArg List.ofFn (funext (computedNumericPairingEntry_eq_map g hg))

end
end SymPlGH.Medial
