module

public import SymPlGH.Problem.ComputedRotationNumericTables
public import PlanarHom.RadialPottsMachinePrimitives

/-!
# Arithmetic form of the computed LR map tables

The numbering `2 * edge + side` is decoded using division and remainder
by two. These total formulas are the inputs to the bit-machine compiler.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarHom.Complexity
open PlanarHom.PlanarityLRConstraints
open PlanarHom.PlanarityLRDirect
open PlanarHom.RadialPotts.Assembly
open PlanarHom.PlanarityLRRealization

/-- Decode a numeric dart index without a bound proof. -/
def arithmeticDart (index : ℕ) : ℕ × Bool :=
  (index / 2, decide (index % 2 = 1))

/-- Encode an unchecked edge number and side bit. -/
def arithmeticDartIndex (dart : ℕ × Bool) : ℕ :=
  2 * dart.1 + if dart.2 then 1 else 0

/-- One raw LR rotation-table entry. -/
def arithmeticRotationEntry (g : MixedCode) (index : ℕ) : ℕ :=
  arithmeticDartIndex
    (directRotation g (decideAligned g).2 (arithmeticDart index))

/-- One opposite-dart pairing-table entry. -/
def arithmeticPairingEntry (_g : MixedCode) (index : ℕ) : ℕ :=
  arithmeticDartIndex (PlanarHom.PlanarityRotationCode.reverse (arithmeticDart index))

/-- Both complete tables, enumerated in numeric dart order. -/
def arithmeticTables (g : MixedCode) : List ℕ × List ℕ :=
  ((List.range (2 * g.edges.length)).map (arithmeticRotationEntry g),
    (List.range (2 * g.edges.length)).map (arithmeticPairingEntry g))

/-- Division and remainder invert the typed port numbering. -/
theorem arithmeticDart_dartIndexEquiv
    {m : ℕ} (dart : PlanarHom.MultiGraph.Medial.Dart (Fin m)) :
    arithmeticDart (dartIndexEquiv m dart).val =
      (dart.1.val, dart.2) := by
  rcases dart with ⟨edge, side⟩
  cases side
  · simp [arithmeticDart, dartIndexEquiv_val, dartIndex]
  · simp [arithmeticDart, dartIndexEquiv_val, dartIndex]
    omega

/-- The arithmetic entry agrees with the typed finite-index entry. -/
theorem arithmeticRotationEntry_eq_computed
    (g : MixedCode) (index : Fin (2 * g.edges.length)) :
    arithmeticRotationEntry g index.val =
      computedNumericRotationEntry g index := by
  let dart := decodedDart g index
  have hi : (dartIndexEquiv g.edges.length dart).val = index.val := by
    exact congrArg Fin.val (Equiv.apply_symm_apply _ index)
  simp only [arithmeticRotationEntry, computedNumericRotationEntry,
    arithmeticDartIndex]
  rw [← hi, arithmeticDart_dartIndexEquiv]

/-- The arithmetic pairing entry agrees with edge reversal. -/
theorem arithmeticPairingEntry_eq_computed
    (g : MixedCode) (index : Fin (2 * g.edges.length)) :
    arithmeticPairingEntry g index.val =
      computedNumericPairingEntry g index := by
  let dart := decodedDart g index
  have hi : (dartIndexEquiv g.edges.length dart).val = index.val := by
    exact congrArg Fin.val (Equiv.apply_symm_apply _ index)
  simp only [arithmeticPairingEntry, arithmeticDartIndex,
    computedNumericPairingEntry]
  rw [← hi, arithmeticDart_dartIndexEquiv]
  exact (dartIndexEquiv_val
    (reversePerm (Fin g.edges.length) dart)).symm

/-- Total arithmetic table operation equals the proof-side numeric
table specification, with no validity or planarity premise. -/
theorem arithmeticTables_eq_computedNumericTables (g : MixedCode) :
    arithmeticTables g = computedNumericTables g := by
  apply Prod.ext
  · change (List.range (2 * g.edges.length)).map
        (arithmeticRotationEntry g) =
      List.ofFn (computedNumericRotationEntry g)
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
      List.map_map]
    exact List.map_congr_left (fun index _ =>
      arithmeticRotationEntry_eq_computed g index)
  · change (List.range (2 * g.edges.length)).map
        (arithmeticPairingEntry g) =
      List.ofFn (computedNumericPairingEntry g)
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
      List.map_map]
    exact List.map_congr_left (fun index _ =>
      arithmeticPairingEntry_eq_computed g index)

end SymPlGH.Medial
