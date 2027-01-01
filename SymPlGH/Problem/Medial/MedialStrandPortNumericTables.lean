module

public import SymPlGH.Problem.Medial.MedialStrandPortMap
public import SymPlGH.Problem.ComputedRotationArithmeticTables

/-!
# Numeric successor rows for medial strand ports

The two port moves are computed from a source map's numeric rotation
and pairing rows. The first row pairs physical darts while preserving
the port side. The second switches side and uses the predecessor or
successor in the source vertex rotation.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open SymPlGH.Problem.PottsMedial
open SymPlGH.Algorithm.Pfaffian
open PlanarHom.RadialPotts.Assembly
open scoped Classical

/-- One opposite-port successor from arbitrary numeric map tables. -/
def numericStrandPortOpposite
    (tables : List ℕ × List ℕ) (index : ℕ) : ℕ :=
  let dart := arithmeticDart index
  arithmeticDartIndex
    (tables.2[dart.1]?.getD 0, dart.2)

/-- One wire successor from arbitrary numeric map tables. -/
def numericStrandPortWire
    (tables : List ℕ × List ℕ) (index : ℕ) : ℕ :=
  let dart := arithmeticDart index
  if dart.2 then
    arithmeticDartIndex
      (tables.1[dart.1]?.getD 0, false)
  else
    arithmeticDartIndex (tables.1.idxOf dart.1, true)

/-- The complete port successor rows, with two ports per source dart. -/
def numericStrandPortTables
    (tables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ((List.range (2 * tables.1.length)).map
      (numericStrandPortOpposite tables),
    (List.range (2 * tables.1.length)).map
      (numericStrandPortWire tables))

private theorem numeric_rotation_predecessor
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    (numericSuccessorTable code.rotation).idxOf dart.val =
      ((code.rotationPermutation hwell).symm dart).val := by
  let previous := (code.rotationPermutation hwell).symm dart
  have hprevious : code.rotation previous = dart :=
    (code.rotationPermutation hwell).apply_symm_apply dart
  have hnodup : (numericSuccessorTable code.rotation).Nodup := by
    change (List.ofFn (fun dart : Fin code.dartCount =>
      (code.rotation dart).val)).Nodup
    rw [List.nodup_ofFn]
    intro first second heq
    exact hwell.1.1 (Fin.ext heq)
  have hindex := List.get_idxOf hnodup
    (⟨previous.val, by simp⟩ :
      Fin (numericSuccessorTable code.rotation).length)
  simpa [numericSuccessorTable, previous, hprevious] using hindex

/-- The numeric opposite move agrees with the rotation of the strand port map. -/
theorem numericStrandPortOpposite_mapCode
    (code : MapCode) (hwell : code.WellFormed)
    (index : Fin (2 * code.dartCount)) :
    numericStrandPortOpposite
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) index.val =
      ((strandPortMap code hwell).rotation index).val := by
  let port := (dartIndexEquiv code.dartCount).symm index
  have hi : (dartIndexEquiv code.dartCount port).val = index.val :=
    congrArg Fin.val (Equiv.apply_symm_apply _ index)
  have hstep := strandPortMap_rotation_apply code hwell port
  calc
    numericStrandPortOpposite
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) index.val =
      arithmeticDartIndex
        ((code.pairing port.1).val, port.2) := by
          rw [← hi]
          unfold numericStrandPortOpposite
          rw [arithmeticDart_dartIndexEquiv]
          simp [numericSuccessorTable]
    _ = (dartIndexEquiv code.dartCount
        (oppositePorts (code.pairingPermutation hwell) port)).val := by
          cases port with
          | mk dart side =>
            simp [arithmeticDartIndex, oppositePorts,
              dartIndexEquiv_val, dartIndex]
    _ = ((strandPortMap code hwell).rotation index).val := by
          have hiFin : dartIndexEquiv code.dartCount port = index := Fin.ext hi
          exact congrArg Fin.val
            (hstep.symm.trans (congrArg (strandPortMap code hwell).rotation hiFin))

/-- The numeric wire move agrees with the pairing of the strand port map. -/
theorem numericStrandPortWire_mapCode
    (code : MapCode) (hwell : code.WellFormed)
    (index : Fin (2 * code.dartCount)) :
    numericStrandPortWire
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) index.val =
      ((strandPortMap code hwell).pairing index).val := by
  let port := (dartIndexEquiv code.dartCount).symm index
  have hi : (dartIndexEquiv code.dartCount port).val = index.val :=
    congrArg Fin.val (Equiv.apply_symm_apply _ index)
  have hstep := strandPortMap_pairing_apply code hwell port
  calc
    numericStrandPortWire
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) index.val =
      (dartIndexEquiv code.dartCount
        (wirePairing (code.rotationPermutation hwell) port)).val := by
          rw [← hi]
          rcases port with ⟨dart, side⟩
          cases side
          · unfold numericStrandPortWire
            rw [arithmeticDart_dartIndexEquiv]
            simp [arithmeticDartIndex, wirePairing,
              dartIndexEquiv_val, dartIndex,
              numeric_rotation_predecessor code hwell]
          · unfold numericStrandPortWire
            rw [arithmeticDart_dartIndexEquiv]
            simp [arithmeticDartIndex, wirePairing,
              dartIndexEquiv_val, dartIndex,
              numericSuccessorTable]
    _ = ((strandPortMap code hwell).pairing index).val := by
          have hiFin : dartIndexEquiv code.dartCount port = index := Fin.ext hi
          exact congrArg Fin.val
            (hstep.symm.trans (congrArg (strandPortMap code hwell).pairing hiFin))

/-- The total numeric port rows equal the two proof-side successor
tables of the strand carrier for every well-formed source map. -/
theorem numericStrandPortTables_mapCode
    (code : MapCode) (hwell : code.WellFormed) :
    numericStrandPortTables
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) =
      (numericSuccessorTable (strandPortMap code hwell).rotation,
        numericSuccessorTable (strandPortMap code hwell).pairing) := by
  apply Prod.ext
  · simp only [numericStrandPortTables, numericSuccessorTable_length,
      strandPortMap_dartCount]
    change (List.range (2 * code.dartCount)).map
        (numericStrandPortOpposite
          (numericSuccessorTable code.rotation,
            numericSuccessorTable code.pairing)) =
      List.ofFn (fun index : Fin (2 * code.dartCount) =>
        ((strandPortMap code hwell).rotation index).val)
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
      List.map_map]
    exact List.map_congr_left (fun index _ =>
      numericStrandPortOpposite_mapCode code hwell index)
  · simp only [numericStrandPortTables, numericSuccessorTable_length,
      strandPortMap_dartCount]
    change (List.range (2 * code.dartCount)).map
        (numericStrandPortWire
          (numericSuccessorTable code.rotation,
            numericSuccessorTable code.pairing)) =
      List.ofFn (fun index : Fin (2 * code.dartCount) =>
        ((strandPortMap code hwell).pairing index).val)
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
      List.map_map]
    exact List.map_congr_left (fun index _ =>
      numericStrandPortWire_mapCode code hwell index)

end SymPlGH.Medial
