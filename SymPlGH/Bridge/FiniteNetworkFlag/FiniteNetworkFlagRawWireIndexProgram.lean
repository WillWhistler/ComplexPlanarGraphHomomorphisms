module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawShapeFieldsProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid physical wire enumeration

The canonical physical wire list consists of precisely those flag
indices smaller than their paired flag. The shape's raw pairing row
pays for the enumeration and filter.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawWireIndexProgram := natBitEncoding
abbrev FiniteNetworkFlagRawWireIndexProgram.LN := listBitEncoding N_finiteNetworkFlagRawWireIndexProgram
open FiniteNetworkFlagRawWireIndexProgram
abbrev FiniteNetworkFlagRawWireIndexProgram.NN := prodBitEncoding N_finiteNetworkFlagRawWireIndexProgram N_finiteNetworkFlagRawWireIndexProgram
abbrev FiniteNetworkFlagRawWireIndexProgram.LNN := listBitEncoding NN

/-- Pair every physical flag position with its raw pairing entry. -/
noncomputable def finiteNetworkShapeNumberedPairingProgram :
    Program ShapeCode (List (ℕ × ℕ))
      ShapeCode.rawBackedBitEncoding LNN :=
  (enumerateFramedList N_finiteNetworkFlagRawWireIndexProgram).comp finiteNetworkShapePairingProgram

/-- The numbered pairing program lists the pairing with indices. -/
@[simp] theorem finiteNetworkShapeNumberedPairingProgram_run
    (code : ShapeCode) :
    finiteNetworkShapeNumberedPairingProgram.run code =
      ((List.ofFn code.pairing).map Fin.val).mapIdx
        (fun index partner => (index, partner)) := by
  simp [finiteNetworkShapeNumberedPairingProgram]

/-- Filter lower pairing representatives and erase their partners. -/
noncomputable def finiteNetworkShapeWireRepresentativesProgram :
    Program ShapeCode (List ℕ)
      ShapeCode.rawBackedBitEncoding LN :=
  (mapFramedList (projectFirst N_finiteNetworkFlagRawWireIndexProgram N_finiteNetworkFlagRawWireIndexProgram)).comp
    ((filterFramedList lessThan).comp
      finiteNetworkShapeNumberedPairingProgram)

/-- Exact physical wire list as a source-paid framed word. -/
theorem finiteNetworkShapeWireRepresentativesProgram_run
    (code : ShapeCode) :
    finiteNetworkShapeWireRepresentativesProgram.run code =
      code.pairingWireList.map Fin.val := by
  simp only [finiteNetworkShapeWireRepresentativesProgram,
    Program.comp_run, mapFramedList_run,
    filterFramedList_run,
    finiteNetworkShapeNumberedPairingProgram_run]
  rw [List.mapIdx_eq_ofFn]
  simp only [List.length_map, List.length_finRange,
    List.ofFn_eq_map, List.map_map, Function.comp_def]
  have hmap (entries : List (Fin code.flag_count)) :
      (((entries.map fun flag =>
        (flag.val, (code.pairing flag).val)).filter lessThan.run).map
          (projectFirst N_finiteNetworkFlagRawWireIndexProgram N_finiteNetworkFlagRawWireIndexProgram).run) =
        (entries.filter fun flag =>
          decide (flag < code.pairing flag)).map Fin.val := by
    induction entries with
    | nil => rfl
    | cons flag rest ih =>
        have hpred : decide (flag.val < (code.pairing flag).val) =
            decide (flag < code.pairing flag) := rfl
        simp only [List.map_cons, List.filter_cons, lessThan_run, hpred]
        by_cases hp : decide (flag < code.pairing flag) = true
        · simp [hp, ih, projectFirst_run]
        · simp [hp, ih]
  simpa [ShapeCode.pairingWireList] using
    hmap (List.finRange code.flag_count)

/-- The same wire list directly from the complete raw flag-LP word. -/
noncomputable def finiteNetworkFlagRawWireRepresentativesProgram :
    Program FiniteNetworkFlagRawInput (List ℕ)
      finiteNetworkFlagRawInputEncoding LN :=
  finiteNetworkShapeWireRepresentativesProgram.comp
    (projectFirst ShapeCode.rawBackedBitEncoding
      (prodBitEncoding (listBitEncoding unitBitEncoding)
        (listBitEncoding (prodBitEncoding N_finiteNetworkFlagRawWireIndexProgram LN))))

/-- The wire representatives program lists a representative flag of each wire. -/
@[simp] theorem finiteNetworkFlagRawWireRepresentativesProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawWireRepresentativesProgram.run input =
      input.1.pairingWireList.map Fin.val := by
  exact finiteNetworkShapeWireRepresentativesProgram_run input.1

end SymPlGH.Bridge
