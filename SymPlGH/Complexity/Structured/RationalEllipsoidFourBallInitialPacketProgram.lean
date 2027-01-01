module

public import SymPlGH.Complexity.Structured.RationalIdentityAugmentedRowsProgram
public import SymPlGH.Complexity.Structured.RationalRowOperationProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleCappedFoldProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical initial packet for the normalized ellipsoid decision

The input carries rational equality rows, their right-hand sides,
and one unit marker per column. The marker frame pays for the zero
center and the diagonal shape with diagonal entry four. The output
retains the equality source, adds the empty extra-row source, and
starts the adaptive machine with one precision marker.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalEllipsoidFourBallInitialPacketProgram.Q := ratBitEncoding
open RationalEllipsoidFourBallInitialPacketProgram
abbrev RationalEllipsoidFourBallInitialPacketProgram.QL := listBitEncoding Q
abbrev RationalEllipsoidFourBallInitialPacketProgram.QLL := listBitEncoding QL
abbrev RationalEllipsoidFourBallInitialPacketProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidFourBallInitialPacketProgram.Basic := prodBitEncoding QLL QL
private abbrev Extra := prodBitEncoding QLL UL
abbrev RationalEllipsoidFourBallInitialPacketProgram.Raw := prodBitEncoding Basic UL
private abbrev Source := prodBitEncoding Basic Extra
private abbrev Shape := prodBitEncoding QL QLL
private abbrev Ellipsoid := prodBitEncoding Shape UL
abbrev RationalEllipsoidFourBallInitialPacketProgram.Status :=
  optionBitEncoding (optionBitEncoding unitBitEncoding)
private abbrev Payload := prodBitEncoding Status Ellipsoid
abbrev RationalEllipsoidFourBallInitialPacketProgram.IterationState :=
  rationalEllipsoidAdaptiveOracleIterationStateEncoding

/-- Scale every entry of an identity row by four. -/
noncomputable def rationalFourDiagonalRowProgram :
    Program (List ℚ) (List ℚ) QL QL :=
  rationalListScaleProgram.comp
    ((constant QL Q (4 : ℚ)).fanout (Program.identity QL))

/-- The program multiplies every entry of a row by four. -/
@[simp] theorem rationalFourDiagonalRowProgram_run
    (row : List ℚ) :
    rationalFourDiagonalRowProgram.run row =
      row.map ((4 : ℚ) * ·) := by
  simp [rationalFourDiagonalRowProgram]

/-- Print the diagonal-four shape from a physical column frame. -/
noncomputable def rationalFourDiagonalRowsProgram :
    Program (List Unit) (List (List ℚ)) UL QLL :=
  (mapFramedList rationalFourDiagonalRowProgram).comp
    rationalIdentityRowsProgram

/-- The program prints the matrix `4 I` with one row per marker. -/
@[simp] theorem rationalFourDiagonalRowsProgram_run
    (markers : List Unit) :
    rationalFourDiagonalRowsProgram.run markers =
      (List.range markers.length).map fun row =>
        (List.range markers.length).map fun column =>
          if row = column then (4 : ℚ) else 0 := by
  simp [rationalFourDiagonalRowsProgram,
    rationalIdentityRowsProgram_run,
    rationalFourDiagonalRowProgram_run,
    List.map_map, Function.comp_def]

/-- Print the active, radius-two adaptive initial packet from the
complete raw equality source and physical column frame. -/
noncomputable def rationalEllipsoidFourBallInitialPacketProgram :
    Program
      ((List (List ℚ) × List ℚ) × List Unit)
      (((List (List ℚ) × List ℚ) ×
          (List (List ℚ) × List Unit)) ×
        (Option (Option Unit) ×
          ((List ℚ × List (List ℚ)) × List Unit)))
      Raw IterationState := by
  let basic := projectFirst Basic UL
  let markers := projectSecond Basic UL
  let extra := (constant Raw QLL []).fanout markers
  let source := basic.fanout extra
  let center :=
    (mapFramedList (constant unitBitEncoding Q (0 : ℚ))).comp markers
  let shape := rationalFourDiagonalRowsProgram.comp markers
  let ellipsoid :=
    ((center.fanout shape).fanout (constant Raw UL [()]))
  let payload :=
    (constant Raw Status (some (some ()))).fanout ellipsoid
  exact source.fanout payload

/-- The program prints the initial ellipsoid packet: zero center, shape matrix `4 I`, active status
    and one completed marker. -/
@[simp] theorem rationalEllipsoidFourBallInitialPacketProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) :
    rationalEllipsoidFourBallInitialPacketProgram.run
        ((rows, rhs), markers) =
      (((rows, rhs), ([], markers)),
        (some (some ()),
          ((List.replicate markers.length (0 : ℚ),
            (List.range markers.length).map fun row =>
              (List.range markers.length).map fun column =>
                if row = column then (4 : ℚ) else 0),
            [()]))) := by
  have hcenter :
      markers.map (constant unitBitEncoding Q (0 : ℚ)).run =
        List.replicate markers.length 0 := by
    induction markers with
    | nil => rfl
    | cons marker rest ih =>
        simp only [List.map_cons, constant_run,
          List.length_cons, List.replicate_succ, ih]
  simp [rationalEllipsoidFourBallInitialPacketProgram,
    hcenter]

end SymPlGH.Complexity.Structured
