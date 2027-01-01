module

public import SymPlGH.Problem.Native.NativeEntranceSignedDeck
public import SymPlGH.Problem.Native.NativeWireDirectoryMates
public import SymPlGH.Problem.Numbered.NumberedSourceOneBankMenu
public import SymPlGH.Problem.NativeSource.NativeSourceOneFixedCoupons
public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.SubdividedCouponRows
public import SymPlGH.Source.Map.MapRootedAttachmentIncidence
public import SymPlGH.Problem.Initial.InitialNativeWireDirectory
public import PlanarHom.PlaneDrawingUnsubdivide
public import SymPlGH.Problem.AlignedMapMeasuredCuts
public import SymPlGH.Problem.CountedWhiteBigonNativeCap
public import SymPlGH.Problem.NativeSource.NativeSourceOneMenuProgram

/-!
# Compute the original comparison key from the numbered cap flag

The selected flag determines its other port in the rotation row.
The two mates identify the actual signed names in the entrance
word directory. The finite lookup uses those two original names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeSourceOneRoster (PrintedEntranceLabel)

abbrev N_entranceComparisonKeyProgram := natBitEncoding
abbrev namesBits_entranceComparisonKeyProgram := listBitEncoding N_entranceComparisonKeyProgram
private abbrev letterBits := prodBitEncoding N_entranceComparisonKeyProgram boolBitEncoding

abbrev tapeBits_entranceComparisonKeyProgram := prodBitEncoding addressedWordBits namesBits_entranceComparisonKeyProgram

abbrev coordinatesBits := prodBitEncoding numericCheckerboardMapBits N_entranceComparisonKeyProgram
/-- The bit encoding of pairs of `tapeBits` and `coordinatesBits`. -/
abbrev entranceComparisonKeyInputBits := prodBitEncoding tapeBits_entranceComparisonKeyProgram coordinatesBits

end SymPlGH.Record

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.Record SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open SymPlGH.Algorithm.Pfaffian

variable {V E Slot : Type} {G : MultiGraph V E} [Fintype E] [DecidableEq (Dart (E × Bool))]
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G.subdivide)
  {width : ℕ} (slots : Slot ≃ Fin width) (endSlot : E → Bool → Slot)

end SymPlGH.TwoSorted.NativeSourceOneRoster
