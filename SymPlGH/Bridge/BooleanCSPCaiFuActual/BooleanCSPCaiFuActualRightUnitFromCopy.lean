module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxFirst

/-!
# A physical right unit unary from the fixed copy connector

The fixed-copy resource includes a left unit unary and a right binary
equality. Closing one equality port against the left unary leaves an
actual right `[1,1]` marker. The generic paid right-signature query
can remove one temporarily named marker from a public target.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The right equality connector capped by the left unit unary is a
literal planar one-port right boundary. -/
def BooleanFiniteCopyResource.rightUnitBoundary
    {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette) :
    PaletteFormalBoundary palette (fun _ : Fin 1 => false) :=
  ((resource.unaryBoundary palette).attachTwoPortAtFirst
    (resource.pairBoundary palette) (by decide)).relabelColour (by
      funext i
      fin_cases i
      rfl)

/-- The capped right connector is exactly `[1,1]`, with scalar one. -/
theorem BooleanFiniteCopyResource.rightUnitBoundary_value
    {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)
    (state : Fin 2) :
    (resource.rightUnitBoundary palette).sourceValue ![state] = 1 := by
  rw [BooleanFiniteCopyResource.rightUnitBoundary,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp_rw [resource.unaryBoundary_value,
    resource.pairBoundary_value]
  fin_cases state <;> simp

/-- One source-paid planar query removes a temporarily named right
unit marker. This discharges the marker's physical realization from
the fixed-copy connector, while the literal right EQ₂ remains a
genuine palette resource. -/
noncomputable def BooleanFiniteCopyResource.rightUnitMarkerQuery
    (P : Presentation 2)
    (resource : BooleanFiniteCopyResource P.palette) :
    SymPlGH.Reduction.Exact.StructuredFiniteQuery
      (planeInputBitEncoding
        (P.extend [] [caiFuRightOneMarkerSignature]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget
        (P.extend [] [caiFuRightOneMarkerSignature]))
      (planarHolantTarget P) := by
  apply caiFuRightSignatureStructuredFiniteQuery P
    caiFuRightOneMarkerSignature
    (resource.rightUnitBoundary P.palette) 1 one_ne_zero
  intro bits
  change Fin 1 → Fin 2 at bits
  simp only [caiFuRightOneMarkerSignature, one_mul]
  change (resource.rightUnitBoundary P.palette).sourceValue bits = 1
  have hbits : bits = ![bits 0] := by
    funext port
    fin_cases port
    rfl
  rw [hbits, resource.rightUnitBoundary_value]

end SymPlGH.Bridge
