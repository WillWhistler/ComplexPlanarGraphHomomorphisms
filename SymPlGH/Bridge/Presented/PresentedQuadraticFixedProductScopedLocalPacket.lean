module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductLocalScopeRow
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductScopePhaseTable
public import SymPlGH.Bridge.Presented.PresentedQuadraticCoefficientWordSemantic
/-!
# One source-paid local affine-quadratic packet

A source-local signature has one ordered physical scope, affine support
rows on its ports, a scalar, and a normalized quadratic q/B table on
the same ports. This standard-TM2 program pulls both support and phase
into the common global coordinate word and prints a
`FixedProductLocalQuadraticPacket`. It does not classify or discover a
quadratic signature; the local coset and table certificates are the
explicit input obligations of a palette client.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical

abbrev N_presentedQuadraticFixedProductScopedLocalPacket := natBitEncoding
abbrev U_presentedQuadraticFixedProductScopedLocalPacket := unaryNatBitEncoding
abbrev LN_presentedQuadraticFixedProductScopedLocalPacket := listBitEncoding N_presentedQuadraticFixedProductScopedLocalPacket
abbrev Pair_presentedQuadraticFixedProductScopedLocalPacket := prodBitEncoding N_presentedQuadraticFixedProductScopedLocalPacket N_presentedQuadraticFixedProductScopedLocalPacket
abbrev Row_presentedQuadraticFixedProductScopedLocalPacket := prodBitEncoding (listBitEncoding Pair_presentedQuadraticFixedProductScopedLocalPacket) N_presentedQuadraticFixedProductScopedLocalPacket
abbrev Rows_presentedQuadraticFixedProductScopedLocalPacket := listBitEncoding Row_presentedQuadraticFixedProductScopedLocalPacket
noncomputable abbrev E_presentedQuadraticFixedProductScopedLocalPacket {d : ℕ}
    (P : Presentation d) := P.bitEncoding
noncomputable abbrev EL_presentedQuadraticFixedProductScopedLocalPacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (E_presentedQuadraticFixedProductScopedLocalPacket P)
noncomputable abbrev ELL_presentedQuadraticFixedProductScopedLocalPacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (EL_presentedQuadraticFixedProductScopedLocalPacket P)
noncomputable abbrev PresentedQuadraticFixedProductScopedLocalPacket.Table {d : ℕ}
    (P : Presentation d) := prodBitEncoding (EL_presentedQuadraticFixedProductScopedLocalPacket P) (ELL_presentedQuadraticFixedProductScopedLocalPacket P)
open PresentedQuadraticFixedProductScopedLocalPacket
noncomputable abbrev PresentedQuadraticFixedProductScopedLocalPacket.Meta {d : ℕ}
    (P : Presentation d) := prodBitEncoding (E_presentedQuadraticFixedProductScopedLocalPacket P) (Table P)
noncomputable abbrev Data_presentedQuadraticFixedProductScopedLocalPacket {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding LN_presentedQuadraticFixedProductScopedLocalPacket (prodBitEncoding Rows_presentedQuadraticFixedProductScopedLocalPacket (Meta P))

/-- Unary-paid global width, physical scope, local affine support
rows, and local scalar/phase/polarization data. The row and q/B
frames need not be valid for the total program to run. -/
abbrev FixedProductScopedLocalSource
    {d : ℕ} (P : Presentation d) :=
  ℕ × (List ℕ ×
    (List FiniteNetworkCyclicSmith.NumericRow ×
      (P.K × (List P.K × List (List P.K)))))

/-- The bit encoding of `FixedProductScopedLocalSource P`. -/
noncomputable abbrev fixedProductScopedLocalSourceEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (FixedProductScopedLocalSource P) :=
  prodBitEncoding U_presentedQuadraticFixedProductScopedLocalPacket (Data_presentedQuadraticFixedProductScopedLocalPacket P)

/-- The mathematical packet printed by the costed scope compiler. -/
noncomputable def fixedProductScopedLocalPacket
    {d : ℕ} (P : Presentation d)
    (input : FixedProductScopedLocalSource P) :
    FixedProductLocalQuadraticPacket P :=
  (fixedProductScopeRows input.2.1 input.2.2.1,
    (input.2.2.2.1,
      P.fixedProductScopePhaseTableProgram.run
        (input.1, (input.2.1, input.2.2.2.2))))

/-- Common-coordinate local-packet compilation. The unary width
encodes the output table dimensions, while source list frames pay for
every affine row, physical port and local field cell. -/
noncomputable def fixedProductScopedLocalPacketProgram
    {d : ℕ} (P : Presentation d) :
    Program (FixedProductScopedLocalSource P)
      (FixedProductLocalQuadraticPacket P)
      (fixedProductScopedLocalSourceEncoding P)
      (fixedProductLocalQuadraticPacketEncoding P) := by
  let width : Program _ ℕ _ U_presentedQuadraticFixedProductScopedLocalPacket :=
    projectFirst U_presentedQuadraticFixedProductScopedLocalPacket (Data_presentedQuadraticFixedProductScopedLocalPacket P)
  let data : Program _
      (List ℕ × (List FiniteNetworkCyclicSmith.NumericRow ×
        (P.K × (List P.K × List (List P.K))))) _
      (Data_presentedQuadraticFixedProductScopedLocalPacket P) :=
    projectSecond U_presentedQuadraticFixedProductScopedLocalPacket (Data_presentedQuadraticFixedProductScopedLocalPacket P)
  let scope : Program _ (List ℕ) _ LN_presentedQuadraticFixedProductScopedLocalPacket :=
    (projectFirst LN_presentedQuadraticFixedProductScopedLocalPacket (prodBitEncoding Rows_presentedQuadraticFixedProductScopedLocalPacket (Meta P))).comp
      data
  let rest : Program _
      (List FiniteNetworkCyclicSmith.NumericRow ×
        (P.K × (List P.K × List (List P.K)))) _
      (prodBitEncoding Rows_presentedQuadraticFixedProductScopedLocalPacket (Meta P)) :=
    (projectSecond LN_presentedQuadraticFixedProductScopedLocalPacket (prodBitEncoding Rows_presentedQuadraticFixedProductScopedLocalPacket (Meta P))).comp
      data
  let localRows : Program _ (List FiniteNetworkCyclicSmith.NumericRow) _ Rows_presentedQuadraticFixedProductScopedLocalPacket :=
    (projectFirst Rows_presentedQuadraticFixedProductScopedLocalPacket (Meta P)).comp rest
  let metadata : Program _
      (P.K × (List P.K × List (List P.K))) _
      (Meta P) :=
    (projectSecond Rows_presentedQuadraticFixedProductScopedLocalPacket (Meta P)).comp rest
  let scalar : Program _ P.K _ (E_presentedQuadraticFixedProductScopedLocalPacket P) :=
    (projectFirst (E_presentedQuadraticFixedProductScopedLocalPacket P) (Table P)).comp metadata
  let table : Program _
      (List P.K × List (List P.K)) _ (Table P) :=
    (projectSecond (E_presentedQuadraticFixedProductScopedLocalPacket P) (Table P)).comp metadata
  let globalRows : Program _ (List FiniteNetworkCyclicSmith.NumericRow) _ Rows_presentedQuadraticFixedProductScopedLocalPacket :=
    fixedProductScopeRowsProgram.comp
      (scope.fanout localRows)
  let globalTable : Program _
      (List P.K × List (List P.K)) _ (Table P) :=
    P.fixedProductScopePhaseTableProgram.comp
      (width.fanout (scope.fanout table))
  exact globalRows.fanout (scalar.fanout globalTable)

/-- The local packet program computes the affine-quadratic packet of a source-local signature. -/
@[simp] theorem fixedProductScopedLocalPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (input : FixedProductScopedLocalSource P) :
    (fixedProductScopedLocalPacketProgram P).run input =
      fixedProductScopedLocalPacket P input := by
  simp [fixedProductScopedLocalPacketProgram,
    fixedProductScopedLocalPacket]

end SymPlGH.Bridge
