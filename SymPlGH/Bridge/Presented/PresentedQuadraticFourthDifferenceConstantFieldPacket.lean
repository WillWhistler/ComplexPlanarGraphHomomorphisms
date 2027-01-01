module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductScopedLocalPacket
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductLocalValue
public import SymPlGH.Core.Finite.FinitePrimaryPrintedBlockInclusion
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseShift
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetZeroOffsetSpan
public import SymPlGH.Core.Finite.FiniteBooleanFourthDifferenceDotSign
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure
public import SymPlGH.Complexity.Structured.Constant

/-!
# A source-local field packet on the fourth-difference colour group

The nonzero constant field is the first literal field in the coset-quadratic class. Its support is the whole twisted colour
group and its normalized phase is one. The program below prints its
fixed-product local packet at any paid physical scope. The scope may
repeat a global coordinate, and the packet has no affine rows.

This is a local field compiler. It does not assert that every
coset-quadratic field has a printed affine support or a compatible
quadratic table in the original coefficient field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical

abbrev N_presentedQuadraticFourthDifferenceConstantFieldPacket := natBitEncoding
abbrev U_presentedQuadraticFourthDifferenceConstantFieldPacket := unaryNatBitEncoding
abbrev LN_presentedQuadraticFourthDifferenceConstantFieldPacket := listBitEncoding N_presentedQuadraticFourthDifferenceConstantFieldPacket
abbrev Pair_presentedQuadraticFourthDifferenceConstantFieldPacket := prodBitEncoding N_presentedQuadraticFourthDifferenceConstantFieldPacket N_presentedQuadraticFourthDifferenceConstantFieldPacket
abbrev Row_presentedQuadraticFourthDifferenceConstantFieldPacket := prodBitEncoding (listBitEncoding Pair_presentedQuadraticFourthDifferenceConstantFieldPacket) N_presentedQuadraticFourthDifferenceConstantFieldPacket
abbrev Rows_presentedQuadraticFourthDifferenceConstantFieldPacket := listBitEncoding Row_presentedQuadraticFourthDifferenceConstantFieldPacket
noncomputable abbrev E_presentedQuadraticFourthDifferenceConstantFieldPacket {d : ℕ}
    (P : Presentation d) := P.bitEncoding
noncomputable abbrev EL_presentedQuadraticFourthDifferenceConstantFieldPacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (E_presentedQuadraticFourthDifferenceConstantFieldPacket P)
noncomputable abbrev ELL_presentedQuadraticFourthDifferenceConstantFieldPacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (EL_presentedQuadraticFourthDifferenceConstantFieldPacket P)

/-- A fixed palette can choose its local support rows and q/B table
once. At runtime only the global width and ordered physical scope are
read. All fixed cells are printed by a constant TM2 program; the
subsequent scope substitution is the paid compiler. -/
noncomputable def fixedPaletteScopedFieldSourceProgram
    {d : ℕ} (P : Presentation d)
    (rows : List FiniteNetworkCyclicSmith.NumericRow)
    (scalar : P.K) (phases : List P.K)
    (polarRows : List (List P.K)) :
    Program (ℕ × List ℕ) (FixedProductScopedLocalSource P)
      (prodBitEncoding U_presentedQuadraticFourthDifferenceConstantFieldPacket LN_presentedQuadraticFourthDifferenceConstantFieldPacket)
      (fixedProductScopedLocalSourceEncoding P) := by
  let inputEncoding := prodBitEncoding U_presentedQuadraticFourthDifferenceConstantFieldPacket LN_presentedQuadraticFourthDifferenceConstantFieldPacket
  let rowsEncoding :=
    prodBitEncoding Rows_presentedQuadraticFourthDifferenceConstantFieldPacket
      (prodBitEncoding (E_presentedQuadraticFourthDifferenceConstantFieldPacket P)
        (prodBitEncoding (EL_presentedQuadraticFourthDifferenceConstantFieldPacket P) (ELL_presentedQuadraticFourthDifferenceConstantFieldPacket P)))
  let width : Program _ ℕ inputEncoding U_presentedQuadraticFourthDifferenceConstantFieldPacket :=
    projectFirst U_presentedQuadraticFourthDifferenceConstantFieldPacket LN_presentedQuadraticFourthDifferenceConstantFieldPacket
  let scope : Program _ (List ℕ) inputEncoding LN_presentedQuadraticFourthDifferenceConstantFieldPacket :=
    projectSecond U_presentedQuadraticFourthDifferenceConstantFieldPacket LN_presentedQuadraticFourthDifferenceConstantFieldPacket
  let metadata : Program _
      (List FiniteNetworkCyclicSmith.NumericRow ×
        (P.K × (List P.K × List (List P.K))))
      inputEncoding rowsEncoding :=
    constant inputEncoding rowsEncoding
      (rows, (scalar, (phases, polarRows)))
  exact width.fanout (scope.fanout metadata)

/-- The scoped field source program pairs the width with the scoped data. -/
@[simp] theorem fixedPaletteScopedFieldSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (rows : List FiniteNetworkCyclicSmith.NumericRow)
    (scalar : P.K) (phases : List P.K)
    (polarRows : List (List P.K))
    (width : ℕ) (scope : List ℕ) :
    (fixedPaletteScopedFieldSourceProgram P rows scalar
      phases polarRows).run
      (width, scope) =
      (width, (scope, (rows, (scalar,
        (phases, polarRows))))) := by
  simp [fixedPaletteScopedFieldSourceProgram]

/-- Source-paid packet constructor for any fixed local affine and
quadratic table certificate. The certificate's semantic correctness
is a separate source theorem; this program prints its numeric data. -/
noncomputable def fixedPaletteScopedFieldPacketProgram
    {d : ℕ} (P : Presentation d)
    (rows : List FiniteNetworkCyclicSmith.NumericRow)
    (scalar : P.K) (phases : List P.K)
    (polarRows : List (List P.K)) :
    Program (ℕ × List ℕ)
      (FixedProductLocalQuadraticPacket P)
      (prodBitEncoding U_presentedQuadraticFourthDifferenceConstantFieldPacket LN_presentedQuadraticFourthDifferenceConstantFieldPacket)
      (fixedProductLocalQuadraticPacketEncoding P) :=
  (fixedProductScopedLocalPacketProgram P).comp
    (fixedPaletteScopedFieldSourceProgram P rows scalar
      phases polarRows)

/-- The scoped field packet program computes the local packet of the scoped data. -/
@[simp] theorem fixedPaletteScopedFieldPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (rows : List FiniteNetworkCyclicSmith.NumericRow)
    (scalar : P.K) (phases : List P.K)
    (polarRows : List (List P.K))
    (width : ℕ) (scope : List ℕ) :
    (fixedPaletteScopedFieldPacketProgram P rows scalar
      phases polarRows).run (width, scope) =
    (fixedProductScopedLocalPacketProgram P).run
      (width, (scope, (rows, (scalar,
        (phases, polarRows))))) := by
  simp [fixedPaletteScopedFieldPacketProgram]

/-- Paid width and scope frames for one constant-field occurrence. -/
noncomputable def constantFieldScopedSourceProgram
    {d : ℕ} (P : Presentation d) (scalar : P.K) :
    Program (ℕ × List ℕ) (FixedProductScopedLocalSource P)
      (prodBitEncoding U_presentedQuadraticFourthDifferenceConstantFieldPacket LN_presentedQuadraticFourthDifferenceConstantFieldPacket)
      (fixedProductScopedLocalSourceEncoding P) :=
  fixedPaletteScopedFieldSourceProgram P [] scalar [] []

/-- The constant field source has no rows and the constant scalar. -/
@[simp] theorem constantFieldScopedSourceProgram_run
    {d : ℕ} (P : Presentation d) (scalar : P.K)
    (width : ℕ) (scope : List ℕ) :
    (constantFieldScopedSourceProgram P scalar).run
      (width, scope) =
      (width, (scope, ([], (scalar, ([], []))))) := by
  simp [constantFieldScopedSourceProgram]

/-- Standard-TM2 printer for one constant-field packet in the
fixed-product common-modulus coordinate language. -/
noncomputable def constantFieldScopedPacketProgram
    {d : ℕ} (P : Presentation d) (scalar : P.K) :
    Program (ℕ × List ℕ)
      (FixedProductLocalQuadraticPacket P)
      (prodBitEncoding U_presentedQuadraticFourthDifferenceConstantFieldPacket LN_presentedQuadraticFourthDifferenceConstantFieldPacket)
      (fixedProductLocalQuadraticPacketEncoding P) :=
  fixedPaletteScopedFieldPacketProgram P [] scalar [] []

/-- The constant field packet program computes the local packet of the constant source. -/
@[simp] theorem constantFieldScopedPacketProgram_run
    {d : ℕ} (P : Presentation d) (scalar : P.K)
    (width : ℕ) (scope : List ℕ) :
    (constantFieldScopedPacketProgram P scalar).run
      (width, scope) =
      (fixedProductScopedLocalPacketProgram P).run
        (width, (scope, ([], (scalar, ([], []))))) := by
  simp [constantFieldScopedPacketProgram]

end SymPlGH.Bridge
