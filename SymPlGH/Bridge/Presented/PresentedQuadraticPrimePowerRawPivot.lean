module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairStep
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPivotSelection
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Paid unit-entry search on raw homogeneous Gram rows

The dense Smith selector already scans physical prime-power entries.
Its input is an augmented dense system with a unary width. A framed
raw Gram word supplies that width directly, and each source row is
paired with a dummy zero right-hand side. The selector then returns a
unit entry whenever the homogeneous square Gram is nondegenerate.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerRawPivot := natBitEncoding
abbrev PresentedQuadraticPrimePowerRawPivot.NL := listBitEncoding N_presentedQuadraticPrimePowerRawPivot
open PresentedQuadraticPrimePowerRawPivot
abbrev PresentedQuadraticPrimePowerRawPivot.NLL := listBitEncoding NL
abbrev PresentedQuadraticPrimePowerRawPivot.RowEncoding := prodBitEncoding NL N_presentedQuadraticPrimePowerRawPivot
abbrev PresentedQuadraticPrimePowerRawPivot.RowsEncoding := listBitEncoding RowEncoding
abbrev PresentedQuadraticPrimePowerRawPivot.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding RowsEncoding
abbrev SelectorEncoding :=
  prodBitEncoding N_presentedQuadraticPrimePowerRawPivot (prodBitEncoding N_presentedQuadraticPrimePowerRawPivot
    (prodBitEncoding N_presentedQuadraticPrimePowerRawPivot N_presentedQuadraticPrimePowerRawPivot))

/-- The semantic dense-system adapter. Its right-hand sides are
unused by the Gram pivot selector. -/
def rawPrimePowerGramDenseSystem
    (rows : List (List ℕ)) : DenseSystemWord :=
  (rows.length, rows.map fun row => (row, 0))

/-- Standard-TM2 adapter from raw framed Gram rows to the dense
selector's unary-width system encoding. -/
noncomputable def rawPrimePowerGramDenseSystemProgram :
    Program (List (List ℕ)) DenseSystemWord
      NLL DenseEncoding := by
  let width : Program _ ℕ NLL unaryNatBitEncoding :=
    framedListLengthUnary NL
  let row : Program (List ℕ) (List ℕ × ℕ)
      NL RowEncoding :=
    (Program.identity NL).fanout
      (constant NL N_presentedQuadraticPrimePowerRawPivot 0)
  let denseRows : Program _ (List (List ℕ × ℕ))
      NLL RowsEncoding :=
    mapFramedList row
  exact width.fanout denseRows

/-- `rawPrimePowerGramDenseSystemProgram` computes `rawPrimePowerGramDenseSystem`. -/
@[simp] theorem rawPrimePowerGramDenseSystemProgram_run
    (rows : List (List ℕ)) :
    rawPrimePowerGramDenseSystemProgram.run rows =
      rawPrimePowerGramDenseSystem rows := by
  simp [rawPrimePowerGramDenseSystemProgram,
    rawPrimePowerGramDenseSystem]

/-- A prime-power Gram word read as a dense system is valid. -/
theorem rawPrimePowerGramDenseSystem_valid
    (p a width : ℕ) (hp : p.Prime) (_ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ a) width rows) :
    DenseSystemValid (p ^ a)
      (rawPrimePowerGramDenseSystem rows) := by
  constructor
  · exact pow_pos hp.pos a
  · intro row hrow
    obtain ⟨source, hsource, rfl⟩ :=
      List.mem_map.mp hrow
    have hdata := hrows.2 source hsource
    exact ⟨by simpa [rawPrimePowerGramDenseSystem] using
      hdata.1.trans hrows.1.symm,
      pow_pos hp.pos a, hdata.2⟩

/-- The source-paid minimum-valuation selector is callable on
the raw homogeneous Gram word. -/
noncomputable def primePowerRawGramSelectProgram
    (p a : ℕ) :
    Program (List (List ℕ))
      (ℕ × (ℕ × (ℕ × ℕ)))
      NLL SelectorEncoding := by
  let start : Program _ ℕ NLL N_presentedQuadraticPrimePowerRawPivot :=
    constant NLL N_presentedQuadraticPrimePowerRawPivot 0
  exact (densePivotSelectProgram p a).comp
    (start.fanout rawPrimePowerGramDenseSystemProgram)

/-- The Gram select program selects a pivot of the Gram rows. -/
@[simp] theorem primePowerRawGramSelectProgram_run
    (p a : ℕ) (rows : List (List ℕ)) :
    (primePowerRawGramSelectProgram p a).run rows =
      (densePivotSelectProgram p a).run
        (0, rawPrimePowerGramDenseSystem rows) := by
  simp [primePowerRawGramSelectProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
