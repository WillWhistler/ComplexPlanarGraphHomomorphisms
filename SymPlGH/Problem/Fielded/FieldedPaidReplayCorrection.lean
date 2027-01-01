module

public import SymPlGH.Problem.Fielded.FieldedPaidEntranceCorrection
public import SymPlGH.Problem.Chronological.ChronologicalCorrectionLedger

/-!
# Correct the chronological scalar with the original paid field factor
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2450

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k s : ℕ}

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev I := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev Names := listBitEncoding (finBitEncoding s)
abbrev FieldedPaidReplayCorrection.K := D.presentation.field.K
open FieldedPaidReplayCorrection
private abbrev schedule (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

variable (inverseOrder : ScalarLedger G k) (factor : Fin s → ScalarLedger G k)
  (moveNames : Program (FieldedNonzeroConnectedInput D.residuePalette) (List (Fin s))
    (fieldedNonzeroConnectedInputBits D.residuePalette) (listBitEncoding (finBitEncoding s)))

variable (compiler : Program (FieldedNonzeroConnectedInput D.residuePalette) (InitialPaidEntranceReport D)
    (fieldedNonzeroConnectedInputBits D.residuePalette) (initialPaidEntranceReportBits D))
  (chartScale : D.presentation.field.K)

end SymPlGH.Record
