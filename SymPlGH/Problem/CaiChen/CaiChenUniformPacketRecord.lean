module

public import SymPlGH.Problem.CaiChen.CaiChenPriorClassPhysicalRecord
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketAt

/-!
# Completed physical record with printed class entries

The numeric scalar request path reads physical class entries. They
are stored with the completed ray table, frame, and cache so that a
later stack-indexed query does not rerun the scalar-specific class
sweep. Every stored entry is paid by the encoded completed source.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A completed physical record with its printed class entries. -/
abbrev OriginalMarginalPacketRecord
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  OriginalMarginalPhysicalRecord P L ×
    List (SplitLocalClassEntry P)

/-- The bit encoding of `OriginalMarginalPacketRecord P L`. -/
noncomputable def originalMarginalPacketRecordEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (OriginalMarginalPacketRecord P L) :=
  prodBitEncoding
    (originalMarginalPhysicalRecordEncoding P L)
    (listBitEncoding (splitLocalClassEntryEncoding P))

/-- Print one scalar-independent packet record from the completed
physical split. This program runs the class sweep at construction
time; later lookups read its encoded output. -/
noncomputable def completedHigherPacketRecordProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d) :
    Program (SplitLocalClassRetained P L scalar)
      (OriginalMarginalPacketRecord P L)
      (splitLocalClassRetainedEncoding P L scalar)
      (originalMarginalPacketRecordEncoding P L) :=
  (completedHigherPhysicalRecordProgram P L scalar).fanout
    (originalMarginalHigherClassSweepProgramAt
      P L scalar fallback operation reset)

/-- The completed record program computes the physical record with printed class entries. -/
@[simp] theorem completedHigherPacketRecordProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (retained : SplitLocalClassRetained P L scalar) :
    (completedHigherPacketRecordProgram P L scalar fallback
      operation reset).run retained =
      ((retained.1.val, retained.2),
        (originalMarginalHigherClassSweepProgramAt
          P L scalar fallback operation reset).run
            retained) := by
  rfl

end SymPlGH.Problem.CaiChen
