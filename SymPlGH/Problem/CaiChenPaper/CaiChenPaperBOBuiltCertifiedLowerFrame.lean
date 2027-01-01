module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorLowerFrame
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOBuiltSuccessorSource

/-!
# Semantic lower frame of a source-built paper-BO packet

The literal lower frame selected from a source-built packet satisfies
the certified successor interface used by the typed runtime grammar.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under the paper's Block Orthogonality, the source-built successor source has a certified lower
    frame. -/
theorem paperBOBuiltSourcePaidSuccessorSource_certifiedLowerFrame
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
      operation defaultRecord source.val := by
  have hnonempty := source.property.2.1
  have hroom := source.property.2.2
  refine ⟨hnonempty, hroom, ?_, ?_, ?_, ?_, ?_⟩
  · exact paperBOBuiltSourcePaidSuccessorFrameProgram_base P L
      hBO fallback operation hmalTsev defaultRecord source
  · simpa only [paperBOBuiltSourcePaidSuccessorFrameProgram_run] using
      paperBOBuiltSourcePaidSuccessorFrameProgram_markers P L
        hBO fallback operation hmalTsev defaultRecord source
  · simpa only [paperBOBuiltSourcePaidSuccessorFrameProgram_run] using
      paperBOBuiltSourcePaidSuccessorFrameProgram_rows_width P L
        hBO fallback operation hmalTsev hcommon defaultRecord source
  · simpa only [paperBOBuiltSourcePaidSuccessorFrameProgram_run] using
      paperBOBuiltSourcePaidSuccessorFrameProgram_frame P L
        hBO fallback operation hmalTsev hcommon defaultRecord source
  · simpa only [paperBOBuiltSourcePaidSuccessorFrameProgram_run] using
      paperBOBuiltSourcePaidSuccessorFrameProgram_rows_le_source P L
        hBO fallback operation hmalTsev hcommon defaultRecord source

end SymPlGH.Problem.CaiChen
