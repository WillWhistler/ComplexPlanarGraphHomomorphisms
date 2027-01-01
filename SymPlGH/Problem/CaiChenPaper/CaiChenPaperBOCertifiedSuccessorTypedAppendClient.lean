module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorTypedAppendClient
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorPacketNextFrame

/-!
# Typed runtime packet append client under paper BO

The fixed successor printer has exact rows, an original-input byte
bound, and a certified next frame. It therefore satisfies the typed
packet append interface without a finite-frame hypothesis.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The typed packet append client under the paper's purified BO hypothesis. -/
noncomputable def certifiedSourcePaidSuccessorTypedAppendClientOfPaperBO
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
    (tables : MalTsevPaletteTables L operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d) :
    TypedRuntimePacketAppendClient P L fallback operation
      defaultRecord where
  printer := certifiedSourcePaidSuccessorPacketPrinterOfPaperBO P L
    hBO fallback operation hmalTsev hcommon
      tables defaultRecord default
  exact := by
    intro source hroom
    apply certifiedSourcePaidSuccessorPacketPrinter_exact_of_paperBO
      P L hBO fallback operation hmalTsev
      hcommon tables defaultRecord default source
    dsimp only [sourcePaidSuccessorPrefixArity,
      originalMarginalPrefixArity]
    omega
  sourceSize := by
    intro source hroom
    apply certifiedSourcePaidSuccessorPacketPrinter_size_le_source_of_paperBO
      P L hBO fallback operation hmalTsev
      hcommon tables defaultRecord default source
    dsimp only [sourcePaidSuccessorPrefixArity,
      originalMarginalPrefixArity]
    omega
  nextFrame := by
    intro source _ hroomNew hpaidNew
    exact certifiedSourcePaidSuccessorPacketPrinter_nextFrame_of_paperBO
      P L hBO fallback operation hmalTsev
      hcommon tables defaultRecord default source hroomNew
      hpaidNew


end SymPlGH.Problem.CaiChen
