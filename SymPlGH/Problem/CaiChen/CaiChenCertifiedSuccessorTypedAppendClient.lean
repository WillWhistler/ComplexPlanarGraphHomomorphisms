module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorPacketNextFrame
public import SymPlGH.Problem.CaiChen.CaiChenTypedRuntimePacketAppend

/-!
# Concrete typed runtime packet append client

The fixed source-paid successor printer supplies the exactness,
original-input byte bound, and next-frame obligations of the typed
runtime grammar. The source's lower-frame certificate is proof
erased from the input word.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- One fixed concrete append client for the checked finite-type
language and common Mal'tsev operation. -/
noncomputable def certifiedSourcePaidSuccessorTypedAppendClient
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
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
  printer := certifiedSourcePaidSuccessorPacketPrinter P L
    certificate hfinite fallback operation hmalTsev hcommon
      tables defaultRecord default
  exact := by
    intro source hroom
    apply certifiedSourcePaidSuccessorPacketPrinter_exact
      P L certificate hfinite fallback operation hmalTsev
      hcommon tables defaultRecord default source
    dsimp only [sourcePaidSuccessorPrefixArity,
      originalMarginalPrefixArity]
    omega
  sourceSize := by
    intro source hroom
    apply certifiedSourcePaidSuccessorPacketPrinter_size_le_source
      P L certificate hfinite fallback operation hmalTsev
      hcommon tables defaultRecord default source
    dsimp only [sourcePaidSuccessorPrefixArity,
      originalMarginalPrefixArity]
    omega
  nextFrame := by
    intro source _ hroomNew hpaidNew
    exact certifiedSourcePaidSuccessorPacketPrinter_nextFrame
      P L certificate hfinite fallback operation hmalTsev
      hcommon tables defaultRecord default source hroomNew
      hpaidNew

end SymPlGH.Problem.CaiChen
