module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageSignatureList
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedPresentationExtendListQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedNamedQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedSourceQuery

/-!
# Fixed virtual menu for a selective fourth-root mixed source

The five fixed Corollary 7.6 tables are appended after the original
right language as temporary literal rows. The selected-leaf printer
can then replace only exceptional occurrences while copying every
ordinary original `F` row. A later power compiler must remove the
four temporary unary labels using copies of one named original unary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- One fixed presentation with the original right rows followed by
the five ordered Corollary 7.6 menu tables. -/
noncomputable def caiFuCor76MixedVirtualPresentation
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K) : Presentation 2 :=
  P.extend [] (weightedLanguageSignatureList
    (caiFuCor76TargetLanguage table ω))

/-- Every temporary menu table has a literal, fixed right label in
the extended presentation. -/
noncomputable def caiFuCor76MixedVirtualEmbedding
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K) :
    CSPFixedLabelEmbedding
      (caiFuCor76TargetLanguage table ω)
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right) :=
  CSPFixedLabelEmbedding.appendSignatureList
    P.palette.right (caiFuCor76TargetLanguage table ω)

end SymPlGH.Bridge
