module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma54GenericMatrix

/-!
# Paid second clearing stage of Cai–Fu Lemma 5.4

The first triple child is a literal right corolla in its named
three-label source extension. This module lifts the actual equality
caps and parity interpolation resources to that extension, applies
the checked zero-upper-right triple stage, and composes both queries
back to the original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact
open SymPlGH.Core.CaiFu

noncomputable section


/-- The two diagonal marks and their ordered four-port triple child
as a fixed source presentation. -/
def caiFuLemma54TriplePresentation
    (Q : Presentation 2) (u v : Q.K)
    (child : (Fin 4 → Fin 2) → Q.K) : Presentation 2 :=
  (((Q.extend [] [guoWilliamsMarkedDiagonalSignature 1 u]).extend []
    [guoWilliamsMarkedDiagonalSignature 1 v]).extend []
    [caiFuFourTableSignature child])

/-- The first child is genuinely actual in its named presentation. -/
def caiFuLemma54TripleCorolla
    (Q : Presentation 2) (u v : Q.K)
    (child : (Fin 4 → Fin 2) → Q.K) :
    PaletteFormalBoundary
      (caiFuLemma54TriplePresentation Q u v child).palette
      (fun _ : Fin 4 => false) :=
  caiFuAppendedFourCorolla
    ((Q.extend [] [guoWilliamsMarkedDiagonalSignature 1 u]).extend []
      [guoWilliamsMarkedDiagonalSignature 1 v]) child

/-- The triple corolla has the child table as its value. -/
@[simp] theorem caiFuLemma54TripleCorolla_value
    (Q : Presentation 2) (u v : Q.K)
    (child : (Fin 4 → Fin 2) → Q.K) :
    (caiFuLemma54TripleCorolla Q u v child).sourceValue = child :=
  caiFuAppendedFourCorolla_value _ _

end

end SymPlGH.Bridge
