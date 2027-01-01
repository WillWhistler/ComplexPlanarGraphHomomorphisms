module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOnePinProjectiveNamedSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLiteralAffineLanguage
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46TernaryHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources
public import SymPlGH.Problem.Nonplanar.NonplanarPinHeredity

/-!
# Literal adjoined equality and pin source for the one-pin terminal

The first right extension is unit right binary equality. The second is
an actual zero or one pin. An original outside-affine row keeps its
numeric label and ordered table throughout both extensions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- Appending right labels preserves a named row's original numeric
index, arity and full ordered table. -/
def CaiFuNamedRightTableResource.extendRight
    {K : Type} [Field K] {palette : Palette K 2}
    {arity : ℕ} {table : (Fin arity → Fin 2) → K}
    (right : CaiFuNamedRightTableResource palette arity table)
    (extra : List (Statement.Signature K 2)) :
    CaiFuNamedRightTableResource (palette.extend [] extra)
      arity table := by
  let label : Fin (palette.extend [] extra).right.length :=
    ⟨right.label.val, by
      simp [Palette.extend]
      omega⟩
  have hget : (palette.extend [] extra).right.get label =
      palette.right.get right.label := by
    simp [label, Palette.extend, List.get_eq_getElem,
      List.getElem_append_left]
  refine ⟨label, (congrArg Statement.Signature.arity hget).trans
    right.arityEq, fun bits => ?_⟩
  have htable (s : Statement.Signature K 2)
      (hs : s = palette.right.get right.label)
      (e : s.arity = arity) :
      s.table (bits ∘ Fin.cast e) = table bits := by
    cases hs
    exact right.tableEq bits
  exact htable _ hget _

/-- The original right row selected by the global affine failure is
still a named row in the doubly extended literal host. The terminal
has one fixed copy bound, at least four, and its projective unary has
a source-paid one-query elimination in that bounded host. -/
theorem caiFuLiteralPinEquality_exists_namedProjectiveTerminal
    (P : Presentation 2) (pinColour : Fin 2)
    (hnot : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P
      (languageOfList P.palette.right))) :
    let pinSig : Statement.Signature P.K 2 :=
      ⟨1, pinSignature (F := P.K) pinColour⟩
    let host := (P.extend []
      [caiFuRightEqualitySignature (F := P.K)]).extend [] [pinSig]
    ∃ label : Fin P.palette.right.length,
      (¬ IsCFGWBinaryAffine Complex.I
        ((fixedLanguageSymbolSignature P
          (languageOfList P.palette.right) label).map
            (presentationComplexEmbedding P))) ∧
      ∃ bound : ℕ, 4 ≤ bound ∧
        CaiFuPhysicalProjectiveTerminal
          (caiFuBoundedCopyPresentation host bound) := by
  dsimp only
  let pinSig : Statement.Signature P.K 2 :=
    ⟨1, pinSignature (F := P.K) pinColour⟩
  let eqSig := caiFuRightEqualitySignature (F := P.K)
  let wired := P.extend [] [eqSig]
  let host := wired.extend [] [pinSig]
  obtain ⟨label, houtside⟩ :=
    exists_literalComplexNonaffine_of_noCertificate
      P (languageOfList P.palette.right) hnot
  let original := P.palette.right.get label
  let named : CaiFuNamedRightTableResource P.palette
      original.arity original.table :=
    ⟨label, rfl, fun _ => rfl⟩
  let hosted := (named.extendRight [eqSig]).extendRight [pinSig]
  let namedPin := caiFuAppendedNamedRightTable wired pinSig
  let namedEquality :=
    (caiFuAppendedNamedRightTable P eqSig).extendRight [pinSig]
  let bound := max 4 original.arity
  let boundedPin :=
    (namedPin.inBoundedCopy host 1 bound pinSig.table).boundary
  let boundedEquality :=
    (namedEquality.inBoundedCopy host 2 bound eqSig.table).boundary
  have hpin (state : Fin 2) :
      boundedPin.sourceValue ![state] =
        if state = pinColour then (1 : P.K) else 0 := by
    have hvalue := (namedPin.inBoundedCopy host 1 bound
      pinSig.table).boundary_table ![state]
    change boundedPin.sourceValue ![state] =
      pinSig.table ![state] at hvalue
    exact hvalue.trans rfl
  have hequality (x y : Fin 2) :
      boundedEquality.sourceValue ![x, y] =
        if x = y then (1 : P.K) else 0 := by
    have hvalue := (namedEquality.inBoundedCopy host 2 bound
      eqSig.table).boundary_table ![x, y]
    change boundedEquality.sourceValue ![x, y] =
      eqSig.table ![x, y] at hvalue
    exact hvalue.trans rfl
  have houtsideHosted : ¬ IsCFGWBinaryAffine Complex.I
      ⟨original.arity,
        fun bits => presentationComplexEmbedding host
          (original.table bits)⟩ := by
    change ¬ IsCFGWBinaryAffine Complex.I
      ⟨original.arity, fun bits =>
        presentationComplexEmbedding P (original.table bits)⟩ at houtside
    change ¬ IsCFGWBinaryAffine Complex.I
      ⟨original.arity, fun bits =>
        presentationComplexEmbedding P (original.table bits)⟩
    exact houtside
  have hterminal : CaiFuPhysicalProjectiveTerminal
      (caiFuBoundedCopyPresentation host bound) := by
    exact hosted.projectiveTerminal_of_actualRightPin
      host original.arity original.table pinColour
      boundedPin 1 one_ne_zero hpin boundedEquality hequality
      houtsideHosted
  exact ⟨label, houtside, bound, by dsimp [bound]; omega,
    hterminal⟩

/-- The source-facing statement without exposing the selected
original label. -/
theorem caiFuLiteralPinEquality_exists_projectiveTerminal
    (P : Presentation 2) (pinColour : Fin 2)
    (hnot : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P
      (languageOfList P.palette.right))) :
    let pinSig : Statement.Signature P.K 2 :=
      ⟨1, pinSignature (F := P.K) pinColour⟩
    let host := (P.extend []
      [caiFuRightEqualitySignature (F := P.K)]).extend [] [pinSig]
    ∃ bound : ℕ, 4 ≤ bound ∧
      CaiFuPhysicalProjectiveTerminal
        (caiFuBoundedCopyPresentation host bound) := by
  obtain ⟨_label, _houtside, bound, hbound, terminal⟩ :=
    caiFuLiteralPinEquality_exists_namedProjectiveTerminal
      P pinColour hnot
  exact ⟨bound, hbound, terminal⟩

end SymPlGH.Bridge
