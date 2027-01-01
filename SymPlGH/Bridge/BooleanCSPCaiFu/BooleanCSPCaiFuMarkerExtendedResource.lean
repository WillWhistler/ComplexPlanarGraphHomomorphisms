module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualRightUnitFromCopy
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRightResource
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceAdaptiveHardness
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedPresentationExtendQuery

/-!
# A virtual named right marker for the fixed-copy CSP printer

The right unit unary can be appended temporarily and then removed
by the paid actual marker query. The source printer therefore needs
the fixed EQ₂ copy connector and one exact right label per language
symbol, but no preexisting right unit marker label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity.Structured

theorem leftGet_extendRight
    {K : Type} [Field K] (palette : Palette K 2)
    (extra : List (SymPlGH.Statement.Signature K 2))
    (index : Fin palette.left.length) :
    (palette.extend [] extra).left.get
      (Fin.cast (by simp [Palette.extend]) index) =
      palette.left.get index := by
  change (palette.left ++ [])[index.val] = palette.left[index.val]
  exact List.getElem_append_left index.isLt

theorem rightGet_extendRight
    {K : Type} [Field K] (palette : Palette K 2)
    (extra : List (SymPlGH.Statement.Signature K 2))
    (index : Fin palette.right.length) :
    (palette.extend [] extra).right.get
      (Fin.castLE (by simp [Palette.extend]) index) =
      palette.right.get index := by
  change (palette.right ++ extra)[index.val] = palette.right[index.val]
  exact List.getElem_append_left index.isLt

theorem BooleanCSPCaiFuMarkerExtendedResource.signatureTable_cast_of_eq_with_arity
    {K : Type} (first second : SymPlGH.Statement.Signature K 2)
    (h : first = second) (arity : ℕ)
    (hsecond : second.arity = arity)
    (states : Fin arity → Fin 2) :
    first.table (fun i => states (Fin.cast
      ((congrArg SymPlGH.Statement.Signature.arity h).trans hsecond) i)) =
      second.table (fun i => states (Fin.cast hsecond i)) := by
  cases h
  rfl
open BooleanCSPCaiFuMarkerExtendedResource

/-- Appending right symbols retains all three literal fixed-copy
labels and their ordered tables. -/
noncomputable def BooleanFiniteCopyResource.extendRight
    {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)
    (extra : List (SymPlGH.Statement.Signature K 2)) :
    BooleanFiniteCopyResource (palette.extend [] extra) where
  unary := Fin.cast (by simp [Palette.extend]) resource.unary
  ternary := Fin.cast (by simp [Palette.extend]) resource.ternary
  pair := Fin.castLE (by simp [Palette.extend]) resource.pair
  unaryArity := by
    simpa [Palette.extend, List.get_eq_getElem, Fin.cast] using
      resource.unaryArity
  ternaryArity := by
    simpa [Palette.extend, List.get_eq_getElem, Fin.cast] using
      resource.ternaryArity
  pairArity := by
    simpa [Palette.extend, List.get_eq_getElem, Fin.castLE] using
      resource.pairArity
  unaryTable := by
    intro states
    exact (signatureTable_cast_of_eq_with_arity _ _
      (leftGet_extendRight palette extra resource.unary)
      1 resource.unaryArity states).trans
        (resource.unaryTable states)
  ternaryTable := by
    intro states
    exact (signatureTable_cast_of_eq_with_arity _ _
      (leftGet_extendRight palette extra resource.ternary)
      3 resource.ternaryArity states).trans
        (resource.ternaryTable states)
  pairTable := by
    intro states
    exact (signatureTable_cast_of_eq_with_arity _ _
      (rightGet_extendRight palette extra resource.pair)
      2 resource.pairArity states).trans
        (resource.pairTable states)

/-- Fixed right-row names and a fixed copy connector, omitting the
unit marker that the printer requires literally. -/
structure BooleanCSPFixedLanguageCopyRightResource
    {K : Type} [Field K]
    (language : WeightedLanguage K 2)
    (palette : Palette K 2) where
  copy : BooleanFiniteCopyResource palette
  constraintLabel : Fin language.signatureCount → Fin palette.right.length
  constraintArity : ∀ label : Fin language.signatureCount,
    (palette.right.get (constraintLabel label)).arity = language.arity label
  constraintTable : ∀ label : Fin language.signatureCount,
    ∀ states : Fin (language.arity label) → Fin 2,
      (palette.right.get (constraintLabel label)).table
        (fun i => states (Fin.cast (constraintArity label) i)) =
          language.signature label states

/-- The appended literal marker turns the weaker fixed right-row
resource into the exact resource consumed by the printer. -/
noncomputable def BooleanCSPFixedLanguageCopyRightResource.withUnitMarker
    {K : Type} [Field K]
    {language : WeightedLanguage K 2}
    {palette : Palette K 2}
    (resource : BooleanCSPFixedLanguageCopyRightResource language palette) :
    BooleanCSPFixedLanguageRightResource language
      (palette.extend [] [caiFuRightOneMarkerSignature]) where
  copy := resource.copy.extendRight palette [caiFuRightOneMarkerSignature]
  constraintLabel label :=
    Fin.castLE (by simp [Palette.extend]) (resource.constraintLabel label)
  constraintArity := by
    intro label
    simpa [Palette.extend, List.get_eq_getElem, Fin.castLE] using
      resource.constraintArity label
  constraintTable := by
    intro label states
    exact (signatureTable_cast_of_eq_with_arity _ _
      (rightGet_extendRight palette [caiFuRightOneMarkerSignature]
        (resource.constraintLabel label))
      (language.arity label) (resource.constraintArity label) states).trans
        (resource.constraintTable label states)
  markerLabel := ⟨palette.right.length, by simp [Palette.extend]⟩
  markerArity := by
    simp [Palette.extend, caiFuRightOneMarkerSignature,
      List.get_eq_getElem, List.getElem_append_right]
  markerTable := by
    intro states
    have hget :
        (palette.extend [] [caiFuRightOneMarkerSignature]).right.get
          ⟨palette.right.length, by simp [Palette.extend]⟩ =
        caiFuRightOneMarkerSignature := by
      change (palette.right ++ [caiFuRightOneMarkerSignature])[palette.right.length]'(by simp) =
        caiFuRightOneMarkerSignature
      rw [List.getElem_append_right (Nat.le_refl palette.right.length)]
      simp
    exact (signatureTable_cast_of_eq_with_arity _ _ hget 1 rfl states).trans
      (by simp [caiFuRightOneMarkerSignature])

/-- A paid fixed-language planar CSP query that prints with a
temporarily appended right unit marker and then substitutes that
marker by the actual EQ₁--EQ₂ cap. -/
noncomputable def fixedLanguageRawPlanarIncidenceFiniteQueryWithoutMarker
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageCopyRightResource
      language P.palette)
    (signatureEncoding : (arity : ℕ) →
      BitEncoding (Signature P.K 2 arity)) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language)
      (planarHolantTarget P) := by
  let Q := P.extend [] [caiFuRightOneMarkerSignature]
  let printed := fixedLanguageRawPlanarIncidenceFiniteQuery
    Q language resource.withUnitMarker signatureEncoding
  let removed := resource.copy.rightUnitMarkerQuery P
  let sourceCast : StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding Q language)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language)
      (fixedLanguageRawPlanarIncidenceCSPValue Q language) :=
    ({ transformProgram := fixedCSPPresentationExtendForwardProgram P
         caiFuRightOneMarkerSignature language
       recoverProgram := projectSecond
         (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
         (valueBitEncoding P)
       correct := fun _ => by simp only [projectSecond_run]; rfl } :
      ProgramRecovery
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding Q language)
        (valueBitEncoding P) (valueBitEncoding P)
        (fixedLanguageRawPlanarIncidenceCSPValue P language)
        (fixedLanguageRawPlanarIncidenceCSPValue Q language)).toStructuredFiniteQuery 0
  exact removed.comp (printed.comp sourceCast)

end SymPlGH.Bridge
