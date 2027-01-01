module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramExtendedResource
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualBinaryTernaryResources

/-!
# Fixed right rows with only left copy labels

Appending a literal right EQ₂ supplies the copy printer's connector
from left EQ₁, left EQ₃, and original right language rows. This
construction proves that the finite-order Gram query has no hidden
right EQ₂ premise on the original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

variable {K : Type} [Field K]

/-- All fixed-language resources except a right equality label or
a right unit marker. -/
structure BooleanCSPFixedLanguageLeftResource
    (language : WeightedLanguage K 2) (palette : Palette K 2) where
  copyOne : CaiFuNamedLeftCopyOne palette
  copyTwo : CaiFuNamedLeftCopyTwo palette
  copyThree : CaiFuTernaryCopyResource palette
  constraintLabel : Fin language.signatureCount → Fin palette.right.length
  constraintArity : ∀ label : Fin language.signatureCount,
    (palette.right.get (constraintLabel label)).arity = language.arity label
  constraintTable : ∀ label : Fin language.signatureCount,
    ∀ states : Fin (language.arity label) → Fin 2,
      (palette.right.get (constraintLabel label)).table
        (fun i => states (Fin.cast (constraintArity label) i)) =
          language.signature label states

theorem original_left_get
    (palette : Palette K 2)
    (index : Fin palette.left.length) :
    (palette.extend [] [caiFuRightEqualitySignature]).left.get
      (Fin.cast (by simp [Palette.extend]) index) =
        palette.left.get index := by
  change (palette.left ++ [])[index.val] = palette.left[index.val]
  exact List.getElem_append_left index.isLt

theorem original_right_get
    (palette : Palette K 2)
    (index : Fin palette.right.length) :
    (palette.extend [] [caiFuRightEqualitySignature]).right.get
      (Fin.castLE (by simp [Palette.extend]) index) =
        palette.right.get index := by
  change (palette.right ++ [caiFuRightEqualitySignature])[index.val] =
    palette.right[index.val]
  exact List.getElem_append_left index.isLt

omit [Field K] in
theorem table_cast
    (first second : Statement.Signature K 2)
    (h : first = second) (arity : ℕ)
    (hsecond : second.arity = arity)
    (states : Fin arity → Fin 2) :
    first.table (fun i => states (Fin.cast
      ((congrArg Statement.Signature.arity h).trans hsecond) i)) =
      second.table (fun i => states (Fin.cast hsecond i)) := by
  cases h
  rfl

/-- A newly appended right EQ₂ and the original left corollas give
the fixed copy resource needed by the printed CSP query. -/
noncomputable def BooleanCSPFixedLanguageLeftResource.withAppendedEquality
    {language : WeightedLanguage K 2}
    {palette : Palette K 2}
    (resource : BooleanCSPFixedLanguageLeftResource language palette) :
    BooleanCSPFixedLanguageCopyRightResource language
      (palette.extend [] [caiFuRightEqualitySignature]) where
  copy := {
    unary := Fin.cast (by simp [Palette.extend]) resource.copyOne.label
    ternary := Fin.cast (by simp [Palette.extend]) resource.copyThree.label
    pair := ⟨palette.right.length, by simp [Palette.extend]⟩
    unaryArity := by
      simpa [Palette.extend, List.get_eq_getElem, Fin.cast] using
        resource.copyOne.arityEq
    ternaryArity := by
      simpa [Palette.extend, List.get_eq_getElem, Fin.cast] using
        resource.copyThree.arityEq
    pairArity := by
      simp [Palette.extend, caiFuRightEqualitySignature,
        List.get_eq_getElem, List.getElem_append_right]
    unaryTable := by
      intro states
      have hstates : states = ![states 0] := by
        funext port
        fin_cases port
        rfl
      rw [hstates]
      exact (table_cast _ _
        (original_left_get palette resource.copyOne.label)
        1 resource.copyOne.arityEq ![states 0]).trans
          (resource.copyOne.table (states 0))
    ternaryTable := by
      intro states
      have hstates : states = ![states 0, states 1, states 2] := by
        funext port
        fin_cases port <;> rfl
      rw [hstates]
      exact (table_cast _ _
        (original_left_get palette resource.copyThree.label)
        3 resource.copyThree.arityEq
        ![states 0, states 1, states 2]).trans
          (resource.copyThree.table (states 0) (states 1) (states 2))
    pairTable := by
      intro states
      have hget :
          (palette.extend [] [caiFuRightEqualitySignature]).right.get
            ⟨palette.right.length, by simp [Palette.extend]⟩ =
          caiFuRightEqualitySignature := by
        change (palette.right ++ [caiFuRightEqualitySignature])[palette.right.length]'(by simp) =
          caiFuRightEqualitySignature
        rw [List.getElem_append_right (Nat.le_refl palette.right.length)]
        simp
      exact (table_cast _ _ hget 2 rfl states).trans
        (by simp [caiFuRightEqualitySignature]) }
  constraintLabel label :=
    Fin.castLE (by simp [Palette.extend]) (resource.constraintLabel label)
  constraintArity := by
    intro label
    simpa [Palette.extend, List.get_eq_getElem, Fin.castLE] using
      resource.constraintArity label
  constraintTable := by
    intro label states
    exact (table_cast _ _
      (original_right_get palette (resource.constraintLabel label))
      (language.arity label) (resource.constraintArity label) states).trans
        (resource.constraintTable label states)

end SymPlGH.Bridge
