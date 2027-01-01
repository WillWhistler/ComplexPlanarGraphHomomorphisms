module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityFinalRosterSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources

/-!
# Literal temporary right equality in an appended fixed roster

The complete incidence source stores the original right language in
order, followed by the single temporary unit EQ₂ table. Its numeric
label is the original roster length, so the paid scan can use a fixed
first-label selector.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

theorem signature_table_cast_congr {K : Type}
    (first second : SymPlGH.Statement.Signature K 2)
    (heq : first = second)
    (hfirst : first.arity = 2) (hsecond : second.arity = 2)
    (bits : Fin 2 → Fin 2) :
    first.table (bits ∘ Fin.cast hfirst) =
      second.table (bits ∘ Fin.cast hsecond) := by
  cases heq
  rfl

/-- The appended right equality is literally a binary unit equality,
at the first label after the original ordered roster. -/
noncomputable def caiFuAppendedRightEqualityLiteralData
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2)) :
    RightEqualityLiteralData
      (languageOfList (old ++ [caiFuRightEqualitySignature (F := P.K)])) where
  label := ⟨old.length, by simp [languageOfList]⟩
  binary := by
    simp [languageOfList, caiFuRightEqualitySignature]
  table := by
    intro bits
    let label : Fin (old ++ [caiFuRightEqualitySignature (F := P.K)]).length :=
      ⟨old.length, by simp⟩
    have hget :
        (old ++ [caiFuRightEqualitySignature (F := P.K)]).get label =
          caiFuRightEqualitySignature (F := P.K) := by
      rw [List.get_eq_getElem, List.getElem_append_right (le_refl old.length)]
      simp
    have hb : ((old ++ [caiFuRightEqualitySignature (F := P.K)]).get
        label).arity = 2 := by
      rw [hget]
      rfl
    change ((old ++ [caiFuRightEqualitySignature (F := P.K)]).get
      label).table (bits ∘ Fin.cast hb) =
        if bits 0 = bits 1 then (1 : P.K) else 0
    exact (signature_table_cast_congr _ _ hget hb rfl bits).trans
      (by rfl)

/-- The label of the appended right equality is `old.length`. -/
@[simp] theorem caiFuAppendedRightEqualityLiteralData_label
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2)) :
    (caiFuAppendedRightEqualityLiteralData P old).label.val =
      old.length := rfl

end SymPlGH.Bridge
