module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55CrossingBinary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossPaid
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53TwoMarkedDiagonal

/-!
# The hard binary at its literal transformed palette label

The temporary diagonal and crossing are consecutive right labels.
The Hadamard transform preserves the binary entry's label index and
ordered arity. A fixed one-table CSP substitution embeds its hard
instances in the full transformed right language.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem

/-- The full transformed right language contains the hard binary
at the label of the appended diagonal. -/
theorem caiFuTheorem55_crossingBinary_appendedLanguageHard
    (P : Presentation 2) [CharZero P.K] :
    let D := guoWilliamsMarkedDiagonalSignature (6 : P.K) 2
    let S := (P.extend [] [D]).extend [] [caiFuSparseCrossingSignature]
    let Q := Holographic.presentation S (caiFuHadamardMatrix (F := P.K))
    CheckedRawCSPStructuredTuringHard Q (languageOfList Q.palette.right) := by
  let D := guoWilliamsMarkedDiagonalSignature (6 : P.K) 2
  let S := (P.extend [] [D]).extend [] [caiFuSparseCrossingSignature]
  let H := caiFuHadamardMatrix (F := P.K)
  let Q := Holographic.presentation S H
  let L := languageOfList Q.palette.right
  let label : Fin Q.palette.right.length := ⟨P.palette.right.length, by
    simp [Q, S, D, Holographic.presentation, Holographic.palette, Presentation.extend, Palette.extend]⟩
  have lookup : Q.palette.right.get label = Holographic.rightSignature H D := by
    change (S.palette.right.map (Holographic.rightSignature H)).get label = _
    change (((P.palette.right ++ [D]) ++ [caiFuSparseCrossingSignature]).map
      (Holographic.rightSignature H))[P.palette.right.length] = _
    rw [List.getElem_map, List.getElem_append_left (by simp),
      List.getElem_append_right (by rfl)]
    simp
  let hArity : (Q.palette.right.get label).arity = 2 := congrArg SymPlGH.Statement.Signature.arity lookup
  let table (word : Fin 2 → Fin 2) : Q.K := if word 0 = word 1 then 2 else 1
  have read (word : Fin 2 → Fin 2) :
      (Q.palette.right.get label).table (word ∘ Fin.cast hArity) = table word :=
    (caiFuLemma53MarkedSignature_cast _ _ lookup word).trans (caiFuHadamard_rightDiagonalSixTwo_table (K := P.K) word)
  have realized : NonplanarRealizable L 2 table := by
    have tableEq : table = fun assignment => (L.signature label) (assignment ∘ Fin.cast hArity) :=
      (funext read).symm
    rw [tableEq]
    exact NonplanarRealizable.reindex (NonplanarRealizable.generator (L := L) label) (Fin.cast hArity)
  exact checkedRawCSPStructuredTuringHard_of_realizableFixedTable Q L table realized
    (caiFuTheorem55_crossingBinary_encodedHard Q)

end SymPlGH.Bridge
