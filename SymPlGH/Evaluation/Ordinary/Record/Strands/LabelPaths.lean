module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelRefs

/-!
# Label paths read from label references

See Lemma 17.27. The label path of a word whose wires carry
given steps (`wiresPath`) restricts to its parts and joins from its parts like the steps: its left part is the label
path of the left part from the same label, its right part the label path of the right part from the label between them
(`pathL_wiresPath`, `pathR_wiresPath`, `join_wiresPath`), and it reads only as many wires as the word has letters
(`wiresPath_take`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

section Paths

variable {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] {D nC : ℕ} [NeZero D] (tagTr : Fin D → G)
  (codeTr : Fin nC → G) {n : ℕ}

/-- The labels along the wire path. -/
theorem wiresPath_apply (x : J₀) (vs : List (LabVal D nC)) {w : List (Fin n)} (i : Fin (w.length + 1)) :
    (wiresPath tagTr codeTr x vs : Path J₀ w) i = wiresLabel tagTr codeTr x (vs.take i) := rfl

/-- The left part of a wire path is a wire path. -/
theorem pathL_wiresPath (x : J₀) (vs : List (LabVal D nC)) (u u' : List (Fin n)) :
    pathL u u' (wiresPath tagTr codeTr x vs) = wiresPath tagTr codeTr x vs := rfl

/-- The right part of a wire path is a wire path from the junction label. -/
theorem pathR_wiresPath (x : J₀) (vs : List (LabVal D nC)) (u u' : List (Fin n)) :
    pathR u u' (wiresPath tagTr codeTr x vs) =
      wiresPath tagTr codeTr (wiresLabel tagTr codeTr x (vs.take u.length)) (vs.drop u.length) := by
  funext i
  simp only [pathR, wiresPath_apply]
  rw [← wiresLabel_append, ← List.take_add]

/-- The label path of a word only reads as many wires as the word has letters. -/
theorem wiresPath_take (x : J₀) (vs : List (LabVal D nC)) (w : List (Fin n)) :
    (wiresPath tagTr codeTr x vs : Path J₀ w) = wiresPath tagTr codeTr x (vs.take w.length) := by
  funext i
  simp only [wiresPath_apply, List.take_take]
  congr 2
  have := i.isLt
  omega

/-- Joining wire paths gives the wire path of the concatenation. -/
theorem join_wiresPath (x : J₀) (vs vs' : List (LabVal D nC)) (v v' : List (Fin n)) (hv : vs.length = v.length) :
    join v v' (wiresPath tagTr codeTr x vs) (wiresPath tagTr codeTr (wiresLabel tagTr codeTr x vs) vs') =
      wiresPath tagTr codeTr x (vs ++ vs') := by
  funext i
  simp only [join, wiresPath_apply]
  split_ifs with h
  · rw [List.take_append_of_le_length (by omega)]
  · have hi : vs.length ≤ i := by omega
    rw [List.take_append, List.take_of_length_le hi, wiresLabel_append, hv]

end Paths

end SymPlGH.Evaluation.Ordinary.TypedRecord
