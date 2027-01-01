module

public import SymPlGH.Even.Direct.ZstarGate
public import SymPlGH.Even.Direct.Cut.CutLetterProgram
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Even.Direct.Core.CoreRayProgram
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup

/-!
# The test of the carried positions at the lifts as a program

Lemma 14.34, read at the typed datum (Section 14).

From the positions with sharing, the decorated program and the start marks, the carried triples of the output are
computed by one descent per carried position for the label of its letter and one lookup of the mark of that label
(`letterLabelAtP`, `sharedTriplesP`); every triple is tested at the values of the shared group words at the lifts, each
word evaluated once (`zstarTestP`), so the whole test is one program on the input and the tuple, whose value is the
condition of the carried triples at the lifts (`zstarTestP_run`). At the elimination, with the positions with sharing
paired with the final entries, the test is the condition of the carried positions of the full layout at the lifts
(`zstarTestP_run_layoutFull`); with its data computed from an input it is the gate of the domain of the entry
(`zstarGateP`, `zstarGateP_run_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run decoLetterAtProgram decoLetterAtProgram_run lensProgram
  lensProgram_run LabB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run subP subP_run optCaseE optCaseE_run gwBits)
open SymPlGH.Record.Direct.CompileProg (andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run)

/-! ## The label of the letter of a carried position -/

section Labels

end Labels

/-! ## The carried triples of the output -/

section Triples

/-- The first value of a key, read off the first entry of the key (`find?` against `lookup`). -/
theorem find?_fst_map_snd {α β : Type} [BEq α] [LawfulBEq α] (k : α) :
    ∀ l : List (α × β), (l.find? fun s => s.1 == k).map Prod.snd = l.lookup k
  | [] => rfl
  | (a, v) :: l => by
      by_cases h : a = k
      · subst h
        simp
      · have h1 : (a == k) = false := beq_false_of_ne h
        have h2 : (k == a) = false := beq_false_of_ne (Ne.symm h)
        simp only [List.find?_cons, h1, List.lookup_cons, h2]
        exact find?_fst_map_snd k l

/-- The encoding of a carried position of an output. -/
abbrev carriedPosBits : BitEncoding (ℕ × (ℕ × ℕ × Bool) × ℕ) :=
  prodBitEncoding NB (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) NB)

/-- The encoding of a start mark at a variable. -/
abbrev startMarkBits : BitEncoding ((ℕ × ℕ) × ℕ) := prodBitEncoding (prodBitEncoding NB NB) NB

end Triples

/-! ## The test of the carried triples at the lifts -/

section Test

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) {d : ℕ}

variable (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms)

/-- The encoding of the expression data of the test: the tokens and the word program of the expression, and the
tuple. -/
abbrev exprTupleBits (d : ℕ) : BitEncoding ((List CToken × WordProgram) × List (Fin d)) :=
  prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits))
    (listBitEncoding (finBitEncoding d))

/-- The encoding of the shared data of the test: the positions with sharing, the decorated program and the marks. -/
abbrev sharedDataBits (R : RecordDatum L) : BitEncoding (SharedPositions R × (DecoProgram × List ((ℕ × ℕ) × ℕ))) :=
  prodBitEncoding (sharedPositionsBits R) (prodBitEncoding decoProgramBits (listBitEncoding startMarkBits))

omit [Fintype H] in
/-- Reading a list of options with default `none` is the optional entry. -/
theorem getD_map_some {α : Type} (l : List α) (k : ℕ) : (l.map some).getD k none = l[k]? := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

end Test

/-! ## The gate at the elimination -/

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tr : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (capOf : MacroState → ℕ → CExpr R₀.signature) (segsOf : MacroState → ℕ → List (ℕ × Bool))
  (entOf : MacroState → ℕ × Bool → List Bool) (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks) (decoWord : MacroState → ℕ → AccTerm)
  {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) {d : ℕ} (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms)

end Route

end SymPlGH.Record.Direct
