module

public import SymPlGH.Even.Direct.Even.EvenRouteDatum
public import SymPlGH.Even.Direct.Compile.CompileReplay

/-!
# The ribbon letters of a terminal state fit the even record datum

Lemma 14.34 (the hierarchy reads the ribbon words of a terminal
state as words of datum letters) with Section 14 (the carriers of the program are the old letters). At a
terminal state every letter of a ribbon is old (`TerminalState.oldLetters`), and the word of each ribbon
in the word program of the compilation is its ribbon word (`compressWords_word`). So the port words of
the ribbons, read forward or as duals, are words of names of the datum whenever the names contain the
old letters, and they fit the datum (`EvenDatumCore.fit_compressWords`), the hypothesis `fit` of
`expand_compressReplay`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- Every letter of a port word comes from a letter of the ribbon word with the same name. -/
theorem mem_portWordAt_fst {ws : WordProgram} {q : ℕ × Bool} {a : Letter} (ha : a ∈ portWordAt ws q) :
    ∃ a' ∈ ws.word q.1, a'.1 = a.1 := by
  unfold portWordAt at ha
  split at ha
  · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨a', h', rfl⟩ := ha
    exact ⟨a', h', rfl⟩
  · exact ⟨a, ha, rfl⟩

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The ribbon ports of a terminal state fit the datum** (Lemma 14.34): the hypothesis `fit` of
`expand_compressReplay`, when the names of the datum contain the old letters of the table and the
word program of the state carries every ribbon word at its address. -/
theorem fit_compressWords {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
    (old : ∀ x ∈ T.oldLetters, x ∈ names)
    (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ) {p : MacroState}
    (terminal : TerminalState T p)
    (hprog : ∀ r ∈ p.1.ribbonNames, addrOf p r < (progOf p).length ∧
      (eraseDecorated (progOf p)).word (addrOf p r) = macroWord p.1 r) :
    ∀ r ∈ p.1.ribbonNames, ∀ b : Bool,
      Fits (C.datum f conj).letterDim C.lo dimOf (portWordAt (compressWords progOf addrOf p) (addrOf p r, b)) := by
  have starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length := fun s hs =>
    (hprog s.1 (mem_drawingStarts.mp (labelStarts_mem hs)).1).1
  intro r hr b
  refine C.fits fun a ha => ?_
  obtain ⟨a', ha', h⟩ := mem_portWordAt_fst ha
  rw [compressWords_word progOf addrOf p starts (hprog r hr).1, (hprog r hr).2] at ha'
  rw [← h]
  exact old _ (terminal.oldLetters r hr a' ha')

end EvenDatumCore

end SymPlGH.Record.Direct
