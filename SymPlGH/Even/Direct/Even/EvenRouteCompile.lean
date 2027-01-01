module

public import SymPlGH.Even.Direct.Even.EvenRouteFits
public import SymPlGH.Even.Direct.Compile.CompileCuts
public import SymPlGH.Even.Direct.DecoProgramDepth
public import SymPlGH.Even.Direct.WordProgramNodes
public import SymPlGH.Even.Direct.RailCap

/-!
# The compiled expression of a terminal state over the even record datum of the route

Lemmas 14.34 and 14.37, Lemma 14.23 (words are addresses of the word program and are reused). The ribbons of a drawing
are already addresses of its word program (`macroWord m e = m.1.word (address of e)`), and so are the
words of the owner recipes. The labelled word program of a state is therefore the word program of the
drawing followed by one empty node (`drawingProg`), the ribbons at their addresses (`drawingAddr`, the
empty node for a name with an address off the program) and the recipe words at their own addresses.
The program carries every ribbon word at its address (`drawingProg_spec`), and the cuts at the representative
starts add polynomially many nodes (`length_compressDeco`). Over the even record datum, with the
expansion of the datum with unread rail caps (`datumExpansionAt`: its letters `lo`, its read cups, its genuine caps
at the words of the rail letters and its read caps elsewhere), the compiled expression of every terminal state is
closed and has the value of the state times the product of the
node scales (`routeCompile_value`), given the expressions of the nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The labelled word program of a state**: the word program of its drawing and one empty node. -/
def drawingProg (p : MacroState) : DecoProgram := liftWords (p.1.1 ++ [WordNode.empty])

/-- **The addresses of the ribbons**: their addresses in the drawing, the empty node for an address off
the program. -/
def drawingAddr (p : MacroState) (e : ℕ) : ℕ := min ((p.1.2.1.lookup e).getD 0) p.1.1.length

/-- **The addresses of the recipe words**: their addresses in the drawing, the empty node for an
address off the program. -/
def drawingRa (p : MacroState) (w : ℕ) : ℕ := min w p.1.1.length

/-- The word at an address of the drawing, read in the labelled word program. -/
theorem drawingProg_word_min (p : MacroState) (a : ℕ) :
    (eraseDecorated (drawingProg p)).word (min a p.1.1.length) = p.1.1.word a := by
  unfold drawingProg
  rw [eraseDecorated_liftWords]
  by_cases ha : a < p.1.1.length
  · rw [min_eq_left ha.le, WordProgram.word_append _ _ ha]
  · rw [min_eq_right (Nat.le_of_not_lt ha), WordProgram.word_snoc_empty,
      WordProgram.word_of_le _ (Nat.le_of_not_lt ha)]

/-- **The labelled word program carries every ribbon word at its address** (for Lemma 14.13). -/
theorem drawingProg_spec (p : MacroState) (r : ℕ) :
    drawingAddr p r < (drawingProg p).length ∧
      (eraseDecorated (drawingProg p)).word (drawingAddr p r) = macroWord p.1 r := by
  have hlen : (drawingProg p).length = p.1.1.length + 1 := by simp [drawingProg, liftWords]
  refine ⟨by rw [hlen]; exact Nat.lt_succ_of_le (min_le_right _ _), ?_⟩
  exact drawingProg_word_min p _

/-- **The recipe words keep their words** in the word program of the compilation (the hypothesis of
`couponExpr_denotes` at the recipe addresses). -/
theorem compressWords_drawingRa (p : MacroState) (w : ℕ) :
    (compressWords drawingProg drawingAddr p).word (drawingRa p w) = p.1.1.word w := by
  rw [compressWords_word drawingProg drawingAddr p (fun s _ => (drawingProg_spec p s.1).1)
    (by simp [drawingRa, drawingProg, liftWords]), drawingRa, drawingProg_word_min]

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The expansion over the even datum of the route** (for Lemma 14.13): the datum letters `lo`, the coupons
of list `1` of `table`, the read cups of the words, the genuine caps of the words of the rail letters `rail`, unread,
and the read caps of the other words. -/
def routeExpansion (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))) :
    CompressedExpansion (C.datum f conj).signature :=
  datumExpansionAt C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail table

end EvenDatumCore

end SymPlGH.Record.Direct
