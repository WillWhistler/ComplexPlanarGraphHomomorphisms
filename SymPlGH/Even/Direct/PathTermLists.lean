module

public import SymPlGH.Even.Direct.TD.TDOracleMerge
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoMemoSegs

/-!
# Lists of terms along one path

Lemmas 14.34 and 14.37 (the slots of a read cup or read cap are a list of segment
references). A concatenation of terms along one path, closed by the empty word, is a term along one path
(`pathTerm_catAll`), and so is a term along one path with its members mapped (`pathTerm_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A concatenation of terms along one path, closed by the empty word, is a term along one path.** -/
theorem pathTerm_catAll {G : Type} : ∀ l : List (DecoSel R G), (∀ x ∈ l, PathTerm x) →
    PathTerm (DecoSel.catAll l)
  | [], _ => by simp only [DecoSel.catAll, PathTerm]
  | x :: rest, h => by
      simp only [DecoSel.catAll, PathTerm]
      exact ⟨h x List.mem_cons_self, pathTerm_catAll rest fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- A term along one path with its members mapped is a term along one path. -/
theorem pathTerm_map {G G' : Type} (f : G → G') : ∀ σ : DecoSel R G, PathTerm σ → PathTerm (σ.map f)
  | .lit _, h => by simpa only [DecoSel.map, PathTerm] using h
  | .ref _ _ _, _ => by simp only [DecoSel.map, PathTerm]
  | .cat x y, h => by
      simp only [DecoSel.map, PathTerm] at h ⊢
      exact ⟨pathTerm_map f x h.1, pathTerm_map f y h.2⟩
  | .dupRef _ _ _ _, h => by simp only [PathTerm] at h

end CutGraph

end SymPlGH.Record.Direct
