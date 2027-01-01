module

public import SymPlGH.Paper.Section14PlusDetachedSubInv
public import SymPlGH.Paper.Section14PlusDiscNodeStepParts

/-!
# The expansion, the disc and the entries of a detached tree (Section 14.10, Lemma 14.47)

A detached tree standing in `D⁺` on the wire `m` has the expansion
`incl ; (1_{A^∨} ⊗ (one ; φ) ⊗ 1_A) ; (1_{A^∨} ⊗ χ_Y) ; (two ⊗ 1_Y)` (`Record.xAt_detached`), its disc the last local
tensor followed by the disc of the tree, and its letter entries those read at that disc
(`Record.letterEs'_detachedNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

set_option quotPrecheck false
set_option hygiene false

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The expansion of a detached tree** of the side `s` with its string `Y`, from its three local tensors and its
tree map. -/
def detachedE (Cat : PlusCatalogue P) (ws : WordProgram) (s : Bool) (Y : List (ℕ × Bool))
    (incl one tm two : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp incl
    (.comp (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor (.comp one tm) (.identity (Cat.colourPort ws s false))))
      (.comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false Y))
        (.tensor two (Cat.idPorts ws Y))))

/-- **The expansion of a detached tree standing in `D⁺`.** -/
theorem Record.xAt_detached {i o : ℕ} {t : RTree} {w : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.detached t w)) :
    ∃ (m : Letter) (l : List Item) (incl one tm two : CExpr P.R.signature) (jt : ℕ),
      (K.detached t r.program w).src = [m] ∧ t.items = some l ∧
      Cat.occAt r.program (rleg) i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl ∧
      Cat.occAt r.program (rleg) i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one ∧
      Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt) ∧
      Cat.occAt r.program (rleg) i jt (Cat.eqTwo (Cat.side m))
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two ∧
      Record.xAt Cat K r i =
        detachedE Cat r.program (Cat.side m) (Cat.ports r.program (dualItems l)) incl one tm two := by
  obtain ⟨c, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus] at hc'
  split at hc'
  · rename_i m hm
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
    obtain ⟨incl, h1, one, h2, ⟨tm, jt⟩, h3, two, h4, l, hl, rfl⟩ := hc'
    exact ⟨m, l, incl, one, tm, two, jt, hm, hl, h1, h2, h3, h4, by simp [Record.xAt, hc, detachedE]⟩
  · cases hc'

end SymPlGH.Paper.Section14Record
