module

public import Mathlib.CategoryTheory.Category.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Tactic.Alias
public import Batteries.Tactic.PermuteGoals
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Piece`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Piece` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation`; a file opens with `open scoped` exactly the ones it uses, at the
place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.baseW_lawsW

set_option hygiene false in
/-- `baseW` abbreviates a term built from `wemb`. -/
scoped notation "baseW" => (wemb ∘ R.smBase : Fin R.slotMatePieces → Fin (R.adjoinWire W).letters)

set_option hygiene false in
/-- `lawsW` abbreviates `adjoinWire_laws laws hW`. -/
scoped notation "lawsW" => adjoinWire_laws laws hW

end SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.baseW_lawsW

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.ZW

set_option hygiene false in
open scoped baseW_lawsW in
/-- `ZW a'` abbreviates a term built from `fusedX`. -/
scoped notation "ZW" a':max => (⟨[fusedX (R.adjoinWire W) d (F.side d (base := baseW) a'),
  fusedY (R.adjoinWire W) d (F.side d (base := baseW) a')]⟩ : WordCat lawsW)

end SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.ZW

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.PckW

set_option hygiene false in
open scoped CategoryTheory baseW_lawsW in
/-- `PckW a'` abbreviates a term built from `wordRd`. -/
scoped notation "PckW" a':max => (wordRd lawsW (oadj lawsW (F.pieceφ d hfl a')) ≫
  wordRd lawsW (ocut (R.adjoinWire W) c₀ (wireSmReader W laws a')) ≫ wordRd lawsW (F.pieceφ d hfl a'))

end SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.PckW

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.Zs

set_option hygiene false in
open scoped baseW_lawsW in
/-- `Zs s` abbreviates a term built from `fusedX`. -/
scoped notation "Zs" s:max => (⟨[fusedX (R.adjoinWire W) d s, fusedY (R.adjoinWire W) d s]⟩ : WordCat lawsW)

end SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.Zs

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.PW

set_option hygiene false in
open scoped baseW_lawsW in
/-- `PW b'` abbreviates a term built from `fusedX`. -/
scoped notation "PW" b':max => (⟨[fusedX (R.adjoinWire W) d b', fusedY (R.adjoinWire W) d b']⟩ : WordCat lawsW)

end SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.PW
