module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafSpec

/-!
# A record holding one closed tree (Lemma 14.22 on records, proof of Lemma 14.23)

The box test of Lemma 14.22 on records (`DetachedTestSpec`, `DetachedBoxForm`) is stated for the trees of a record
that keeps the invariants of the run. A closed tree in normal form, below a backward program whose nodes have nonempty
words, with fitting readout leaves and distinct keys, is the one tree of such a record (`oneBoxRecord`,
`runInv_oneBox`): the record has the tree as the tree of a vertex, and no stretch, face, expression or form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The record of one closed tree** on the program `ws`. -/
def oneBoxRecord (g : DartCode) (ws : WordProgram) (t : RTree) : Record := ⟨g, [(0, t)], [], [], ws, [], [], 0⟩

theorem oneBox_mem_trees (g : DartCode) (ws : WordProgram) (t : RTree) : t ∈ (oneBoxRecord g ws t).trees := by
  simp [oneBoxRecord, Record.trees]

/-- **The record of one closed tree keeps the invariants of the run.** -/
theorem runInv_oneBox (K : RecordKit) (g : DartCode) {ws : WordProgram} {t : RTree} (hB : Backward ws)
    (hw : ∀ p < ws.length, ws.word p ≠ []) (hn : t.VertexNormal) (hb : t.NodesBelow ws.length)
    (hf : t.ReadoutsFit ws) (hk : t.keys.Nodup) : RunInv K (oneBoxRecord g ws t) := by
  constructor
  all_goals first
    | exact hB
    | exact hw
    | simp [oneBoxRecord, Record.TreesNormal, Record.trees, Record.rtrees, Record.ItemsKeyed, Record.allItems,
        Record.WellTyped, Record.ExprsLinear, Record.ExprsBackward, Record.ContentsFree, Record.ContentItems,
        Record.ExprTyped, Record.EntriesStart, Record.BelowSep, hn, hb, hf, hk]
