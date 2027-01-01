module

public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveDetachedSmallWB
public import SymPlGH.Paper.Section14RecordMoveWLPDetached
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose

/-!
# The clearing and the merge of the unshaded bigon write no detached tree (proof of Theorem 14.10)

The clearing of the white bigon (`Record.wbClearRec`) clears two vertices, passes two corners (listing the face again
with a rotated content where needed) and reads a crossing on a stem by the passage; the merge of a term
(`Record.mergeCloseRoot`) closes the content and a dead root. They write rotations, closings and words of the program
only, so no new detached tree (`noNewDetached_wbClearRec`, `noNewDetached_mergeCloseRoot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem noNewDetached_relistPlain (r : Record) (fi j : ℕ) : r.NoNewDetached (r.relistPlain fi j) :=
  Record.NoNewDetached.of_append (new := [r.relistNode fi j]) rfl fun e he => by
    rw [List.mem_singleton] at he
    subst he
    rfl

theorem noNewDetached_relistKeep (r : Record) (fi j : ℕ) : r.NoNewDetached (r.relistKeep fi j) :=
  Record.NoNewDetached.of_exprs_eq rfl

theorem noNewDetached_pushWords (r : Record) (more : WordProgram) : r.NoNewDetached (r.pushWords more) :=
  Record.NoNewDetached.of_exprs_eq rfl

theorem noNewDetached_wrapFix (s : Record) (fm : BVForm) (n p : ℕ) : s.NoNewDetached (s.wrapFix ops fm n p) :=
  Record.NoNewDetached.of_append (new := wrapNodes ops s fm p) rfl fun e he =>
    rotateNodes_isDet ops s fm p _ e (List.mem_of_mem_take he)

theorem noNewDetached_relistFix (r : Record) (fi j : ℕ) : r.NoNewDetached (r.relistFix ops fi j) :=
  ((noNewDetached_relistPlain r fi j).trans (noNewDetached_pushWords _ _)).trans (noNewDetached_wrapFix ops _ _ _ _)

theorem noNewDetached_relistAuto (r : Record) (fi j : ℕ) : r.NoNewDetached (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · exact noNewDetached_relistKeep r fi j
  · exact noNewDetached_relistFix ops r fi j

theorem noNewDetached_wrapPassRec (r : Record) (k fi : ℕ) : r.NoNewDetached (r.wrapPassRec k fi ops) :=
  (((noNewDetached_relistPlain r fi _).trans (Record.noNewDetached_passRec _ k)).trans (noNewDetached_pushWords _ _)).trans
    (noNewDetached_wrapFix ops _ _ _ _)

theorem noNewDetached_passAuto (r : Record) (k i : ℕ) : r.NoNewDetached (r.passAuto ops k i) := by
  unfold Record.passAuto
  split
  · exact Record.noNewDetached_passRec r k
  · exact noNewDetached_wrapPassRec ops r k _

theorem noNewDetached_wbPassFirst (r : Record) (k i : ℕ) : r.NoNewDetached (r.wbPassFirst ops k i) := by
  unfold Record.wbPassFirst
  split
  · exact Record.NoNewDetached.refl r
  · exact noNewDetached_passAuto ops r k i

theorem noNewDetached_wbPassLast (r : Record) (k i : ℕ) : r.NoNewDetached (r.wbPassLast ops k i) := by
  unfold Record.wbPassLast
  split
  · split
    · exact Record.NoNewDetached.refl r
    · exact noNewDetached_relistAuto ops r _ _
  · exact noNewDetached_passAuto ops r k i

theorem noNewDetached_flipStem (r : Record) (j : ℕ) : r.NoNewDetached (r.flipStem j) := by
  unfold Record.flipStem
  split
  · exact Record.NoNewDetached.of_exprs_eq rfl
  · exact Record.NoNewDetached.refl r

/-- **The clearing of the white bigon writes no detached tree.** -/
theorem noNewDetached_wbClearRec (r : Record) (i : ℕ) : r.NoNewDetached (Record.wbClearRec ops r i) :=
  ((((noNewDetached_clearVertex r i).trans (noNewDetached_clearVertex _ _)).trans
    (noNewDetached_wbPassFirst ops _ _ _)).trans (noNewDetached_wbPassLast ops _ _ _)).trans
    (noNewDetached_flipStem _ _)

/-- **The merge of a term writes no detached tree.** -/
theorem noNewDetached_mergeCloseRoot (r : Record) (i : ℕ) (vis : Bool) :
    r.NoNewDetached (r.mergeCloseRoot ops i vis) := by
  unfold Record.mergeCloseRoot
  split
  · split
    · exact (Record.noNewDetached_mergeOp ops r i vis).trans
        ((Record.noNewDetached_mgClose _ _ _ _ _).trans (Record.NoNewDetached.of_exprs_eq rfl))
    · exact Record.noNewDetached_mergeOp ops r i vis
  · exact Record.noNewDetached_mergeOp ops r i vis

end SymPlGH.Paper.Section14Record
