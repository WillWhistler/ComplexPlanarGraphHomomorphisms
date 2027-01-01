module

public import SymPlGH.Paper.Section14RecordTableLedgerRun

/-!
# The nodes below the root of the closed record of an outcome (proof of Lemma 14.23, Section 14.10)

The closed record of an outcome of the run keeps the invariants of the run (`Section14Pieces.outcome_spec`): its nodes
refer to earlier nodes only (`Section14Pieces.outcome_exprsBackward`), and the nodes below the contents of its faces
are visited once each (`Record.BelowSep`); it has one face, whose content is its root, so the nodes below its root are
visited once each (`Section14Pieces.outcome_belowNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **The nodes of the closed record of an outcome of the run refer to earlier nodes only.** -/
theorem outcome_exprsBackward {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    r.ExprsBackward :=
  (S.outcome_spec h).2.2.2.2.1.exprBackward

/-- **The nodes below the root of the closed record of an outcome of the run are visited once each.** -/
theorem outcome_belowNodup {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    (r.below (r.exprs.length + 1) r.rootNode).Nodup := by
  obtain ⟨hcl, -, -, -, hinv, -⟩ := S.outcome_spec h
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; simp
  obtain ⟨f, fs, hfs⟩ := List.exists_cons_of_ne_nil hf
  have h1 := hinv.belowSep.1
  rw [hfs] at h1
  simp only [List.map_cons, List.flatMap_cons] at h1
  have hr : r.rootNode = f.2.2 := by simp [Record.rootNode, hfs]
  rw [hr]
  exact (List.nodup_append.mp h1).1

end Section14Pieces

end SymPlGH.Paper.Section14Record
