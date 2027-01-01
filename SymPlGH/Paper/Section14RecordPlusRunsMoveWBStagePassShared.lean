module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassNew
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClosePlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivShared

/-!
# The shared leaves and the new nodes at the record of the placed cup of a pass (Theorem 14.10, `Clearing`)

A new node occurs in no content of the grown record (`passGrown_newO`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record


variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

section Fresh

variable (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true)
include hS hs hf

omit hf in
/-- **A new node occurs in no content of the grown record.** -/
theorem passGrown_newO (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hcov : Record.Covered Cat K r) {f : ℕ} (hf' : f < r.faces.length) {q : ℕ} (hnew : r.program.length ≤ q)
    (hq : q < (r.passGrown k).program.length) (B : OccBlock) :
    ¬ OccAt (Cat.plusProgram (r.passGrown k).program) (Record.tagF Cat K (r.passGrown k) f)
      (Cat.flatAddr (r.passGrown k).program q) B := by
  obtain ⟨⟨more, hm⟩, ⟨new, hnew'⟩⟩ := passRec_extends hS hs
  have hgrow : Record.ProgGrow r (r.passGrownP k) := ⟨⟨more, hm⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.passGrownP k) := ⟨hCat, hNew, hK, hS.growInv, hcov, hgrow⟩
  have hc : Record.faceContent r f < r.exprs.length := by
    obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hf')
    have := Record.exprLegs_lt hl
    show (r.faces.getD f ([], [], 0)).2.2 < _
    rw [List.getD_eq_getElem _ _ hf']; exact this
  have hE : r.Extends (r.passGrown k) := ⟨⟨more, hm⟩, ⟨new, hnew'⟩⟩
  have ht := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hS.backward hS.typed hS.exprsBelow hS.exprBackward
    hcov hE hc
  unfold Record.tagF
  rw [show Record.faceContent (r.passGrown k) f = Record.faceContent r f from rfl, ht]
  exact (E.newAbsent hnew hq (Record.nodeTagged Cat K r (Record.faceContent r f))).2 B

end Fresh

end SymPlGH.Paper.Section14Record
