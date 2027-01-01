module

public import SymPlGH.Paper.Section14RecordPlusRunsSameDiagram
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs
public import SymPlGH.Paper.Section14RecordPlusRunsFormJuxtRecord
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotBase
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover

/-!
# Appending expressions keeps the diagram (Lemma 14.40)

A record `s'` with the program, the faces and the trees of `s` and the expressions of `s` followed by more nodes has
the same diagram (`Record.sameDiagram_grow`): the expansions of the old contents stay (`nodeTagged_grow_same`), every
marker of an old content is a leg of an old node (`markers_code_lt`), whose leaf letter, start and auxiliary flag
stay, and a leaf shared in `s'` lies below no port of the larger expressions, hence is shared in `s`. A record with
the same diagram whose contents have the same items keeps the cover of the faces (`Record.SameDiagram.face_cover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Expressions appended to a record, the contents staying, keep its diagram.** -/
theorem Record.sameDiagram_grow {s s' : Record} {new : List ENode} (htr : Cat.TransColour)
    (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hB : Backward s.program) (hT : s.WellTyped K)
    (hbelow : ∀ e ∈ s.exprs, e.NodesBelow s.program.length) (hEB : s.ExprsBackward) (hcov : Record.Covered Cat K s)
    (hp : s'.program = s.program) (he : s'.exprs = s.exprs ++ new) (hfaces : s'.faces = s.faces)
    (hvt : s'.vertexTrees = s.vertexTrees) (hst : s'.stretches = s.stretches)
    (hlt : ∀ f, Record.faceContent s f < s.exprs.length) :
    Record.SameDiagram Cat K s s' := by
  have hfc : ∀ f, Record.faceContent s' f = Record.faceContent s f := fun f => by
    unfold Record.faceContent; rw [hfaces]
  have htag : ∀ f, Record.nodeTagged Cat K s' (Record.faceContent s' f) =
      Record.nodeTagged Cat K s (Record.faceContent s f) := fun f => by
    rw [hfc]; exact nodeTagged_grow_same Cat K hCat hK hB hT hbelow hEB hcov hp ⟨new, he⟩ (hlt f)
  have hp' : s'.program = s.program ++ [] := by rw [hp, List.append_nil]
  have htrees : s'.trees = s.trees := by unfold Record.trees; rw [hvt, hst]
  have hcr : Record.crossingItems s' = Record.crossingItems s := by unfold Record.crossingItems; rw [htrees]
  have hro : Record.readoutItems s' = Record.readoutItems s := by unfold Record.readoutItems; rw [htrees]
  have hlt' : ∀ f, ∀ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)),
      (legOfCode e.2.1).1 < s.exprs.length := fun f e he' => markers_code_lt htr hcov _ e he'
  refine ⟨hp, by rw [hfaces], htag, fun f => ?_, hcr, hro, ?_, fun f _ e he' => ?_, fun f _ e he' => ?_,
    fun f _ e he' => ?_, fun q hq => ?_⟩
  · unfold Record.readingSlots Record.itemLen; rw [hp, hfaces]
  · unfold Record.crossingInvs; rw [htrees]
  · exact markerLeaf_extends (Cat := Cat) hB hbelow hp' he (hlt' f e he')
  · exact runStarts_extends (Cat := Cat) hK hB hbelow hp' he (hlt' f e he') _ _
  · exact markerAux_extends (Cat := Cat) hK hB hbelow hp' he (hlt' f e he')
  · obtain ⟨⟨c, o, hco, hbk, hpf⟩, hit⟩ := hq
    have hall : s'.allItems = s.allItems := by unfold Record.allItems; rw [hfaces]
    have hin : Record.itemNodes s' = Record.itemNodes s := by unfold Record.itemNodes; rw [hall, hcr, hro]
    refine ⟨⟨c, o, by rw [← hp]; exact hco, hbk, fun p' hp'' hr => hpf p' ?_ (by rw [hp]; exact hr)⟩,
      fun p' hp'' hr => hit p' (by rw [hin]; exact hp'') (by rw [hp]; exact hr)⟩
    rw [he, List.flatMap_append]; exact List.mem_append_left _ hp''


/-- **A record with the same diagram, its contents with the same items, keeps the cover of the faces.** -/
theorem Record.SameDiagram.face_cover {s s' : Record} (h : Record.SameDiagram Cat K s s')
    (hlegs : ∀ f, s'.exprLegs K (Record.faceContent s' f) = s.exprLegs K (Record.faceContent s f))
    (hc : FaceCover Cat K s) : FaceCover Cat K s' := by
  intro f hf t ht
  rw [hlegs] at ht
  rw [h.len] at hf
  have hso : Record.SideOcc Cat s' = Record.SideOcc Cat s := by
    funext q κ c kd; unfold Record.SideOcc; rw [h.crossings, h.readouts, h.program, h.sideDual]
  have := hc f hf t ht
  unfold Record.SlotOcc at this ⊢
  rw [h.program, h.slots, h.tag, h.itemLen, h.wBlockAt, h.wLetterB, hso]
  exact this

end SymPlGH.Paper.Section14Record
