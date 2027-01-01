module

public import SymPlGH.Paper.Section14RecordMoveShadedPipeFaces
public import SymPlGH.Paper.Section14RecordContentGStateRun
public import SymPlGH.Paper.Section14RecordMoveShadedInvKeyed

/-!
# The shaded bigon with its forms keeps the invariants of the run (Lemma 14.9(a), proof of Lemma 14.23)

The record after the move (`Record.sbF`) has the program, the expressions and the forms of the pipeline of the merged
content, and the contents of its faces are those of the pipeline in another order (`Record.sbF_contents_perm`). So it
keeps the invariants of the expressions and forms through the contents when the pipeline does
(`Record.sbF_gstate`), its forms are then sound, and with the invariants of its trees, stretches, darts and keys it
keeps the invariants of the run as soon as the content of each of its faces reads the strings of its reading
(`Record.sbF_runInv_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

namespace Record

variable {r : Record} {d : ℕ}

/-- **The record after the shaded bigon keeps the invariants through the contents** when the pipeline of its merged
content does. -/
theorem sbF_gstate (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hG : (r.sbPipe d ops).GState K Kt letters (kbank K) (kgen K)) :
    (r.sbF d ops).GState K Kt letters (kbank K) (kgen K) :=
  hG.of_contents ⟨[], (List.append_nil _).symm⟩ hG.old.backward rfl rfl (sbF_contents_perm r d ops) hG.ne hG.on

/-- **The forms of the record after the shaded bigon are sound** when the pipeline of its merged content keeps the
invariants through the contents. -/
theorem sbF_formsSound (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hG : (r.sbPipe d ops).GState K Kt letters (kbank K) (kgen K)) : (r.sbF d ops).FormsSound K Kt :=
  (sbF_gstate ops hG).formsSound

/-- **The record after the shaded bigon with its forms keeps the invariants of the run** (Lemma 14.9(a), proof of
Lemma 14.23), when the pipeline of its merged content keeps the invariants through the contents and the content of
each of its faces stands at the items of its reading and reads their strings. -/
theorem sbF_runInv_of (hI : RunInv K r) (hS : SBShape r d) (hFS : SBFaceShape r d) (hdc : d < r.graph.count)
    (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hG : (r.sbPipe d ops).GState K Kt letters (kbank K) (kgen K))
    (hC : ∀ f ∈ (r.sbF d ops).faces,
      (∃ its : List (List Item), (r.sbF d ops).exprLegs K f.2.2 = some ([], its.flatten) ∧
        List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord (r.sbF d ops).program l).length =
          ((r.sbF d ops).program.word it.node).length) (Record.faceReading f) its) ∧
      (nodeValue K (r.sbF d ops) f.2.2).tgt = (Record.faceReading f).flatMap (r.sbF d ops).itemWord) :
    RunInv K (r.sbF d ops) := by
  have hG' := sbF_gstate ops hG
  have hE := hG'.exprInv
  exact { backward := hE.backward
          normal := sb_treesNormal hI.normal d
          treesBelow := sbF_treesBelow hI d ops
          fit := sbF_fit hI d ops
          keyed := sbF_itemsKeyed hI hS hFS hdc hFd hRR ops
          typed := hE.typed
          exprsBelow := hE.exprsBelow
          exprLinear := hE.exprLinear
          exprBackward := hE.exprBackward
          contentsFree := hE.contentsFree
          contentItems := fun f hf => (hC f hf).1
          stretchesKeyed := sb_stretchesKeyed hI.stretchesKeyed d
          facesNodup := sbF_facesNodup ops hI hFS
          keysNodup := sbF_keysNodup hI hS ops
          wordsNonempty := hE.wordsNonempty
          formItems := hE.formItems
          mapsFree := hE.mapsFree
          formsNodup := hE.formsNodup
          formsInBanks := hE.formsInBanks
          formsGen := hE.formsGen
          exprTyped := hE.exprTyped
          entriesStart := sbF_entriesStart hI hS ops hFS hdc hFd hRR
          itemsOfTrees := sbF_itemsOfTrees hI hS ops
          fixedArity := hE.fixedArity
          stretchesShaded := sb_stretchesShaded hI.stretchesKeyed.2 hI.stretchesShaded d
          contentLetters := fun f hf => by rw [(hC f hf).2, List.map_flatMap]
          belowSep := hE.belowSep
          contentWord := fun f hf => (hC f hf).2 }

end Record

end SymPlGH.Paper.Section14Record
