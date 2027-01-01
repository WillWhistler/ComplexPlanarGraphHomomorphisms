module

public import SymPlGH.Problem.BlackFace.BlackFaceHubProgram
public import SymPlGH.Problem.Numbered.NumberedOrderedMapShape

/-!
# Selected ordered host in the raw shape layout

The first marker tip is at original dart count plus one. Its attachment
selects the hub vertex in the canonical raw shape, whose port row is the
original face walk. The input remains the numbered graph and start dart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Diagram SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian

abbrev N_blackFaceRawHost := natBitEncoding
abbrev Row_blackFaceRawHost := listBitEncoding N_blackFaceRawHost
abbrev Tables_blackFaceRawHost := prodBitEncoding Row_blackFaceRawHost Row_blackFaceRawHost

/-- The raw half-edge tables of a selected hub and its vertex address. -/
def selectedFaceRawHostProgram : Program NumberedFace (RawShapeCode × ℕ) numberedFaceBitEncoding
    (prodBitEncoding RawShapeCode.bitEncoding N_blackFaceRawHost) := by
  let sourceRotation := (projectFirst Row_blackFaceRawHost Row_blackFaceRawHost).comp (projectFirst Tables_blackFaceRawHost N_blackFaceRawHost)
  let seed := successor.comp ((lengthFramedList N_blackFaceRawHost).comp sourceRotation)
  let rotation := (projectFirst Row_blackFaceRawHost Row_blackFaceRawHost).comp selectedFaceHubProgram
  let tags := numberedMapAttachmentProgram.comp rotation
  let taggedAddress := (selectFramedListGetD N_blackFaceRawHost 0).comp (seed.fanout tags)
  let selected := (projectFirst N_blackFaceRawHost N_blackFaceRawHost).comp
    (naturalDivMod.comp (taggedAddress.fanout (constant numberedFaceBitEncoding N_blackFaceRawHost 2)))
  exact (numberedMapRawShapeProgram.comp selectedFaceHubProgram).fanout selected

private theorem selectedFaceRawHostProgram_run (source : NumberedFace) :
    let tables := selectedFaceHubProgram.run source
    let shape := numberedMapRawShapeProgram.run tables
    selectedFaceRawHostProgram.run source = (shape,shape.attach[source.1.1.length+1]?.getD 0 / 2) := by
  simp only [selectedFaceRawHostProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    selectFramedListGetD_run,lengthFramedList_run,successor_run,naturalDivMod_run,constant_run,
    numberedMapRawShapeProgram,numberedMapRawShape]

private theorem rawAttachment_at (shape : ShapeCode) (dart : Fin shape.flag_count) :
    (RawShapeCode.ofShapeCode shape).attach[dart.val]?.getD 0 = RawShapeCode.attachmentCode (shape.attach dart) := by
  simp only [RawShapeCode.ofShapeCode,List.getElem?_map,List.getElem?_ofFn,dite_eq_left dart.isLt,
    Option.map_some,Option.getD_some]

/-- The printed substitution site is the actual face hub, with its
exact raw shape and the same vertex address. -/
theorem selectedFaceRawHostProgram_exact (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount) :
    ∃ collar : SelectedFaceCollar code plane start,
      ∃ hub : SelectedFaceCollar.OrderedHub collar,
        selectedFaceHubProgram.run (numberedFace code start) = markerMapNumericTables hub.map ∧
        selectedFaceRawHostProgram.run (numberedFace code start) =
          (RawShapeCode.ofShapeCode hub.presentation.toShapeCode,hub.vertex.val) := by
  obtain ⟨collar,hub,printed⟩ := selectedFaceHubProgram_exact code plane start
  refine ⟨collar,hub,printed,?_⟩
  have original : (numberedFace code start).1.1.length = code.dartCount := List.length_ofFn
  rw [selectedFaceRawHostProgram_run,printed,numberedMapRawShapeProgram_exact hub.map hub.planar.1,original]
  apply Prod.ext
  · rfl
  change (RawShapeCode.ofShapeCode hub.presentation.toShapeCode).attach[code.dartCount+1]?.getD 0 / 2 = hub.vertex.val
  let first := SelectedFaceCollar.firstIndex (code := code) (plane := plane) (start := start)
  let tip : Fin hub.presentation.toShapeCode.flag_count := collar.port first true
  have numeric : tip.val = code.dartCount+1 := by
    change (collar.port first true).val = _
    rw [collar.port_index]
    rfl
  have hostPort : hub.presentation.toShapeCode.portFlag hub.vertex (first.cast hub.arity.symm) = tip := hub.port first
  have atTip := (hub.presentation.toShapeCode_wellFormed hub.planar.1).attach_portFlag
    hub.vertex (first.cast hub.arity.symm)
  rw [hostPort] at atTip
  rw [← numeric,rawAttachment_at,atTip]
  change 2 * hub.vertex.val / 2 = hub.vertex.val
  omega

end SymPlGH.Record
