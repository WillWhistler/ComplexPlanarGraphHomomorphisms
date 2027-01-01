module

public import SymPlGH.Problem.BlackFace.BlackFaceExteriorRawWriter
public import SymPlGH.Diagram.CodeGlue
public import Mathlib.Data.List.Nodup

/-!
# Exact attachment decoding for ordered physical rows

On a dependent shape's genuine port and boundary rows, the owner lookup
recovers its actual attachment. The raw writer therefore preserves
the complete dependent shape whenever its supplied rows are the
numbered rows of that presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Diagram

variable (shape : ShapeCode) (well : shape.WellFormed)

abbrev BlackFaceExteriorRawAgreement.raw := RawShapeCode.ofShapeCode shape
open BlackFaceExteriorRawAgreement

include well

private theorem mem_exteriorPortRow (flag : Fin shape.flag_count) (v : Fin shape.vertexCount) :
    flag.val ∈ (List.ofFn (shape.portFlag v)).map Fin.val ↔ shape.attach flag = .inl v := by
  simp only [List.mem_map,List.mem_ofFn]
  constructor
  · rintro ⟨entry,⟨p,rfl⟩,reads⟩
    rw [← Fin.ext reads]
    exact well.attach_portFlag v p
  · intro attached
    obtain ⟨p,rfl⟩ := well.portFlag_complete v flag attached
    exact ⟨shape.portFlag v p,⟨p,rfl⟩,rfl⟩

/-- Each shape flag gets its exact internal or outer address from
its complete set of ordered port rows. -/
theorem exteriorOwner_ofShapeCode (flag : Fin shape.flag_count) :
    exteriorOwner (raw shape).portFlag (raw shape).boundaryFlag flag.val =
      RawShapeCode.attachmentCode (shape.attach flag) := by
  let owner (v : Fin shape.vertexCount) := decide (shape.attach flag = .inl v)
  let ports := (raw shape).portFlag
  let boundary := (raw shape).boundaryFlag
  have owners : ports.map (fun ps => ps.contains flag.val) = List.ofFn owner := by
    change (List.ofFn _).map _ = _
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext v
    exact Bool.eq_iff_iff.mpr <| by
      simp only [Function.comp_apply,List.contains_iff_mem,decide_eq_true_eq,owner]
      exact mem_exteriorPortRow shape well flag v
  unfold exteriorOwner
  change (if (ports.map (fun ps => ps.contains flag.val)).idxOf true < ports.length
    then 2 * (ports.map (fun ps => ps.contains flag.val)).idxOf true
    else 2 * boundary.idxOf flag.val+1) = _
  rw [owners,show ports.length = shape.vertexCount from RawShapeCode.ofShapeCode_portFlag_length shape]
  cases atFlag : shape.attach flag with
  | inl v =>
    let row := List.ofFn owner
    have picked : true ∈ row := List.mem_ofFn.mpr ⟨v,by simp [owner,atFlag]⟩
    have found : row.idxOf true < row.length := List.idxOf_lt_length_iff.mpr picked
    let w : Fin shape.vertexCount := ⟨row.idxOf true,by simpa only [row,List.length_ofFn] using found⟩
    have same : owner w = true := by
      simpa only [row,List.getElem_ofFn,w] using List.getElem_idxOf found
    have exactOwner : v = w := by
      simpa only [owner,atFlag,Sum.inl.injEq,decide_eq_true_eq] using same
    have index : (List.ofFn owner).idxOf true = v.val := congrArg Fin.val exactOwner.symm
    simp only [index,ite_eq_left v.isLt,RawShapeCode.attachmentCode]
  | inr b =>
    have no_port : true ∉ List.ofFn owner := by
      simp [owner,atFlag]
    have missing : (List.ofFn owner).idxOf true = shape.vertexCount := by
      rw [List.idxOf_eq_length no_port,List.length_ofFn]
    have distinct : boundary.Nodup := by
      change ((List.ofFn shape.boundaryFlag).map Fin.val).Nodup
      exact (List.nodup_ofFn.mpr (shape.boundaryFlag_injective well)).map Fin.val_injective
    have flagAt : boundary[b.val]'(by simp [boundary]) = flag.val := by
      change ((List.ofFn shape.boundaryFlag).map Fin.val)[b.val] = _
      rw [List.getElem_map,List.getElem_ofFn]
      exact congrArg Fin.val (well.boundaryFlag_complete b flag atFlag).symm
    have index : boundary.idxOf flag.val = b.val := by
      rw [← flagAt]
      exact distinct.idxOf_getElem _ _
    simp [missing,index,RawShapeCode.attachmentCode]

/-- A raw presentation with the complete pairing, port and boundary rows of
an ordered shape has the same encoded attachments and arities. -/
theorem exteriorRawShapeProgram_agrees_ofShapeCode (closedCircles : shape.circles = 0) :
    let direct := raw shape
    exteriorRawShapeProgram.run (direct.pairing,(direct.portFlag,direct.boundaryFlag)) = direct := by
  intro direct
  rw [exteriorRawShapeProgram_run]
  have attachment :
      (List.range direct.pairing.length).map (exteriorOwner direct.portFlag direct.boundaryFlag) =
        direct.attach := by
    rw [RawShapeCode.ofShapeCode_pairing_length]
    change (List.range shape.flag_count).map _ =
      (List.ofFn shape.attach).map RawShapeCode.attachmentCode
    rw [List.ofFn_eq_map,← List.map_coe_finRange_eq_range,List.map_map,List.map_map]
    exact List.map_congr_left (fun f _ => exteriorOwner_ofShapeCode shape well f)
  have arities : direct.portFlag.map List.length = direct.arity := by
    simp only [direct,RawShapeCode.ofShapeCode,List.map_ofFn]
    apply congrArg List.ofFn
    funext v
    simp
  change RawShapeCode.mk (direct.pairing.length) (direct.portFlag.length)
    (direct.boundaryFlag.length) _ direct.pairing _ direct.portFlag direct.boundaryFlag 0 = _
  rw [attachment,arities,RawShapeCode.ofShapeCode_pairing_length,RawShapeCode.ofShapeCode_portFlag_length,
    RawShapeCode.ofShapeCode_boundaryFlag_length,← closedCircles]
  rfl

end SymPlGH.Record
