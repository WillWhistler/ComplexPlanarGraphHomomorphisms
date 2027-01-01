module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyNodes

/-!
# The data of the nodes read by the rules of the keys (Lemma 14.36)

A placed cup, a rotation, a detached tree and a map of a rotated form read data that are not keys: the traces of the
insertions of the cups of the blocks (`Record.placeData`), the first items of the rotation (`Record.rotData`), the side
and the length of the letter of the detached tree (`Record.detData`), the first items and the two inclusions of the map
and the leaf of its wraps (`Record.rotMapData`). Where a datum is missing the node has no entries
(`Record.wrapEs_placeCup_none`, …); where it is present it gives the data of the rule of the node
(`Record.placeData_some`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The traces of the insertions of the cups of the blocks** at a placed cup. -/
def Record.placeData (i p a n : ℕ) : Option (List (List Step × ℕ)) :=
  match (r.exprLegs K a).bind fun la => splitItems r.program n la.2, (Record.envParts Cat K r leg i a).disc with
  | some c, some da => some (cupTraces (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
      (cupBlocks Cat r.program p (Record.gapPlan Cat K r)))
  | _, _ => none

/-- **The first items of a rotation.** -/
def Record.rotData (a k : ℕ) : Option (List Item) :=
  ((r.exprLegs K a).bind fun la => splitItems r.program k la.2).map Prod.fst

/-- **The side and the length of the letter of a detached tree.** -/
def Record.detData (t : RTree) (w : ℕ) : Option (Bool × ℕ) :=
  match (K.detached t r.program w).src with
  | [m] => some (Cat.side m, (Cat.wl m).length)
  | _ => none

/-- **The data of a map of a rotated form**: the first items of the map, the two inclusions, the leaf of its wraps. -/
def Record.rotMapData (i tR tL j k : ℕ) : Option (List Item × Bool × Bool × ℕ) :=
  match r.exprLegs K tR, r.exprLegs K tL, r.exprLegs K j with
  | some lR, some lL, some lJ =>
      match splitItems r.program k lJ.2, splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1,
          splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1, splitItems r.program k lL.2,
          splitItems r.program k lR.2 with
      | some cJ, some cR, some cL, some cLt, some cRt =>
          match rotSidePieces Cat r.program leg K i 0 3
              (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
              (itemsWord r.program cR.1) (itemsWord r.program cRt.2),
            rotSidePieces Cat r.program leg K i 1 2
              (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
              (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with
          | some oR, some oL => some (cJ.1, oR.isSome, oL.isSome, max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length)
          | _, _ => none
      | _, _, _, _, _ => none
  | _, _, _ => none

theorem Record.keys0_nil {i : ℕ} (h : Record.wrapEs Cat K r leg i 0 = ([], [])) :
    Record.keys0 Cat K r leg i = ([], []) := by
  simp [Record.keys0, h, geomKeys]

theorem Record.wrapEs_placeCup_none {i o p a n : ℕ} (hE : r.exprs[i]? = some (.placeCup p a n))
    (h : Record.placeData Cat K r leg i p a n = none) : Record.wrapEs Cat K r leg i o = ([], []) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he]
  unfold Record.placeData at h
  rcases hc : ((r.exprLegs K a).bind fun la => splitItems r.program n la.2) with _ | c <;>
    rcases hd : (Record.envParts Cat K r leg i a).disc with _ | da <;> simp_all

theorem Record.placeData_some {i p a n : ℕ} {ts : List (List Step × ℕ)}
    (h : Record.placeData Cat K r leg i p a n = some ts) :
    ∃ c da, ((r.exprLegs K a).bind fun la => splitItems r.program n la.2) = some c ∧
      (Record.envParts Cat K r leg i a).disc = some da ∧
      ts = cupTraces (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
        (cupBlocks Cat r.program p (Record.gapPlan Cat K r)) := by
  unfold Record.placeData at h
  rcases hc : ((r.exprLegs K a).bind fun la => splitItems r.program n la.2) with _ | c <;>
    rcases hd : (Record.envParts Cat K r leg i a).disc with _ | da <;> simp_all

theorem Record.wrapEs_rotate_none {i o a k : ℕ} (hE : r.exprs[i]? = some (.rotate a k))
    (h : Record.rotData K r a k = none) : Record.wrapEs Cat K r leg i o = ([], []) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he]
  unfold Record.rotData at h
  rcases hc : ((r.exprLegs K a).bind fun la => splitItems r.program k la.2) with _ | c <;> simp_all

theorem Record.rotData_some {a k : ℕ} {l : List Item} (h : Record.rotData K r a k = some l) :
    ∃ c, ((r.exprLegs K a).bind fun la => splitItems r.program k la.2) = some c ∧ l = c.1 := by
  unfold Record.rotData at h
  rcases hc : ((r.exprLegs K a).bind fun la => splitItems r.program k la.2) with _ | c <;> simp_all

theorem Record.wrapEs_detached_none {i o : ℕ} {t : RTree} {w : ℕ} (hE : r.exprs[i]? = some (.detached t w))
    (h : Record.detData Cat K r t w = none) : Record.wrapEs Cat K r leg i o = ([], []) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he]
  unfold Record.detData at h
  split
  · simp_all
  · rfl

theorem Record.detData_some {t : RTree} {w : ℕ} {d : Bool × ℕ} (h : Record.detData Cat K r t w = some d) :
    ∃ m, (K.detached t r.program w).src = [m] ∧ d = (Cat.side m, (Cat.wl m).length) := by
  unfold Record.detData at h
  split at h
  · exact ⟨_, by assumption, (Option.some.inj h).symm⟩
  · simp at h

theorem Record.wrapEs_rotMap_none {i o tR tL j k : ℕ} (hE : r.exprs[i]? = some (.rotMap tR tL j k))
    (h : Record.rotMapData Cat K r leg i tR tL j k = none) : Record.wrapEs Cat K r leg i o = ([], []) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he]
  unfold Record.rotMapData at h
  repeat' split
  all_goals first | rfl | simp_all

theorem Record.rotMapData_some {i tR tL j k : ℕ} {d : List Item × Bool × Bool × ℕ}
    (h : Record.rotMapData Cat K r leg i tR tL j k = some d) :
    ∃ (lR lL lJ cJ cR cL cLt cRt : List Item × List Item) (oR oL : Option (RotSide P)),
      r.exprLegs K tR = some lR ∧ r.exprLegs K tL = some lL ∧ r.exprLegs K j = some lJ ∧
      splitItems r.program k lJ.2 = some cJ ∧
      splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR ∧
      splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL ∧
      splitItems r.program k lL.2 = some cLt ∧ splitItems r.program k lR.2 = some cRt ∧
      rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
        (itemsWord r.program cR.1) (itemsWord r.program cRt.2) = some oR ∧
      rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
        (itemsWord r.program cL.1) (itemsWord r.program cLt.2) = some oL ∧
      d = (cJ.1, oR.isSome, oL.isSome, max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length) := by
  unfold Record.rotMapData at h
  split at h
  · rename_i lR lL lJ hR hL hJ
    split at h
    · rename_i cJ cR cL cLt cRt hcJ hcR hcL hcLt hcRt
      split at h
      · rename_i oR oL hoR hoL
        exact ⟨lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, hR, hL, hJ, hcJ, hcR, hcL, hcLt, hcRt, hoR, hoL,
          (Option.some.inj h).symm⟩
      · simp at h
    · simp at h
  · simp at h

end SymPlGH.Paper.Section14Composite
