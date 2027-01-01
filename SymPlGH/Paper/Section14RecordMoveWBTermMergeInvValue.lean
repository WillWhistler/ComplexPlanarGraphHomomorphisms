module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsValue

/-!
# The unshaded bigon on records: the content of the merged face after the merge (Theorem 14.10, `The diagram`)

After the merge on records (`Record.mergeOp`) the face beyond, renumbered past the removed disk, holds the content
written by `Record.mgContent`; its value is the content beyond rotated by the letters of `U S`, beside the content of
the disk rotated by the letters before the near side of `P`, closed at the letters of `V U` against the string of
`S`, and rotated by the letters of `V`, at every output of the length of its target; its target is the string of
`U a V` (`Record.mergeOp_content`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem map_fst_modify_setc (l : List (List ℕ × List (List RItem) × ℕ)) (j c : ℕ) :
    (l.modify j (fun f => (f.1, f.2.1, c))).map Prod.fst = l.map Prod.fst := by
  apply List.ext_getElem (by simp)
  intro m h₁ h₂
  simp only [List.getElem_map, List.getElem_modify]
  split <;> rfl

theorem faceIdx_eq_of_fst {r r' : Record} (h : r'.faces.map Prod.fst = r.faces.map Prod.fst) (j : ℕ) :
    r'.faceIdx j = r.faceIdx j := by
  unfold Record.faceIdx
  have e : ∀ l : List (List ℕ × List (List RItem) × ℕ),
      l.findIdx (fun f => decide (j ∈ f.1)) = (l.map Prod.fst).findIdx (fun d => decide (j ∈ d)) := by
    intro l; rw [List.findIdx_map]; rfl
  rw [e, e, h]

/-- **The content of the merged face after the merge** (`Record.mergeOp`). -/
theorem Record.mergeOp_content (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    nodeValue K (r.mergeOp i vis ops) ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) =
        nodeValue K (r.mgContent i vis ops) ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) ∧
      (∀ o, o.length = (nodeValue K r (r.contentOf (r.faceIdx (r.graph.mgKz i)))).tgt.length +
          (nodeValue K r (r.contentOf (r.faceIdx i))).tgt.length -
            2 * (itemsString r.program ((r.mgS i vis).map r.itemPair)).length →
        (nodeValue K (r.mgContent i vis ops) ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)))).f o [] =
          (NVal.rotateOut (itemsString r.program ((r.mgV i vis).map r.itemPair)).length
            (NVal.closeOut K.A.dim ((itemsString r.program ((r.mgV i vis).map r.itemPair)).length +
                (itemsString r.program ((r.mgU i).map r.itemPair)).length)
              (itemsString r.program ((r.mgS i vis).map r.itemPair)).length
              ((NVal.rotateOut (itemsString r.program ((r.mgU i ++ r.mgS i vis).map r.itemPair)).length
                  (nodeValue K r (r.contentOf (r.faceIdx (r.graph.mgKz i))))).tensor
                (NVal.rotateOut (itemsString r.program ((r.mgDiskPre i vis).map r.itemPair)).length
                  (nodeValue K r (r.contentOf (r.faceIdx i))))))).f o []) ∧
      (nodeValue K (r.mgContent i vis ops) ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)))).tgt =
        (NVal.rotateOut (itemsString r.program ((r.mgV i vis).map r.itemPair)).length
          (NVal.closeOut K.A.dim ((itemsString r.program ((r.mgV i vis).map r.itemPair)).length +
              (itemsString r.program ((r.mgU i).map r.itemPair)).length)
            (itemsString r.program ((r.mgS i vis).map r.itemPair)).length
            ((NVal.rotateOut (itemsString r.program ((r.mgU i ++ r.mgS i vis).map r.itemPair)).length
                (nodeValue K r (r.contentOf (r.faceIdx (r.graph.mgKz i))))).tensor
              (NVal.rotateOut (itemsString r.program ((r.mgDiskPre i vis).map r.itemPair)).length
                (nodeValue K r (r.contentOf (r.faceIdx i))))))).tgt ∧
      (nodeValue K (r.mgContent i vis ops) ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)))).tgt =
        (r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis).flatMap r.itemWord ∧
      ((r.mergeOp i vis ops).faces.getD
          (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
            else r.faceIdx (r.graph.mgKz i)) ([], [], 0)).2.2 =
        (r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)) := by
  obtain ⟨fm, more, es, hp, hx, -, -, hfr, hn, hag, ht, hlen, -, -, -, -, hg, -, -, -, -, -, cD, hfa⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  rw [← hn]
  refine ⟨nodeValue_eq_of K rfl rfl _, fun o ho => hag.2.2 o [] (by omega), hag.2.1, ht, ?_⟩
  -- the face beyond after the merge
  set C := r.mgContent i vis ops with hC
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  have hfst : C.faces.map Prod.fst = r.faces.map Prod.fst := by
    rw [hfa, map_fst_modify_setc, map_fst_modify_setc]
  have hBi : C.faceIdx (C.graph.mgKz i) = fB := by rw [hg]; exact faceIdx_eq_of_fst hfst _
  have hDi : C.faceIdx i = fD := faceIdx_eq_of_fst hfst _
  have hlenC : C.faces.length = r.faces.length := by rw [hfa]; simp
  have hBlt : fB < C.faces.length := by rw [hlenC]; exact hsh.fB_lt
  have hcont : (C.faces[fB]'hBlt).2.2 = fm.node := by
    rw [hn]; simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hBlt]
  show ((((C.faces.modify (C.faceIdx (C.graph.mgKz i)) (C.mgFaceB i (r.mgRoot i vis))).eraseIdx (C.faceIdx i)).map
    (renumberFace (ubKeep C.graph i))).getD (if fD < fB then fB - 1 else fB) ([], [], 0)).2.2 = fm.node
  rw [hBi, hDi]
  have hBD := hsh.fB_ne
  have hget : (C.faces.modify fB (C.mgFaceB i (r.mgRoot i vis)))[fB]? = some (C.mgFaceB i (r.mgRoot i vis) (C.faces[fB]'hBlt)) := by
    simp [List.getElem?_modify, List.getElem?_eq_getElem hBlt]
  by_cases h : fD < fB
  · rw [if_pos h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eraseIdx, if_neg (by omega),
      show fB - 1 + 1 = fB by omega, hget]
    simp [renumberFace, Record.mgFaceB, hcont]
  · rw [if_neg h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eraseIdx, if_pos (by omega), hget]
    simp [renumberFace, Record.mgFaceB, hcont]
