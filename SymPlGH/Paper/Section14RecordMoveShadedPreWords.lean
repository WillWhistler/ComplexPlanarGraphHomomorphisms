module

public import SymPlGH.Paper.Section14RecordMoveShadedMergedWords
public import SymPlGH.Paper.Section14RecordMoveShadedFormsBare
public import SymPlGH.Paper.Section14RecordMoveShadedFormsLengths
public import SymPlGH.Paper.Section14RecordMoveShadedPipeHyps
public import SymPlGH.Paper.Section14RecordMoveShadedCupsHyps

/-!
# The merged content before the closings reads the merged reading (proof of Lemma 14.23, `Boxes`)

The last of the eight nodes of the merged content of `Record.sb`, before the closings of the removed crossings, has as
its string the strings of the items of the merged reading before the normal forms, by the passages of the merged
reading (`Record.sb_pre_tgt`), and so its letters have the dimensions of those strings (`Record.sb_pre_dims`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem rotateOut_tgt_split {x : NVal} {X Y : Word} (h : x.tgt = X ++ Y) :
    (NVal.rotateOut X.length x).tgt = Y ++ X := by
  simp only [NVal.rotateOut, h, List.drop_left, List.take_left]

/-- The string of a content wrapped in the cup of the string of a node: the dual of the string, the content, the
string. -/
def wrapWords (ws : WordProgram) (o : Option ℕ) : Word × Word :=
  match o with
  | some p => (WordNode.dualWord (ws.word p), ws.word p)
  | none => ([], [])

theorem wrapVal_tgt (ws : WordProgram) (o : Option ℕ) (x : NVal) :
    (wrapVal (o.map ws.word) x).tgt = (wrapWords ws o).1 ++ x.tgt ++ (wrapWords ws o).2 := by
  cases o with
  | none => simp [wrapVal, wrapWords]
  | some p =>
    simp only [Option.map_some, wrapVal, wrapWords]
    have : (NVal.insertOut 0 (NVal.cupOf (ws.word p)) x).tgt = ws.word p ++ (WordNode.dualWord (ws.word p) ++ x.tgt) := by
      simp [NVal.insertOut, NVal.cupOf]
    rw [rotateOut_tgt_split this, List.append_assoc]

theorem dualCupWords_flatten (ws : WordProgram) (l : List (ℕ × Bool)) :
    (dualCupWords ws l).flatten = WordNode.dualWord (cupWords ws l).flatten := by
  rw [dualWord_flatten]
  simp [dualCupWords, cupWords, List.map_map, Function.comp_def]

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The string of the merged content before the closings** (proof of Lemma 14.23, `Boxes`): the last of the eight
nodes of the merged content of `Record.sb` reads the strings of the items of the merged reading before the normal
forms, by the passages of the merged reading. -/
theorem sb_pre_tgt (hK : K.DetachedLocal) (hI : RunInv K r) (hFS : SBFaceShape r d)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) :
    (nodeValue K (r.sb d) (r.exprs.length + 7)).tgt = (r.sbReading₀ d).flatMap (r.sbV d) := by
  have h₁ : r.sbF₁ d ∈ r.faces := by
    unfold Record.sbF₁; rw [List.getD_eq_getElem _ _ hFS.i₁_lt]; exact List.getElem_mem _
  have h₂ : r.sbF₂ d ∈ r.faces := by
    unfold Record.sbF₂; rw [List.getD_eq_getElem _ _ hFS.i₂_lt]; exact List.getElem_mem _
  -- the merged reading by the groups of the merged content
  obtain ⟨B, hB₁, hB₂⟩ := Record.sb_pre_coarse hI d hFS hR₁ hR₂
  have eR : (r.sbReading₀ d).flatMap (r.sbV d) = (r.sbPre d).flatten := by
    rw [List.flatMap_def, hB₂, hB₁, List.flatten_flatten]
  rw [eR, (Record.sb_merged_agree hK hI d h₁ h₂).1,
    ← Record.sb_mergedVal_eq hI d h₁ h₂ hFS.q_mem hFS.p_mem hR₁ hR₂]
  -- the two contents
  set ws := (r.sb d).program with hws
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have s₁ := Record.content_rot_split hI h₁ hFS.q_mem (stretchItemsOf (r.sbParts d).I).length more
  have s₂ := Record.content_rot_split hI h₂ hFS.p_mem (stretchItemsOf (r.sbParts d).J).length more
  rw [← hmore] at s₁ s₂
  have e₁ : ((((r.sbF₁ d).2.1.drop ((r.sbF₁ d).1.idxOf (r.graph.sbQ d) + 1)).reverse.flatten ++
      ((r.sbF₁ d).2.1.getD ((r.sbF₁ d).1.idxOf (r.graph.sbQ d)) []).take (stretchItemsOf (r.sbParts d).I).length)) =
      r.sbRot₁ d := rfl
  have e₂ : ((((r.sbF₂ d).2.1.drop ((r.sbF₂ d).1.idxOf (r.graph.sbP d) + 1)).reverse.flatten ++
      ((r.sbF₂ d).2.1.getD ((r.sbF₂ d).1.idxOf (r.graph.sbP d)) []).take (stretchItemsOf (r.sbParts d).J).length)) =
      r.sbRot₂ d := rfl
  rw [e₁] at s₁
  rw [e₂] at s₂
  have hall : ∀ f ∈ r.faces, ∀ x ∈ f.2.1.flatten, x ∈ r.allItems := fun f hf x hx =>
    List.mem_flatMap.mpr ⟨f, hf, hx⟩
  have iw : ∀ l : List RItem, (∀ x ∈ l, x ∈ r.allItems) → itemsWord ws (l.map r.itemOf) = l.flatMap r.itemWord :=
    fun l hl => by rw [hws, hmore]; exact Record.itemsWord_itemOf hI hl more
  have hR₁' : ∀ x ∈ r.sbRot₁ d, x ∈ r.allItems := fun x hx => hall _ h₁ x (rot_mem_flatten _ _ _ (.inl hx))
  have hR₂' : ∀ x ∈ r.sbRot₂ d, x ∈ r.allItems := fun x hx => hall _ h₂ x (rot_mem_flatten _ _ _ (.inl hx))
  have hR₆ : ∀ x ∈ r.sbRest₂ d, x ∈ r.allItems := fun x hx => hall _ h₂ x (rot_mem_flatten _ _ _ (.inr hx))
  set A₁ := itemsWord ws ((r.sbRot₁ d).map r.itemOf) with hA₁
  set A₂ := itemsWord ws ((r.sbRot₂ d).map r.itemOf) with hA₂
  have t₁ : (nodeValue K r (r.sbF₁ d).2.2).tgt = A₁ ++ (r.sbY₁ d).flatMap r.itemWord := by
    rw [s₁]; simp [Record.sbY₁, List.append_assoc]
  have t₂ : (nodeValue K r (r.sbF₂ d).2.2).tgt = A₂ ++ ((r.sbRest₂ d).flatMap r.itemWord ++
      (r.sbZ₂ d).flatMap r.itemWord) := by
    rw [s₂]; simp [Record.sbRest₂, Record.sbZ₂, List.append_assoc]
  have i₆ : itemsWord ws (r.sbIts₆ d) = (wrapWords ws (r.sbParts d).sI.1).1 ++ (r.sbRest₂ d).flatMap r.itemWord := by
    unfold Record.sbIts₆ wrapWords
    rw [itemsWord, List.flatMap_append]
    rw [show List.flatMap (Item.word ws) ((r.sbRest₂ d).map r.itemOf) = (r.sbRest₂ d).flatMap r.itemWord from
      iw _ hR₆]
    cases (r.sbParts d).sI.1 with
    | none => rfl
    | some p => simp [Item.word]
  -- the merged value
  have hT : ((wrapVal ((r.sbParts d).sI.1.map ws.word) (NVal.rotateOut A₂.length (nodeValue K r (r.sbF₂ d).2.2))).tensor
      (wrapVal ((r.sbParts d).sLL.1.map ws.word) (NVal.rotateOut A₁.length (nodeValue K r (r.sbF₁ d).2.2)))).tgt =
      ((wrapWords ws (r.sbParts d).sI.1).1 ++ (r.sbRest₂ d).flatMap r.itemWord) ++
        ((r.sbZ₂ d).flatMap r.itemWord ++ A₂ ++ (wrapWords ws (r.sbParts d).sI.1).2 ++
          (wrapWords ws (r.sbParts d).sLL.1).1 ++ (r.sbY₁ d).flatMap r.itemWord ++ A₁ ++
          (wrapWords ws (r.sbParts d).sLL.1).2) := by
    simp only [NVal.tensor, wrapVal_tgt, rotateOut_tgt_split t₁, rotateOut_tgt_split t₂, List.append_assoc]
  have m : (sbMergedVal ws (r.sbParts d).sLL.1 (r.sbParts d).sI.1 A₁.length A₂.length
      (itemsWord ws (r.sbIts₆ d)).length (nodeValue K r (r.sbF₁ d).2.2) (nodeValue K r (r.sbF₂ d).2.2)).tgt =
      ((r.sbZ₂ d).flatMap r.itemWord ++ A₂ ++ (wrapWords ws (r.sbParts d).sI.1).2 ++
          (wrapWords ws (r.sbParts d).sLL.1).1 ++ (r.sbY₁ d).flatMap r.itemWord ++ A₁ ++
          (wrapWords ws (r.sbParts d).sLL.1).2) ++
        ((wrapWords ws (r.sbParts d).sI.1).1 ++ (r.sbRest₂ d).flatMap r.itemWord) := by
    unfold sbMergedVal
    rw [i₆]
    exact rotateOut_tgt_split hT
  rw [m]
  -- the groups of the merged content
  obtain ⟨hwL, -, hwI, -⟩ := Record.sb_cupsHyps hI d
  have cI : (cupWordsO ws (r.sbParts d).sI.1 (r.sbIc d)).flatten = (wrapWords ws (r.sbParts d).sI.1).2 ∧
      (dualCupWordsO ws (r.sbParts d).sI.1 (r.sbIc d)).flatten = (wrapWords ws (r.sbParts d).sI.1).1 := by
    cases h : (r.sbParts d).sI.1 with
    | none => simp [cupWordsO, dualCupWordsO, wrapWords]
    | some p =>
      simp only [cupWordsO, dualCupWordsO, wrapWords]
      rw [dualCupWords_flatten, ← itemsString_eq_cupWords, hwI p h]
      exact ⟨rfl, rfl⟩
  have cL : (cupWordsO ws (r.sbParts d).sLL.1 (r.sbLc d)).flatten = (wrapWords ws (r.sbParts d).sLL.1).2 ∧
      (dualCupWordsO ws (r.sbParts d).sLL.1 (r.sbLc d)).flatten = (wrapWords ws (r.sbParts d).sLL.1).1 := by
    cases h : (r.sbParts d).sLL.1 with
    | none => simp [cupWordsO, dualCupWordsO, wrapWords]
    | some p =>
      simp only [cupWordsO, dualCupWordsO, wrapWords]
      rw [dualCupWords_flatten, ← itemsString_eq_cupWords, hwL p h]
      exact ⟨rfl, rfl⟩
  have a₁ : A₁ = (r.sbRot₁ d).flatMap r.itemWord := iw _ hR₁'
  have a₂ : A₂ = (r.sbRot₂ d).flatMap r.itemWord := iw _ hR₂'
  unfold Record.sbPre
  rw [← hws]
  simp only [List.flatten_append, ← List.flatMap_def, cI.1, cI.2, cL.1, cL.2, a₁, a₂, List.append_assoc]

/-- **The letters of the merged content before the closings** have the dimensions of the strings of the items of the
merged reading before the normal forms. -/
theorem sb_pre_dims (hK : K.DetachedLocal) (hI : RunInv K r) (hFS : SBFaceShape r d)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) :
    (nodeValue K (r.sb d) (r.exprs.length + 7)).tgt.map (fun a => K.A.dim a.1) =
      (r.sbReading₀ d).flatMap (fun it => (r.sbV d it).map (fun a => K.A.dim a.1)) := by
  rw [sb_pre_tgt hK hI hFS hR₁ hR₂, List.map_flatMap]

end Record

end SymPlGH.Paper.Section14Record
