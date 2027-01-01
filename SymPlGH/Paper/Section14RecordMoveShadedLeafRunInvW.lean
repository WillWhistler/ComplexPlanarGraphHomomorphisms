module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWFacts
public import SymPlGH.Paper.Section14RecordContentGStateRun

/-!
# The shaded doubled leaf keeps the invariants of the run, away from the final digon (Lemma 14.9(b), proof of
Lemma 14.23)

The content of an old face stands at its items and reads its strings on every record that extends the record and
keeps its form (`Record.FaceW.of_old`). Away from the final digon the record after the shaded doubled leaf keeps the
invariants of the expressions and forms through the contents when the pipeline does on the scratch record; when the
merged content and the contents of the other faces merge, group by group, to the strings of the readings after the
move, the record keeps the invariants of the run and its forms are sound (`shadedLeafOp_runInv_nonfinal_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The content of an old face reads the strings of its reading on a record that extends the record and keeps the
form of the content.** -/
theorem Record.FaceW.of_old {r s : Record} (hI : RunInv K r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hext : r.Extends s)
    (hfo : ∀ g ∈ r.forms, g.node = f.2.2 → g ∈ s.forms) (hnd : (s.forms.map BVForm.node).Nodup) {fi : ℕ}
    (hc : s.contentOf fi = f.2.2) : s.FaceW K fi ((Record.faceReading f).map r.itemWord) := by
  obtain ⟨fm, hfm, hn⟩ := hF.2 f hf
  obtain ⟨its, hl, hF₂⟩ := hI.contentItems f hf
  obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems fm hfm
  rw [hn, hl] at h₁
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨-, rfl⟩ := h₁
  have hlt : f.2.2 < r.exprs.length := by rw [← hn]; exact (hF.1 fm hfm).1
  obtain ⟨cs, ct, hce, -, hct, hcon'⟩ := hI.typed f.2.2 hlt
  rw [hl] at hce
  simp only [Option.some.injEq, Prod.mk.injEq] at hce
  obtain ⟨rfl, rfl⟩ := hce
  have hword := hI.contentWord f hf
  rw [← hct, itemsWord_flatten_map] at hword
  have hW : its.map (itemsWord r.program) = (Record.faceReading f).map r.itemWord :=
    map_words_of_lengths hF₂ (fun it _ => itemWord_length' r it) hword
  have hon := itemsOn_of_wellTyped hI.typed
  obtain ⟨more, hmore⟩ := hext.program
  have hin : ∀ l ∈ its, ∀ x ∈ l, x.InProgram r.program := fun l hl' x hx =>
    hcon' x (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl', hx⟩))
  refine ⟨fm, ?_, src, its, ?_, ?_, ?_, ?_⟩
  · rw [hc, ← hn]; exact Record.FaceAt.formOfNode_of_mem hnd (hfo fm hfm hn)
  · rw [exprLegs_extend hK hext hI.backward hI.exprsBelow hon _ (by rw [hn]; exact hlt), hn, hl]
  · rw [exprLegs_extend hK hext hI.backward hI.exprsBelow hon _ (hF.1 fm hfm).2.1, h₂]
  · rw [hmore, map_itemsWord_append_prog hin, hW]
  · rw [hmore]
    intro l hl' x hx
    have hx' := hin l hl' x hx
    exact ⟨hx'.append more, by rw [Item.word_append _ _ x hx']; exact item_word_ne' hI.wordsNonempty hx'⟩

variable {d : ℕ} {r : Record}

/-- **The record after the shaded doubled leaf, away from the final digon, keeps the invariants of the run with sound
forms**, when the pipeline keeps the invariants through the contents on the scratch record with the merged content
spelling `W'`, `W'` merges to the strings of the reading of the merged face, the other faces merge the strings of
their readings to those after the move, and the trees, stretches, darts and keys keep their invariants. -/
theorem shadedLeafOp_runInv_nonfinal_of (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r' : Record} (hI : RunInv K r)
    (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    (hG : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) ((r.slCl ops scale d N).1,
      (r.slCl ops scale d N).2.1)).GState K Kt letters (kbank K) (kgen K)) {W' : List Word}
    (hW : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) ((r.slCl ops scale d N).1,
      (r.slCl ops scale d N).2.1)).FaceW K 0 W')
    (hS3 : ∃ B : List (List Word), B.flatten = W' ∧
      B.map List.flatten = (Record.faceReading (r.slMerged ops scale d N)).map r'.itemWord)
    (hS4 : r.SLOtherWords r' d)
    (htrees : r'.TreesNormal ∧ (∀ t ∈ r'.trees, t.NodesBelow r'.program.length) ∧
      (∀ t ∈ r'.trees, t.ReadoutsFit r'.program) ∧ r'.ItemsKeyed ∧
      ((r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count) ∧
      ((r'.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r'.faces, ∀ i ∈ f.1, i < r'.graph.count) ∧
        ∀ f ∈ r'.faces, f.2.1.length = f.1.length) ∧
      (r'.rtrees.flatMap RTree.keys).Nodup ∧ r'.EntriesStart ∧
      (∀ it ∈ r'.allItems, it ∈ r'.rtrees.flatMap RTree.ritems) ∧
      (∀ s ∈ r'.stretches, r'.graph.shaded.getD s.1 false = true)) :
    RunInv K r' ∧ r'.FormsSound K Kt := by
  obtain ⟨N', hN', hp, he, hfo, hfa⟩ := shadedLeafOpAt_nonfinal ops test scale h hf
  rw [hN] at hN'; cases hN'
  obtain ⟨hG', hWW⟩ := shadedLeafOp_gstate_nonfinal ops test scale h hf hN hiW hG
  have hE := hG'.exprInv
  set iW := Section14Record.faceOf r (r.graph.L d) with hiWdef
  have hext : r.Extends r' := by
    obtain ⟨⟨more, hm, -⟩, ⟨new, hn, -⟩⟩ := shadedLeafOp_grows ops test scale h
    obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
    exact ⟨⟨m₀ ++ more, by rw [hm, hm₀, List.append_assoc]⟩, ⟨new, hn⟩⟩
  have hget : ∀ (i : ℕ) (hi : i < r'.faces.length), r'.faces[i] =
      if i = iW then r.slMerged ops scale d N else r.slFi d (r.faces[i]'(by rw [hfa] at hi; simpa using hi)) := by
    intro i hi
    simp only [hfa, List.getElem_mapIdx]
  have hC : ∀ f ∈ r'.faces,
      (∃ its : List (List Item), r'.exprLegs K f.2.2 = some ([], its.flatten) ∧
        List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord r'.program l).length =
          (r'.program.word it.node).length) (Record.faceReading f) its) ∧
      (nodeValue K r' f.2.2).tgt = (Record.faceReading f).flatMap r'.itemWord := by
    intro f hf'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf'
    have hir : i < r.faces.length := by rw [hfa] at hi; simpa using hi
    by_cases hiw : i = iW
    · subst hiw
      obtain ⟨B, hB₁, hB₂⟩ := hS3
      have hfi : r'.faces[iW] = r.slMerged ops scale d N := by rw [hget]; simp
      have h₀ := hWW W' hW
      rw [← hB₁] at h₀
      exact Record.FaceW.content_of_coarse hG' hi h₀ (by rw [hfi]; exact hB₂)
    · obtain ⟨B, hB₁, hB₂⟩ := hS4 i hir hiw
      have hfi : r'.faces[i] = r.slFi d (r.faces[i]'hir) := by rw [hget]; simp [hiw]
      have hmem : r.faces[i]'hir ∈ r.faces := List.getElem_mem _
      have hne : (r.faces[i]'hir).2.2 ≠ (r.slW d).2.2 := by
        rw [Record.slW_eq hiW]
        intro e'
        have := (List.Nodup.getElem_inj_iff hI.contentsFree.1 (i := i) (j := iW) (hi := by simpa using hir)
          (hj := by simpa using hiW)).mp (by simpa using e')
        exact hiw this
      have hold : r'.FaceW K i ((Record.faceReading (r.faces[i]'hir)).map r.itemWord) := by
        refine Record.FaceW.of_old hI hF hK hmem hext (fun g hg hgn => ?_) hG'.formsNodup.1 ?_
        · rw [hfo]
          exact List.mem_append_left _ (List.mem_filter.mpr ⟨hg, by simpa [hgn] using hne⟩)
        · unfold Record.contentOf
          rw [List.getD_eq_getElem _ _ hi, hfi]; rfl
      rw [← hB₁] at hold
      exact Record.FaceW.content_of_coarse hG' hi hold (by rw [hfi]; exact hB₂)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := htrees
  exact ⟨{ backward := hE.backward
           normal := t1
           treesBelow := t2
           fit := t3
           keyed := t4
           typed := hE.typed
           exprsBelow := hE.exprsBelow
           exprLinear := hE.exprLinear
           exprBackward := hE.exprBackward
           contentsFree := hE.contentsFree
           contentItems := fun f hf' => (hC f hf').1
           stretchesKeyed := t5
           facesNodup := t6
           keysNodup := t7
           wordsNonempty := hE.wordsNonempty
           formItems := hE.formItems
           mapsFree := hE.mapsFree
           formsNodup := hE.formsNodup
           formsInBanks := hE.formsInBanks
           formsGen := hE.formsGen
           exprTyped := hE.exprTyped
           entriesStart := t8
           itemsOfTrees := t9
           fixedArity := hE.fixedArity
           stretchesShaded := t10
           contentLetters := fun f hf' => by rw [(hC f hf').2, List.map_flatMap]
           belowSep := hE.belowSep
           contentWord := fun f hf' => (hC f hf').2 }, hG'.formsSound⟩

/-- **The record after the shaded doubled leaf, away from the final digon, keeps the invariants of the run with sound
forms**, from the strings of the block, of the output list of the leaf's box, of the merged reading and of the other
faces (`Record.SLBlockCoarse`, `Record.SLCfineString`, `Record.SLMergedWords`, `Record.SLOtherWords`), the facts of
the box of the closed tree of the leaf and the invariants of the trees, stretches, darts and keys after the move. -/
theorem shadedLeafOp_runInv_nonfinal (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (scale : ℕ → ℕ) (N : ℕ) (nm : Naming)
    (hI : RunInv K r) (hF : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) {T : List RItem}
    (hT₁ : Record.faceReading (r.slW d) = r.slY₀ d ++ T)
    (hT₂ : T ++ r.slY₀ d = r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d)
    -- the box of the closed tree of the leaf
    (ht : (r.slLeafTree d).NodesBelow (r.slProgram d).length) (hN : kbank K (r.graph.slSide d) N)
    (hsrc : (K.detached (r.slLeafTree d) (r.slProgram d) N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)))
    (hgen : kgen K (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)))
    {l : List Item} (hitems : (r.slLeafTree d).isEmptyEquality = false → (r.slLeafTree d).items = some l)
    (htgt : (r.slLeafTree d).isEmptyEquality = false →
      (K.detached (r.slLeafTree d) (r.slProgram d) N).tgt = itemsWord (r.slProgram d) (dualItems l))
    (hl : ∀ x ∈ dualItems l, x.InProgram (r.slProgram d) ∧ x.word (r.slProgram d) ≠ [])
    (hDet : (r.slLeafTree d).isEmptyEquality = false →
      itemsWord (r.slProgram d) (dualItems l) =
        WordNode.dualWord (itemsString (r.slProgram d) (r.slTu₀ d).clearStubs.contour))
    (hU : (r.slLeafTree d).isEmptyEquality = true → (r.slTu₀ d).clearStubs.contour = [])
    -- the closed tree of the leaf before its normal form
    (ht₀ : (r.slTu₀ d).NodesBelow (r.slProgram d).length)
    (hc₀ : ∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slProgram d).length)
    (hc₀' : ∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slProgram d).length)
    (hk : (r.slTu₀ d).keys.Nodup)
    (hmine : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTu₀ d).keys)) = (r.slTu₀ d).deadCross)
    -- the block: the strings of `S_u B`, item by item, merge to the strings of the entries of `V`
    (hcoarse : ∃ B : List (List Word), B.flatten = (r.slSegU d ++ r.slBs d).map (fun it => crossWord (r.slProgram d)
        (r.slItemFlag it).1 (r.slItemFlag it).2) ∧
      B.map List.flatten = (r.slV d).map (fun x => crossWord (r.slProgram d) x.1 x.2))
    (test : Bool × RTree × WordProgram → Option ℕ) {r' : Record}
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false)
    (hNt : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hCf : r.SLCfineString d) (hMW : r.SLMergedWords r' d ops scale N) (hS4 : r.SLOtherWords r' d)
    (htrees : r'.TreesNormal ∧ (∀ t ∈ r'.trees, t.NodesBelow r'.program.length) ∧
      (∀ t ∈ r'.trees, t.ReadoutsFit r'.program) ∧ r'.ItemsKeyed ∧
      ((r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count) ∧
      ((r'.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r'.faces, ∀ i ∈ f.1, i < r'.graph.count) ∧
        ∀ f ∈ r'.faces, f.2.1.length = f.1.length) ∧
      (r'.rtrees.flatMap RTree.keys).Nodup ∧ r'.EntriesStart ∧
      (∀ it ∈ r'.allItems, it ∈ r'.rtrees.flatMap RTree.ritems) ∧
      (∀ s ∈ r'.stretches, r'.graph.shaded.getD s.1 false = true)) :
    RunInv K r' ∧ r'.FormsSound K Kt := by
  obtain ⟨Vf, hS2, hVf, hst, hclose, hS3⟩ := hMW
  obtain ⟨hG, hW, -⟩ := Record.slScratchF_nonfinal (letters := letters) hK hdim PL ops hrot M hbl scale N nm hI hF hon
    hiW hT₁ hT₂ ht hN hsrc hnat hgen hitems htgt hl hDet hU ht₀ hc₀ hc₀' hk hmine hcoarse Vf hCf hS2 hVf hst hclose
  exact shadedLeafOp_runInv_nonfinal_of ops test scale hI hF hK h hf hNt hiW hG hW hS3 hS4 htrees

end SymPlGH.Paper.Section14Record
