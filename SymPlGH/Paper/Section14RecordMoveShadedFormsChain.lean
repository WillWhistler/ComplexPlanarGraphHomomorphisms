module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsCups
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent

/-!
# The merged content with its form, all the steps (proof of Lemma 14.23, `Boxes`)

The pipeline of the merged content (`Record.sbPipe`) on the scratch record: the content of the second face after it
keeps the invariants of a rotated face with a form found for it, a new node, and its value agrees with the two
contents rotated, wrapped in their cups, juxtaposed, rotated to the reading and closed at the removed crossings
(`sbPipe_spec`); the earlier nodes keep their values and the program extends the program of the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem NVal.AgreeL.wrapVal {x y : NVal} (h : NVal.AgreeL x y) (o : Option Word) :
    NVal.AgreeL (SymPlGH.Paper.Section14Record.wrapVal o x) (SymPlGH.Paper.Section14Record.wrapVal o y) := by
  cases o with
  | none => exact h
  | some W => exact (h.insertOut (Nat.zero_le _) _).rotateOut _

theorem NVal.AgreeL.sbCloseVal (dim : ℕ → ℕ) (ws : WordProgram) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) {x y : NVal}, NVal.AgreeL x y → SbClosesFit ws l its x.tgt →
      NVal.AgreeL (SymPlGH.Paper.Section14Record.sbCloseVal dim ws l its x)
        (SymPlGH.Paper.Section14Record.sbCloseVal dim ws l its y)
  | [], _, _, _, h, _ => h
  | (key, p, inv) :: rest, its, x, y, h, ⟨Y₁, Y₂, hY₁, hW, hfit⟩ => by
    have hb : sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key)) + 2 * (ws.word p).length ≤
        x.tgt.length := by
      rw [hW, ← hY₁]; simp [closeWord_length, WordNode.dualWord]; omega
    have hc := h.closeOut dim hb
    have ht : (NVal.closeOut dim (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))) (ws.word p).length
        x).tgt = Y₁ ++ Y₂ := by
      simp only [NVal.closeOut]
      rw [hW, ← hY₁]
      have hl : (closeWord ws p (!inv) ++ WordNode.dualWord (closeWord ws p (!inv))).length = 2 * (ws.word p).length := by
        simp [closeWord_length, WordNode.dualWord]; omega
      rw [List.take_left, show Y₁ ++ (closeWord ws p (!inv) ++ WordNode.dualWord (closeWord ws p (!inv)) ++ Y₂) =
        (Y₁ ++ (closeWord ws p (!inv) ++ WordNode.dualWord (closeWord ws p (!inv)))) ++ Y₂ by simp,
        List.drop_left' (by simp [hl])]
    exact NVal.AgreeL.sbCloseVal dim ws rest _ hc (by rw [ht]; exact hfit)

/-- The items past which the merged content is rotated to the reading: `pI^∨`, then the rest of the entry of `P_x`. -/
def Record.sbIts₆ (r : Record) (d : ℕ) : List Item :=
  (match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf

/-- **The merged content before the closings**, from the two contents: rotated by `L₁` and `L₂` letters, wrapped in
the cups of `pL` and `pI`, juxtaposed (the second first), and rotated by `L₆` letters. -/
def sbMergedVal (ws : WordProgram) (pL pI : Option ℕ) (L₁ L₂ L₆ : ℕ) (V₁ V₂ : NVal) : NVal :=
  NVal.rotateOut L₆ ((wrapVal (pI.map ws.word) (NVal.rotateOut L₂ V₂)).tensor
    (wrapVal (pL.map ws.word) (NVal.rotateOut L₁ V₁)))

theorem itemsWord_grow {ws more : WordProgram} {l : List Item} (h : ∀ it ∈ l, it.InProgram ws) :
    itemsWord (ws ++ more) l = itemsWord ws l := itemsWord_append_prog _ _ _ h

theorem optMap_word_grow {ws more : WordProgram} {o : Option ℕ} (h : ∀ p, o = some p → p < ws.length) :
    o.map (ws ++ more).word = o.map ws.word := by
  cases o with
  | none => rfl
  | some p => simp [WordProgram.word_append _ _ (h p rfl)]

variable (r : Record) (d : ℕ)

/-- **The second face, the first taken out, keeps the invariants of a rotated face** at index `0`. -/
theorem FaceRot.dropFace_zero {bank : Bool → ℕ → Prop} {s : Record} {fm : BVForm}
    (h : FaceRot K Kt letters bank s 1 fm) : FaceRot K Kt letters bank (s.dropFace 0) 0 fm := by
  have hv : ∀ j, nodeValue K (s.dropFace 0) j = nodeValue K s j := nodeValue_eq_of K rfl rfl
  have hc : (s.dropFace 0).contentOf 0 = s.contentOf 1 := by
    show ((s.faces.eraseIdx 0).getD 0 ([], [], 0)).2.2 = (s.faces.getD 1 ([], [], 0)).2.2
    rw [List.eraseIdx_zero]
    cases s.faces with
    | nil => rfl
    | cons a l => cases l <;> rfl
  have hf := h.face
  refine ⟨h.backward, h.below, h.on, ?_, ?_, h.mem, h.nodes, h.sound.of_values (le_refl _) fun i _ => hv i,
    h.right, h.left, by rw [hv, hv]; exact h.mapTgt⟩
  · show 0 < (s.faces.eraseIdx 0).length
    rw [List.eraseIdx_zero, List.length_tail]; omega
  · rw [hc]; exact h.form

/-- **The merged content with its form** (proof of Lemma 14.23, `Boxes`). -/
theorem sbPipe_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (M : MapClosure K.A.dim letters (kgen K))
    (hI : RunInv K r) (hfs : r.FormsSound K Kt)
    (hon : ∀ p < (r.sb d).program.length, MagicBlocks.OnWord letters ((r.sb d).program.word p))
    (h₁ : r.sbF₁ d ∈ r.faces) (h₂ : r.sbF₂ d ∈ r.faces) (h₁₂ : (r.sbF₁ d).2.2 ≠ (r.sbF₂ d).2.2)
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hin : ∀ it ∈ (r.sbRot₁ d).map r.itemOf ++ (r.sbRot₂ d).map r.itemOf ++ r.sbIts₆ d,
      it.InProgram (r.sb d).program ∧ ∀ a, it ≠ .wire a)
    (hpL : ∀ p, (r.sbParts d).sLL.1 = some p → p < (r.sb d).program.length)
    (hpI : ∀ p, (r.sbParts d).sI.1 = some p → p < (r.sb d).program.length)
    (hst : ∀ x ∈ NormStep.stubs (r.sbParts d).steps, x.2.1 < (r.sb d).program.length)
    (hwL : ∀ p, (r.sbParts d).sLL.1 = some p →
      (r.sb d).program.word p = (r.sbLeftPieces d).flatMap (r.sb d).program.word)
    (hlL : ∀ q ∈ r.sbLeftPieces d, q < (r.sb d).program.length)
    (hwI : ∀ p, (r.sbParts d).sI.1 = some p →
      (r.sb d).program.word p = (r.sbIPieces d).flatMap (r.sb d).program.word)
    (hlI : ∀ q ∈ r.sbIPieces d, q < (r.sb d).program.length)
    (H₁ : ∃ R, (nodeValue K r (r.sbF₁ d).2.2).tgt = itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf) ++ R)
    (H₂ : ∃ R, (nodeValue K r (r.sbF₂ d).2.2).tgt = itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf) ++ R)
    (H₆ : ∃ R, ((wrapVal ((r.sbParts d).sI.1.map (r.sb d).program.word)
        (NVal.rotateOut (itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf)).length (nodeValue K r (r.sbF₂ d).2.2))).tensor
        (wrapVal ((r.sbParts d).sLL.1.map (r.sb d).program.word)
          (NVal.rotateOut (itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf)).length
            (nodeValue K r (r.sbF₁ d).2.2)))).tgt = itemsWord (r.sb d).program (r.sbIts₆ d) ++ R)
    (H₇ : SbClosesFit (r.sb d).program (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d)
      (sbMergedVal (r.sb d).program (r.sbParts d).sLL.1 (r.sbParts d).sI.1
        (itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf)).length
        (itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf)).length
        (itemsWord (r.sb d).program (r.sbIts₆ d)).length
        (nodeValue K r (r.sbF₁ d).2.2) (nodeValue K r (r.sbF₂ d).2.2)).tgt) :
    ∃ fm, FaceRot K Kt letters (kbank K) (r.sbPipe d ops) 0 fm ∧ fm.node = (r.sbPipe d ops).contentOf 0 ∧
      NVal.AgreeL (nodeValue K (r.sbPipe d ops) fm.node)
        (sbCloseVal K.A.dim (r.sb d).program (NormStep.stubs (r.sbParts d).steps)
          (r.sbReading₀ d)
          (sbMergedVal (r.sb d).program (r.sbParts d).sLL.1 (r.sbParts d).sI.1
            (itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf)).length
            (itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf)).length
            (itemsWord (r.sb d).program (r.sbIts₆ d)).length
            (nodeValue K r (r.sbF₁ d).2.2) (nodeValue K r (r.sbF₂ d).2.2))) ∧
      (∀ i < r.exprs.length, nodeValue K (r.sbPipe d ops) i = nodeValue K r i) ∧
      (∃ more : WordProgram, (r.sbPipe d ops).program = (r.sb d).program ++ more) ∧
      r.exprs.length ≤ fm.node := by
  set ws := (r.sb d).program with hws
  set its₁ := (r.sbRot₁ d).map r.itemOf
  set its₂ := (r.sbRot₂ d).map r.itemOf
  set its₆ := r.sbIts₆ d
  set V₁ := nodeValue K r (r.sbF₁ d).2.2
  set V₂ := nodeValue K r (r.sbF₂ d).2.2
  have hin₁ : ∀ it ∈ its₁, it.InProgram ws := fun it h => (hin it (by simp [h])).1
  have hin₂ : ∀ it ∈ its₂, it.InProgram ws := fun it h => (hin it (by simp [h])).1
  have hin₆ : ∀ it ∈ its₆, it.InProgram ws := fun it h => (hin it (by simp [h])).1
  have hw : ∀ l : List Item, (∀ it ∈ l, ∀ a, it ≠ .wire a) → ∀ it ∈ l, ∀ a, it = .wire a → a.1 ∈ letters :=
    fun l h it hit a e => absurd e (h it hit a)
  have hw₁ := hw its₁ fun it h => (hin it (by simp [h])).2
  have hw₂ := hw its₂ fun it h => (hin it (by simp [h])).2
  have hw₆ := hw its₆ fun it h => (hin it (by simp [h])).2
  -- the scratch record
  set r₀ := r.sbScratch d
  obtain ⟨g₁, hr0, hn1, hg1, hu1⟩ := sbScratch_faceRot r d hK hI hfs hon h₁ h₂ h₁₂ 0 (by omega)
  obtain ⟨g₂, hr0', hn2, hg2, hu2⟩ := sbScratch_faceRot r d hK hI hfs hon h₁ h₂ h₁₂ 1 (by omega)
  have hc1 : g₁.node = (r.sbF₁ d).2.2 := hn1
  have hc2 : g₂.node = (r.sbF₂ d).2.2 := hn2
  have hne : g₁.node ≠ g₂.node := by rw [hc1, hc2]; exact h₁₂
  obtain ⟨more₀, hm₀⟩ := (Record.sb_extends hI d).program
  have hv0 : ∀ j, nodeValue K r₀ j = nodeValue K r j := by
    intro j
    show nodeValue K { r with program := (r.sb d).program, faces := _, forms := _ } j = _
    simp only [nodeValue]
    rw [hm₀, valuesFrom_append K hK r.program more₀ hI.backward [] r.exprs hI.exprsBelow]
  have hp0 : r₀.program = ws := rfl
  have he0 : r₀.exprs = r.exprs := rfl
  -- step 1: the first content rotated
  obtain ⟨fm₁, hrA, hnA, htA, hfA, -, -, heA, -, ⟨mA, -, hpA⟩, -, -, -, hgeA⟩ :=
    Record.rotItems_spec hK hdim PL ops M 0 its₁ r₀ g₁ hr0 (by rw [hp0]; exact hin₁) hw₁
      (by rw [hp0, hv0, hc1]; exact H₁)
  obtain ⟨hrA', huA'⟩ := rotItems_keep hK hdim PL ops M (show (0 : ℕ) ≠ 1 by omega) g₂ its₁ r₀ g₁ hr0 hr0' hu2 hne
    (by rw [hp0]; exact hin₁) hw₁ (by rw [hp0, hv0, hc1]; exact H₁)
  obtain ⟨fm₁', hrA'', hfA', -⟩ := rotItems_forms hK hdim PL ops M 0 its₁ r₀ g₁ hr0 hu1 (by rw [hp0]; exact hin₁) hw₁
    (by rw [hp0, hv0, hc1]; exact H₁)
  set r₁ := Record.rotItems ops 0 its₁ r₀
  have eA : fm₁' = fm₁ := FaceRot.unique hrA'' hrA
  subst eA
  have huA : ∀ x ∈ r₁.forms, x.node = fm₁'.node → x = fm₁' := by
    rw [hfA']; refine uniq_map_replace hu1 ?_
    rcases hgeA with h | h
    · exact .inl h
    · exact .inr fun y hy => by
        have := hr0.nodes y hy
        have e0 : (r.sbScratch d).exprs.length = r₀.exprs.length := rfl
        omega
  have hlen0 : g₂.node < r₀.exprs.length := hr0'.nodes g₂ hr0'.mem
  have hp1 : r₁.program = ws ++ mA := by rw [hpA, hp0]
  have hn1lt : fm₁'.node < r₁.exprs.length := hrA.nodes fm₁' hrA.mem
  have hne1 : g₂.node ≠ fm₁'.node := by
    rcases hgeA with h | h
    · rw [h]; exact hne.symm
    · omega
  have a₁ : NVal.AgreeL (nodeValue K r₁ fm₁'.node) (NVal.rotateOut (itemsWord ws its₁).length V₁) := by
    refine ⟨?_, fun o ho => ?_⟩
    · rw [htA, hp0, hv0, hc1]
    · rw [hfA o [] (by rw [htA] at ho; rw [ho]; exact rotateOut_tgt_length _ _), hp0, hv0, hc1]
  -- step 2: the second content rotated
  have hv12 : nodeValue K r₁ g₂.node = V₂ := by rw [heA _ hlen0, hv0, hc2]
  obtain ⟨fm₂, hrB, hnB, htB, hfB, -, -, heB, -, ⟨mB, -, hpB⟩, -, -, -, hgeB⟩ :=
    Record.rotItems_spec hK hdim PL ops M 1 its₂ r₁ g₂ hrA' (by rw [hp1]; exact fun it h => (hin₂ it h).append _) hw₂
      (by rw [hp1, hv12, itemsWord_grow hin₂]; exact H₂)
  obtain ⟨hrB', huB'⟩ := rotItems_keep hK hdim PL ops M (show (1 : ℕ) ≠ 0 by omega) fm₁' its₂ r₁ g₂ hrA' hrA huA hne1
    (by rw [hp1]; exact fun it h => (hin₂ it h).append _) hw₂ (by rw [hp1, hv12, itemsWord_grow hin₂]; exact H₂)
  obtain ⟨fm₂', hrB'', hfB', -⟩ := rotItems_forms hK hdim PL ops M 1 its₂ r₁ g₂ hrA' huA'
    (by rw [hp1]; exact fun it h => (hin₂ it h).append _) hw₂ (by rw [hp1, hv12, itemsWord_grow hin₂]; exact H₂)
  set r₂ := Record.rotItems ops 1 its₂ r₁
  have eB : fm₂' = fm₂ := FaceRot.unique hrB'' hrB
  subst eB
  have huB : ∀ x ∈ r₂.forms, x.node = fm₂'.node → x = fm₂' := by
    rw [hfB']; refine uniq_map_replace huA' ?_
    rcases hgeB with h | h
    · exact .inl h
    · exact .inr fun y hy => by have := hrA'.nodes y hy; omega
  have hp2 : r₂.program = ws ++ (mA ++ mB) := by rw [hpB, hp1, List.append_assoc]
  have a₂ : NVal.AgreeL (nodeValue K r₂ fm₂'.node) (NVal.rotateOut (itemsWord ws its₂).length V₂) := by
    refine ⟨?_, fun o ho => ?_⟩
    · rw [htB, hp1, itemsWord_grow hin₂, hv12]
    · rw [hfB o [] (by rw [htB] at ho; rw [ho]; exact rotateOut_tgt_length _ _), hp1, itemsWord_grow hin₂, hv12]
  have hv21 : nodeValue K r₂ fm₁'.node = nodeValue K r₁ fm₁'.node := heB _ hn1lt
  have hne2 : fm₁'.node ≠ fm₂'.node := by
    rcases hgeB with h | h
    · rw [h]; exact hne1.symm
    · omega
  -- step 3: the first content wrapped
  have hpL₂ : ∀ p, (r.sbParts d).sLL.1 = some p → p < r₂.program.length := fun p hp => by
    rw [hp2]; have := hpL p hp; simp; omega
  have gw : ∀ (l : List ℕ), (∀ q ∈ l, q < ws.length) →
      ∀ (more : WordProgram) (o : Option ℕ), (∀ p, o = some p → p < ws.length) →
      (∀ p, o = some p → ws.word p = l.flatMap ws.word) →
      (∀ p, o = some p → (ws ++ more).word p = l.flatMap (ws ++ more).word) ∧
      (∀ q ∈ l, q < (ws ++ more).length) := by
    intro l hl more o ho hw
    refine ⟨fun p hp => ?_, fun q hq => by have := hl q hq; simp; omega⟩
    rw [WordProgram.word_append _ _ (ho p hp), hw p hp]
    exact List.flatMap_congr fun q hq => (WordProgram.word_append _ _ (hl q hq)).symm
  obtain ⟨gw₁, gl₁⟩ := gw _ hlL (mA ++ mB) _ hpL hwL
  rw [← hp2] at gw₁ gl₁
  obtain ⟨fm₃, hrC, hnC, aC, heC, ⟨mC, hpC⟩, hgeC, hrC', huC', huC, hsubC⟩ := sbWrapF_spec hK hdim PL ops M
    (show (0 : ℕ) ≠ 1 by omega) _ (r.sbParts d).sLL.1 hrB' hrB huB hne2 huB' hpL₂ gw₁ gl₁
  set r₃ := Record.sbWrapF ops 0 (r.sbLeftPieces d)
    (r.sbParts d).sLL.1 r₂
  have hp3 : r₃.program = ws ++ (mA ++ mB ++ mC) := by rw [hpC, hp2]; simp
  have hn2lt : fm₂'.node < r₂.exprs.length := hrB.nodes fm₂' hrB.mem
  have hn1lt₂ : fm₁'.node < r₂.exprs.length := hrB'.nodes fm₁' hrB'.mem
  have a₃ : NVal.AgreeL (nodeValue K r₃ fm₃.node)
      (wrapVal ((r.sbParts d).sLL.1.map ws.word) (NVal.rotateOut (itemsWord ws its₁).length V₁)) := by
    refine aC.trans ?_
    rw [hp2, optMap_word_grow hpL, hv21]
    exact a₁.wrapVal _
  have hv32 : nodeValue K r₃ fm₂'.node = nodeValue K r₂ fm₂'.node := heC _ hn2lt
  have hne3 : fm₂'.node ≠ fm₃.node := by
    rcases hgeC with h | h
    · rw [h]; exact hne2.symm
    · omega
  -- step 4: the second content wrapped
  have hpI₃ : ∀ p, (r.sbParts d).sI.1 = some p → p < r₃.program.length := fun p hp => by
    rw [hp3]; have := hpI p hp; simp; omega
  obtain ⟨gw₂, gl₂⟩ := gw _ hlI (mA ++ mB ++ mC) _ hpI hwI
  rw [← hp3] at gw₂ gl₂
  obtain ⟨fm₄, hrD, hnD, aD, heD, ⟨mD, hpD⟩, hgeD, hrD', huD', huD, hsubD⟩ := sbWrapF_spec hK hdim PL ops M
    (show (1 : ℕ) ≠ 0 by omega) _ (r.sbParts d).sI.1 hrC' hrC huC hne3 huC' hpI₃ gw₂ gl₂
  set r₄ := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃
  have hp4 : r₄.program = ws ++ (mA ++ mB ++ mC ++ mD) := by rw [hpD, hp3]; simp
  have hn3lt : fm₃.node < r₃.exprs.length := hrC.nodes fm₃ hrC.mem
  have a₄ : NVal.AgreeL (nodeValue K r₄ fm₄.node)
      (wrapVal ((r.sbParts d).sI.1.map ws.word) (NVal.rotateOut (itemsWord ws its₂).length V₂)) := by
    refine aD.trans ?_
    rw [hp3, optMap_word_grow hpI, hv32]
    exact a₂.wrapVal _
  have hv43 : nodeValue K r₄ fm₃.node = nodeValue K r₃ fm₃.node := heD _ hn3lt
  have hne4 : fm₄.node ≠ fm₃.node := by
    rcases hgeD with h | h
    · rw [h]; exact hne3
    · omega
  -- step 5: the juxtaposition
  obtain ⟨hrE, hnE, hvE, heE, ⟨mE, hpE⟩⟩ := sbJuxt_spec hK hdim ops hrD hrD' hne4 hbl
  set r₄' := r₄.sbJuxt ops 1 0
  set r₅ := r₄'.dropFace 0
  set fm₅ : BVForm := ⟨r₄.exprs.length + 4, ops.gatherR fm₄.right fm₄.left fm₃.right fm₃.left,
    ops.gatherL fm₄.right fm₄.left fm₃.right fm₃.left, r₄.exprs.length + 3⟩
  have hp5 : r₅.program = ws ++ (mA ++ mB ++ mC ++ mD ++ mE) := by
    show r₄'.program = _; rw [hpE, hp4]; simp
  have hv5 : ∀ j, nodeValue K r₅ j = nodeValue K r₄' j := nodeValue_eq_of K rfl rfl
  set T := (wrapVal ((r.sbParts d).sI.1.map ws.word) (NVal.rotateOut (itemsWord ws its₂).length V₂)).tensor
    (wrapVal ((r.sbParts d).sLL.1.map ws.word) (NVal.rotateOut (itemsWord ws its₁).length V₁))
  have a₅ : NVal.AgreeL (nodeValue K r₅ fm₅.node) T := by
    show NVal.AgreeL (nodeValue K r₅ (r₄.exprs.length + 4)) T
    rw [hv5, hvE, hv43]
    exact a₄.tensor a₃
  -- step 6: the rotation to the reading
  have hpre₆ : ∃ R, (nodeValue K r₅ fm₅.node).tgt = itemsWord r₅.program its₆ ++ R := by
    rw [a₅.1, hp5, itemsWord_grow hin₆]; exact H₆
  have hfm₅ : FaceRot K Kt letters (kbank K) r₅ 0 fm₅ := hrE.dropFace_zero
  obtain ⟨fm₆, hrF, hnF, htF, hfF, -, -, heF, -, ⟨mF, -, hpF⟩, -, -, -, hgeF⟩ :=
    Record.rotItems_spec hK hdim PL ops M 0 its₆ r₅ fm₅ hfm₅ (by rw [hp5]; exact fun it h => (hin₆ it h).append _)
      hw₆ hpre₆
  set r₆ := Record.rotItems ops 0 its₆ r₅
  have hp6 : r₆.program = ws ++ (mA ++ mB ++ mC ++ mD ++ mE ++ mF) := by rw [hpF, hp5]; simp
  have a₆ : NVal.AgreeL (nodeValue K r₆ fm₆.node) (NVal.rotateOut (itemsWord ws its₆).length T) := by
    refine ⟨?_, fun o ho => ?_⟩
    · rw [htF, hp5, itemsWord_grow hin₆]; exact (a₅.rotateOut _).1
    · rw [hfF o [] (by rw [htF] at ho; rw [ho]; exact rotateOut_tgt_length _ _), hp5, itemsWord_grow hin₆]
      refine (a₅.rotateOut _).2 o ?_
      rw [htF] at ho; rw [ho, hp5, itemsWord_grow hin₆]
  -- step 7: the closings
  obtain ⟨fm₇, hrG, hnG, hvG, heG, ⟨mG, hpG⟩, hgeG⟩ := sbCloses_spec hK hdim PL ws 0 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) r₆ fm₆ hrF ⟨_, hp6⟩ hst (by rw [a₆.1]; exact H₇)
  have L0 : r₀.exprs.length = r.exprs.length := by rw [he0]
  have L1 : r₀.exprs.length ≤ r₁.exprs.length := by
    obtain ⟨n, e, -⟩ := (Record.grows_rotItems ops 0 its₁ r₀).2; rw [e]; simp
  have L2 : r₁.exprs.length ≤ r₂.exprs.length := by
    obtain ⟨n, e, -⟩ := (Record.grows_rotItems ops 1 its₂ r₁).2; rw [e]; simp
  have L3 : r₂.exprs.length ≤ r₃.exprs.length := by
    obtain ⟨n, e, -⟩ := (Record.grows_sbWrapF ops 0 _ (r.sbParts d).sLL.1 r₂).2; rw [e]; simp
  have L4 : r₃.exprs.length ≤ r₄.exprs.length := by
    obtain ⟨n, e, -⟩ := (Record.grows_sbWrapF ops 1 _ (r.sbParts d).sI.1 r₃).2; rw [e]; simp
  have L5 : r₄.exprs.length ≤ r₅.exprs.length := by
    obtain ⟨n, e, -⟩ := (Record.grows_sbJuxt ops r₄ 1 0).2; show r₄.exprs.length ≤ r₄'.exprs.length; rw [e]; simp
  have L6 : r₅.exprs.length ≤ r₆.exprs.length := by
    obtain ⟨n, e, -⟩ := (Record.grows_rotItems ops 0 its₆ r₅).2; rw [e]; simp
  have hpipe : r.sbPipe d ops = Record.sbCloses ws 0 (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d) r₆ := rfl
  rw [hpipe]
  -- the earlier nodes
  have hlt : ∀ i < r.exprs.length, nodeValue K (Record.sbCloses ws 0 (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d) r₆) i = nodeValue K r i := by
    intro i hi
    rw [heG i (by omega), heF i (by omega), hv5, heE i (by omega), heD i (by omega), heC i (by omega), heB i (by omega),
      heA i (by omega), hv0]
  refine ⟨fm₇, hrG, hnG, ?_, hlt, ⟨mA ++ mB ++ mC ++ mD ++ mE ++ mF ++ mG, by rw [hpG, hp6]; simp⟩, ?_⟩
  · rw [hvG]; exact NVal.AgreeL.sbCloseVal _ _ _ _ a₆ (by rw [a₆.1]; exact H₇)
  · have h5 : r.exprs.length ≤ fm₅.node := by show r.exprs.length ≤ r₄.exprs.length + 4; omega
    have h6 : r.exprs.length ≤ fm₆.node := by rcases hgeF with h | h <;> omega
    rcases hgeG with h | h <;> omega

end SymPlGH.Paper.Section14Record
