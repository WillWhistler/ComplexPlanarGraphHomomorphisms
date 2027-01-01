module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsJuxt

/-!
# The closings of the merged content with its form (proof of Lemma 14.23, `Boxes`, closing)

A closing of the content of a face at a letter, against the string of a node of the program or of its dual (written
to the program), with the stored form (`Record.sbClose`): the new content keeps the invariants of a rotated face with
a form found for it, its value is the old content closed, and the earlier nodes keep their values (`sbClose_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The string a closing reads: of the node, or of its dual. -/
def closeWord (ws : WordProgram) (p : ℕ) (dual : Bool) : Word :=
  if dual then WordNode.dualWord (ws.word p) else ws.word p

theorem closeWord_length (ws : WordProgram) (p : ℕ) (dual : Bool) :
    (closeWord ws p dual).length = (ws.word p).length := by
  unfold closeWord; split <;> simp [WordNode.dualWord]

/-- **A node appended to the program keeps the invariants of a rotated face.** -/
theorem FaceRot.pushWord (hK : K.DetachedLocal) {s : Record} {fi : ℕ} {fm : BVForm}
    (hr : FaceRot K Kt letters bank s fi fm) (n : WordNode ℕ ℕ) (hB : Backward (s.program ++ [n]))
    (hon : MagicBlocks.OnWord letters ((s.program ++ [n]).word s.program.length)) :
    FaceRot K Kt letters bank (s.pushWord n) fi fm := by
  have hv := nodeValue_pushWord (K := K) hK hr.backward hr.below n
  refine ⟨hB, fun e he => ENode.nodesBelow_mono (by simp [Record.pushWord]) e (hr.below e he), fun q hq => ?_,
    hr.face, hr.form, hr.mem, hr.nodes, hr.sound.pushWord hK hr.backward hr.below n, hr.right, hr.left, ?_⟩
  · simp only [Record.pushWord, List.length_append, List.length_singleton] at hq ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
    · rw [WordProgram.word_append _ _ hq]; exact hr.on q hq
    · exact hon
  · rw [hv, hv]; exact hr.mapTgt

/-- **A closing of the content of a face with its form** (proof of Lemma 14.23, `Boxes`, closing). -/
theorem sbClose_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) {s : Record}
    {fi : ℕ} {fm : BVForm} (hr : FaceRot K Kt letters bank s fi fm) {pos p : ℕ} (dual : Bool)
    (hp : p < s.program.length) {Y₁ Y₂ : Word} (hpos : Y₁.length = pos)
    (hv : (nodeValue K s fm.node).tgt =
      Y₁ ++ ((closeWord s.program p dual ++ WordNode.dualWord (closeWord s.program p dual)) ++ Y₂)) :
    ∃ fm', FaceRot K Kt letters bank (s.sbClose fi pos p dual) fi fm' ∧
      fm'.node = (s.sbClose fi pos p dual).contentOf fi ∧
      nodeValue K (s.sbClose fi pos p dual) fm'.node =
        NVal.closeOut K.A.dim pos (s.program.word p).length (nodeValue K s fm.node) ∧
      (nodeValue K (s.sbClose fi pos p dual) fm'.node).tgt = Y₁ ++ Y₂ ∧
      (∀ i < s.exprs.length, nodeValue K (s.sbClose fi pos p dual) i = nodeValue K s i) ∧
      (∃ more : WordProgram, (s.sbClose fi pos p dual).program = s.program ++ more) ∧
      s.exprs.length ≤ fm'.node := by
  -- the record with the dual written
  set s₀ : Record := if dual then s.pushWord (WordNode.dual p) else s with hs₀
  set p₀ := if dual then s.program.length else p with hp₀
  have h₀ : FaceRot K Kt letters bank s₀ fi fm ∧ s₀.program.word p₀ = closeWord s.program p dual ∧
      (∀ i, nodeValue K s₀ i = nodeValue K s i) ∧ s₀.exprs = s.exprs ∧ s₀.forms = s.forms ∧ s₀.faces = s.faces ∧
      (∃ more : WordProgram, s₀.program = s.program ++ more) := by
    cases dual
    · exact ⟨hr, rfl, fun _ => rfl, rfl, rfl, rfl, ⟨[], by simp [s₀]⟩⟩
    · refine ⟨hr.pushWord hK (WordNode.dual p) (backward_snoc_dual hr.backward hp) ?_, ?_,
        nodeValue_pushWord hK hr.backward hr.below (WordNode.dual p), rfl, rfl, rfl, ⟨[WordNode.dual p], rfl⟩⟩
      · rw [word_snoc]; exact MapClosure.onWord_dual (hr.on p hp)
      · show (s.program ++ [WordNode.dual p]).word s.program.length = _
        rw [word_snoc]; rfl
  obtain ⟨hr₀, hw₀, hv₀, he₀, hfo₀, hfa₀, ⟨more₀, hm₀⟩⟩ := h₀
  have hsc : s.sbClose fi pos p dual = ((s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
      (s₀.exprs.length + 1)).setForm fm.node ⟨s₀.exprs.length + 1, fm.right, fm.left, s₀.exprs.length⟩ := by
    unfold Record.sbClose
    simp only
    rw [show (if dual then { s with program := s.program ++ [WordNode.dual p] } else s) = s₀ by
      cases dual <;> rfl, hr₀.form]
  have hnode : fm.node = s.contentOf fi := by have := List.find?_some hr.form; simpa using this
  have hp₀l : p₀ < s₀.program.length := by
    cases dual
    · exact hp
    · show s.program.length < (s.program ++ [WordNode.dual p]).length; simp
  obtain ⟨hcs, hsnd, hvn, hvm, htn, htm, -⟩ := formSound_closeStep hdim PL (k := pos) (p := p₀) hr₀.sound hpos
    (hr₀.on p₀ hp₀l) (by rw [hw₀, hv₀]; exact hv) hr₀.mapTgt
  rw [closeStep_eq] at hcs hsnd hvn hvm htn htm
  simp only at hcs hsnd hvn hvm htn htm
  set s₁ := s₀.pushExprs (closeNodes fm pos p₀)
  have hcl : closeNodes fm pos p₀ = [.close fm.map pos p₀, .close fm.node pos p₀] := rfl
  set s' := ((s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (s₀.exprs.length + 1)).setForm
      fm.node ⟨s₀.exprs.length + 1, fm.right, fm.left, s₀.exprs.length⟩
  have hv' : ∀ i, nodeValue K s' i = nodeValue K s₁ i := fun i => nodeValue_eq_of K rfl rfl i
  have hl₁ : s₁.exprs = s.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := by
    rw [Record.pushExprs_exprs, he₀]; rfl
  have hprog₁ : s₁.program = s₀.program := Record.pushExprs_program _ _
  set fm' : BVForm := ⟨s₀.exprs.length + 1, fm.right, fm.left, s₀.exprs.length⟩
  have hfm' : fm' = closeForm s₀ fm := rfl
  rw [hsc]
  have hforms' : s'.forms = s.forms.map fun h => if h.node = fm.node then fm' else h := by
    show (s₁.forms).map _ = _; rw [Record.pushExprs_forms, hfo₀]
  have hcont : s'.contentOf fi = s₀.exprs.length + 1 := by
    show ((s₁.setContent fi _)).contentOf fi = _
    exact Record.contentOf_setContent _ (by rw [Record.pushExprs_faces, hfa₀]; exact hr.face) _
  have hmem : fm' ∈ s'.forms := by rw [hforms']; exact List.mem_map.mpr ⟨fm, hr.mem, by simp⟩
  have huniq : ∀ x ∈ s'.forms, x.node = fm'.node → x = fm' := by
    intro x hx hxn
    rw [hforms'] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    split at hxn
    · simp_all
    · have := hr.nodes y hy
      have e : fm'.node = s.exprs.length + 1 := by simp [fm', he₀]
      omega
  have hs₁len : s₁.exprs.length = s.exprs.length + 2 := by rw [hl₁]; simp
  refine ⟨fm', ⟨?_, ?_, ?_, ?_, ?_, hmem, ?_, ?_, hr.right, hr.left, ?_⟩, hcont.symm, ?_, ?_, fun i hi => ?_,
    ⟨more₀, by show s₁.program = _; rw [hprog₁, hm₀]⟩, by simp [fm', he₀]⟩
  · show Backward s₁.program; rw [hprog₁]; exact hr₀.backward
  · intro e he
    show e.NodesBelow s₁.program.length
    have he' : e ∈ s.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := by rw [← hl₁]; exact he
    rw [hprog₁]
    rcases List.mem_append.mp he' with he' | he'
    · exact hr₀.below e (by rw [he₀]; exact he')
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl <;> exact hp₀l
  · intro q hq
    change q < s₁.program.length at hq
    show MagicBlocks.OnWord letters (s₁.program.word q)
    rw [hprog₁] at hq ⊢; exact hr₀.on q hq
  · show fi < ((s₁.setContent fi _)).faces.length
    simp only [Record.setContent, List.length_modify]
    rw [Record.pushExprs_faces, hfa₀]; exact hr.face
  · unfold Record.formOfNode; rw [hcont]
    exact find?_eq_some_of_unique hmem (by simp [fm']) fun x hx hp => huniq x hx (by simpa [fm'] using hp)
  · intro x hx
    rw [hforms'] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    show _ < s₁.exprs.length
    rw [hs₁len]
    have := hr.nodes y hy
    split
    · show s₀.exprs.length + 1 < _; rw [he₀]; omega
    · omega
  · exact hsnd.of_eq rfl rfl
  · show (nodeValue K s' fm'.map).tgt = (nodeValue K s' fm'.node).tgt
    rw [hv', hv']; exact htm
  · rw [hv']; exact hvn.trans (by rw [hv₀, hw₀, closeWord_length])
  · rw [hv']; exact htn
  · rw [hv', show s₁ = s₁ from rfl, nodeValue_pushExprs_lt K s₀ _ (by rw [he₀]; exact hi), hv₀]

/-- **The closings fit the string of the content**: at its turn each removed crossing finds, at the letters of the
items before its key, the string it closes against followed by its dual. -/
def SbClosesFit (ws : WordProgram) : List (ℕ × ℕ × Bool) → List RItem → Word → Prop
  | [], _, _ => True
  | (key, p, inv) :: rest, its, W => ∃ Y₁ Y₂ : Word,
      Y₁.length = sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key)) ∧
      W = Y₁ ++ ((closeWord ws p (!inv) ++ WordNode.dualWord (closeWord ws p (!inv))) ++ Y₂) ∧
      SbClosesFit ws rest (its.filter fun it => decide (it.key ≠ key)) (Y₁ ++ Y₂)

/-- **A vector closed by the removed crossings**, at the letters of the items before their keys. -/
def sbCloseVal (dim : ℕ → ℕ) (ws : WordProgram) : List (ℕ × ℕ × Bool) → List RItem → NVal → NVal
  | [], _, x => x
  | (key, p, _) :: rest, its, x => sbCloseVal dim ws rest (its.filter fun it => decide (it.key ≠ key))
      (NVal.closeOut dim (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))) (ws.word p).length x)

theorem closeWord_append (ws more : WordProgram) {p : ℕ} (hp : p < ws.length) (dual : Bool) :
    closeWord (ws ++ more) p dual = closeWord ws p dual := by
  unfold closeWord; rw [WordProgram.word_append _ _ hp]

/-- **The closings of the removed crossings with the form** (proof of Lemma 14.23, `Boxes`, closing). -/
theorem sbCloses_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (ws : WordProgram)
    (fi : ℕ) : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (s : Record) (fm : BVForm),
      FaceRot K Kt letters bank s fi fm → (∃ more, s.program = ws ++ more) → (∀ x ∈ l, x.2.1 < ws.length) →
      SbClosesFit ws l its (nodeValue K s fm.node).tgt →
      ∃ fm', FaceRot K Kt letters bank (Record.sbCloses ws fi l its s) fi fm' ∧
        fm'.node = (Record.sbCloses ws fi l its s).contentOf fi ∧
        nodeValue K (Record.sbCloses ws fi l its s) fm'.node = sbCloseVal K.A.dim ws l its (nodeValue K s fm.node) ∧
        (∀ i < s.exprs.length, nodeValue K (Record.sbCloses ws fi l its s) i = nodeValue K s i) ∧
        (∃ more : WordProgram, (Record.sbCloses ws fi l its s).program = s.program ++ more) ∧
        (fm'.node = fm.node ∨ s.exprs.length ≤ fm'.node)
  | [], _, s, fm, hr, _, _, _ => by
    have hnode : fm.node = s.contentOf fi := by have := List.find?_some hr.form; simpa using this
    exact ⟨fm, hr, hnode, rfl, fun _ _ => rfl, ⟨[], by simp [Record.sbCloses]⟩, .inl rfl⟩
  | (key, p, inv) :: rest, its, s, fm, hr, ⟨more, hm⟩, hl, ⟨Y₁, Y₂, hY₁, hW, hfit⟩ => by
    have hp : p < ws.length := hl _ List.mem_cons_self
    have hps : p < s.program.length := by rw [hm]; simp; omega
    have hcw : closeWord s.program p (!inv) = closeWord ws p (!inv) := by rw [hm]; exact closeWord_append _ _ hp _
    obtain ⟨fm₁, hr₁, hn₁, hv₁, ht₁, he₁, ⟨more₁, hm₁⟩, hge₁⟩ := sbClose_spec hK hdim PL hr (!inv) hps hY₁
      (by rw [hW, hcw])
    have hw : s.program.word p = ws.word p := by rw [hm]; exact WordProgram.word_append _ _ hp
    obtain ⟨fm', hr', hn', hv', he', ⟨more', hm'⟩, hge'⟩ := sbCloses_spec hK hdim PL ws fi rest
      (its.filter fun it => decide (it.key ≠ key)) _ fm₁ hr₁ ⟨more ++ more₁, by rw [hm₁, hm, List.append_assoc]⟩
      (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by rw [ht₁]; exact hfit)
    refine ⟨fm', hr', hn', ?_, fun i hi => ?_, ⟨more₁ ++ more', by
      show (Record.sbCloses ws fi rest _ (s.sbClose fi _ p (!inv))).program = _
      rw [hm', hm₁, List.append_assoc]⟩, .inr ?_⟩
    · show nodeValue K (Record.sbCloses ws fi rest _ (s.sbClose fi _ p (!inv))) fm'.node = _
      rw [hv', hv₁, hw]; rfl
    · show nodeValue K (Record.sbCloses ws fi rest _ (s.sbClose fi _ p (!inv))) i = _
      have := hr₁.nodes fm₁ hr₁.mem
      rw [he' i (by omega), he₁ i hi]
    · have := hr₁.nodes fm₁ hr₁.mem
      rcases hge' with h | h
      · rw [h]; exact hge₁
      · omega

end SymPlGH.Paper.Section14Record
