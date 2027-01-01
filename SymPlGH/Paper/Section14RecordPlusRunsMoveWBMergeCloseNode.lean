module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRootExpansion

/-!
# The node of the bend of the closing of the merge (Theorem 14.10, `The diagram`)

The closing of the merged content pairs the far side `S` of the crossing of `P` with its near side: the bend reads the
node of the crossing itself for the passage, and for the inverse passage a new node of the program, the dual of the
node of the crossing, appended after the old nodes (`Record.mgClose`). `CloseNode ws n inv p p₀` states this of the
node `p₀` of the bend. `Record.nodeTagged_mgContent_close` is the expansion of the content of the merged face
(`Record.nodeTagged_mgContent_form`) with the node of the bend of its closing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The node of a bend closing a crossing of node `p`**: `p` itself for the passage, a dual of `p` appended after
the first `n` nodes of the program `ws` for the inverse passage. -/
def CloseNode (ws : WordProgram) (n : ℕ) (inv : Bool) (p p₀ : ℕ) : Prop :=
  (inv = false ∧ p₀ = p) ∨ (inv = true ∧ n ≤ p₀ ∧ ws[p₀]? = some (.dual p))

theorem CloseNode.extend {r R : Record} {n : ℕ} {inv : Bool} {p p₀ : ℕ} (h : CloseNode r.program n inv p p₀)
    (hR : r.Extends R) : CloseNode R.program n inv p p₀ := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · obtain ⟨more, hm⟩ := hR.program
    refine .inr ⟨h1, h2, ?_⟩
    rw [hm, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h3).1]; exact h3

/-- **The node of a closing**: the program after it, and the node it writes. -/
theorem Record.mgClose_node (s : Record) {fi : ℕ} (hfi : fi < s.faces.length) {fm : BVForm}
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (pos p : ℕ) (inv : Bool) :
    (s.mgClose fi pos p inv).program = s.program ++ (if inv then [.dual p] else []) ∧
    (s.mgClose fi pos p inv).exprs[(s.mgClose fi pos p inv).contentOf fi]? =
      some (.close (s.contentOf fi) pos (if inv then s.program.length else p)) := by
  obtain ⟨-, hn⟩ := Record.hasForm_of_formOfNode hfo
  set more : WordProgram := if inv then [.dual p] else [] with hmore
  set p₀ := if inv then s.program.length else p with hp₀
  set s₀ : Record := { s with program := s.program ++ more } with hs₀
  have hr₀ : (if inv then ({ s with program := s.program ++ [.dual p] } : Record) else s) = s₀ := by
    cases inv <;> simp [hs₀, hmore]
  have hfo₀ : s₀.formOfNode (s₀.contentOf fi) = some fm := hfo
  have e : s.mgClose fi pos p inv = ((s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
      (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ := by
    unfold Record.mgClose
    simp only
    rw [hr₀, hfo₀]
  rw [e]
  have hex : (s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).exprs =
      s.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := Record.pushExprs_exprs s₀ _
  obtain ⟨-, -, -, hfa, hpr, -⟩ := pushExprs_fields_m2r s₀ [.close fm.map pos p₀, .close fm.node pos p₀]
  refine ⟨?_, ?_⟩
  · simp only [Record.setForm, Record.setContent]; rw [hpr]
  · have hct : ((((s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
        (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩).contentOf fi) =
        s.exprs.length + 1 := by
      simp only [Record.setForm, Record.setContent, Record.contentOf]; rw [hfa]
      exact Record.contentOf_modify_self_mg _ hfi _
    rw [hct]
    simp only [Record.setForm, Record.setContent]; rw [hex, hn]; simp

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {letters : List ℕ}

/-- **A closing step on the expansions** (`closeO`), with the node of its bend. -/
theorem plusAt_closeO_node {R : Record} (hT : R.WellTyped K) {S : List RItem} {c c' pos : ℕ} {P₀ : ℕ → Prop}
    (hcase : (S = [] ∧ c' = c) ∨
      (S ≠ [] ∧ c < c' ∧ ∃ p₀, p₀ < R.program.length ∧ R.exprs[c']? = some (.close c pos p₀) ∧ P₀ p₀))
    {x : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R c = some x) {t : List Item}
    (hl : R.exprLegs K c = some ([], t)) :
    ∃ o t', CloseItems Cat R.program pos t o t' ∧ (o = none ↔ S = []) ∧ R.exprLegs K c' = some ([], t') ∧
      Record.plusAt Cat (Cat.legTag R.program) K R c' = some (Cat.closeO R.program o x) ∧
      ∀ y, o = some y → ∃ p₀, y.2.1 = (Cat.flatAddr R.program p₀, true) ∧ P₀ p₀ := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hne, hlt, p₀, hp₀, he, hP⟩
  · exact ⟨none, t, rfl, by simp, hl, hx, fun y hy => absurd hy (by simp)⟩
  · obtain ⟨c₁, c₂, d₁, d₂, hs, hd, hw, hl', hp⟩ := plusAt_close Cat K hT he hlt hx hl
    exact ⟨some (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀, true), Cat.ports R.program d₂), c₁ ++ d₂,
      ⟨p₀, c₁, c₂, d₁, d₂, hp₀, hs, hd, hw, rfl, rfl, rfl, rfl⟩, by simp [hne], hl', hp,
      fun y hy => by cases hy; exact ⟨p₀, rfl, hP⟩⟩

variable {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The expansion of the content of the merged face, with the node of the bend of its closing** (see the head of
the file). -/
theorem Record.nodeTagged_mgContent_close (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hcov : r.Covered Cat K)
    (hsh : MergeContentShape r i vis) {R : Record} (hR : (r.mgContent i vis ops).Extends R) (hT : R.WellTyped K) :
    ∃ (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
      (o₃ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (tB tD t₁ t₂ t₄ t₅ : List Item),
      R.exprLegs K (r.contentOf (r.faceIdx (r.graph.mgKz i))) = some ([], tB) ∧
      R.exprLegs K (r.contentOf (r.faceIdx i)) = some ([], tD) ∧
      RotItems Cat R.program (itemsString r.program ((r.mgU i ++ r.mgS i vis).map r.itemPair)).length tB o₁ t₁ ∧
      (o₁ = none ↔ r.mgU i ++ r.mgS i vis = []) ∧
      RotItems Cat R.program (itemsString r.program ((r.mgDiskPre i vis).map r.itemPair)).length tD o₂ t₂ ∧
      (o₂ = none ↔ r.mgDiskPre i vis = []) ∧
      CloseItems Cat R.program (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length (t₁ ++ t₂)
        o₃ t₄ ∧
      (o₃ = none ↔ r.mgS i vis = []) ∧
      RotItems Cat R.program (itemsString r.program ((r.mgV i vis).map r.itemPair)).length t₄ o₅ t₅ ∧
      (o₅ = none ↔ r.mgV i vis = []) ∧
      R.exprLegs K ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) = some ([], t₅) ∧
      Record.nodeTagged Cat K R ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) =
        Cat.rotO R.program o₅ (Cat.closeO R.program o₃
          (.tensor (Cat.rotO R.program o₁ (Record.nodeTagged Cat K R (r.contentOf (r.faceIdx (r.graph.mgKz i)))))
            (Cat.rotO R.program o₂ (Record.nodeTagged Cat K R (r.contentOf (r.faceIdx i)))))) ∧
      (r.mgContent i vis ops).HasForm ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) ∧
      (r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)) < (r.mgContent i vis ops).exprs.length ∧
      Record.plusAt Cat (Cat.legTag R.program) K R ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) =
        some (Record.nodeTagged Cat K R ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)))) ∧
      r.Extends (r.mgContent i vis ops) ∧
      ∀ t, o₃ = some t → ∃ it, r.mgS i vis = [it] ∧ ∃ p₀, t.2.1 = (Cat.flatAddr R.program p₀, true) ∧
        CloseNode R.program r.program.length (r.itemInv it) it.node p₀ ∧
        p₀ < (r.mgContent i vis ops).program.length := by
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  set U := r.mgU i with hU
  set S := r.mgS i vis with hSd
  set V := r.mgV i vis with hV
  set DP := r.mgDiskPre i vis with hDP
  set l₁ := (U ++ S).map r.itemPair with hl₁
  set l₂ := DP.map r.itemPair with hl₂
  set l₃ := V.map r.itemPair with hl₃
  set pos := (itemsString r.program ((V ++ U).map r.itemPair)).length with hpos
  have hBD : fB ≠ fD := hsh.fB_ne
  obtain ⟨fmB, hfrB⟩ := faceRot_of_stage hS hF hsh.fB_lt
  obtain ⟨fmD, hfrD⟩ := faceRot_of_stage hS hF hsh.fD_lt
  have hfoB := hfrB.form
  have hfoD := hfrD.form
  obtain ⟨hhB, hnB⟩ := Record.hasForm_of_formOfNode hfoB
  obtain ⟨hhD, hnD⟩ := Record.hasForm_of_formOfNode hfoD
  have hcB : r.contentOf fB < r.exprs.length := hnB ▸ hfrB.sound.1
  have hcD : r.contentOf fD < r.exprs.length := hnD ▸ hfrD.sound.1
  have hcont : ∀ j (hj : j < r.faces.length), r.contentOf j = (r.faces[j]'hj).2.2 := fun j hj => by
    simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hj]
  have hcBD : r.contentOf fB ≠ r.contentOf fD := by
    intro h
    apply hBD
    have hnd := hS.contentsFree.1
    rw [hcont fB hsh.fB_lt, hcont fD hsh.fD_lt] at h
    have h' : (r.faces.map fun f => f.2.2)[fB]'(by simpa using hsh.fB_lt) =
        (r.faces.map fun f => f.2.2)[fD]'(by simpa using hsh.fD_lt) := by simpa using h
    exact (List.Nodup.getElem_inj_iff hnd).mp h'
  -- the items of the two faces
  have hmemB : r.faces[fB]'hsh.fB_lt ∈ r.faces := List.getElem_mem _
  have hmemD : r.faces[fD]'hsh.fD_lt ∈ r.faces := List.getElem_mem _
  have hFB : r.faces[fB]'hsh.fB_lt = r.mgFB i := by
    simp only [Record.mgFB]; rw [List.getD_eq_getElem _ _ hsh.fB_lt]
  have hFD : r.faces[fD]'hsh.fD_lt = r.mgFD i := by
    simp only [Record.mgFD]; rw [List.getD_eq_getElem _ _ hsh.fD_lt]
  have hitB : ∀ it ∈ U ++ S ++ V, it.node < r.program.length := fun it hit =>
    allItems_node_lt_mg hS it (mem_allItems_of_reading_mg hmemB (by rw [hFB, Record.faceReading_mgFB r i vis]; exact hit))
  have hitD : ∀ it ∈ DP, it.node < r.program.length := fun it hit =>
    allItems_node_lt_mg hS it (mem_allItems_of_reading_mg hmemD (by
      rw [hFD, Record.reading_mgFD_split r i vis]; exact List.mem_append_left _ hit))
  have hl₂lt : ∀ x ∈ l₂, x.1 < r.program.length := fun x hx => by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx; exact hitD it hit
  have hl₃lt : ∀ x ∈ l₃, x.1 < r.program.length := fun x hx => by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact hitB it (List.mem_append_right _ hit)
  -- step 1
  obtain ⟨c₁, h1⟩ := Record.rotBy_out ops r hsh.fB_lt hfoB hcB l₁
  set r₁ := r.rotBy ops fB l₁ with hr₁
  have hD1 : r₁.contentOf fD = r.contentOf fD := h1.other fD (Ne.symm hBD)
  obtain ⟨fmD1, hfoD1, -⟩ := Record.formOfNode_of_hasForm (s := r₁) (c := r₁.contentOf fD)
    (by rw [hD1]; exact h1.forms _ (Ne.symm hcBD) hhD)
  have hcD1 : r₁.contentOf fD < r₁.exprs.length := by
    rw [hD1]; exact lt_of_lt_of_le hcD h1.ext.length_le
  -- step 2
  obtain ⟨c₂, h2⟩ := Record.rotBy_out ops r₁ (by rw [h1.facesLen]; exact hsh.fD_lt) hfoD1 hcD1 l₂
  set r₂ := r₁.rotBy ops fD l₂ with hr₂
  rw [hD1] at h2
  have hc1D : c₁ ≠ r.contentOf fD := by
    rcases h1.node with ⟨-, hc, -⟩ | ⟨-, -, hle, -⟩
    · rw [hc]; exact hcBD
    · omega
  have hc12 : c₁ ≠ c₂ := by
    rcases h2.node with ⟨-, hc, -⟩ | ⟨-, -, hle, -⟩
    · rw [hc]; exact hc1D
    · have := h1.lt; omega
  have hB2 : r₂.contentOf fB = c₁ := (h2.other fB hBD).trans h1.content
  have hD2 : r₂.contentOf fD = c₂ := h2.content
  obtain ⟨f₁, hfo1, -⟩ := Record.formOfNode_of_hasForm (s := r₂) (c := r₂.contentOf fB)
    (by rw [hB2]; exact h2.forms _ hc1D h1.form)
  obtain ⟨f₂, hfo2, -⟩ := Record.formOfNode_of_hasForm (s := r₂) (c := r₂.contentOf fD) (by rw [hD2]; exact h2.form)
  have hlt1 : r₂.contentOf fB < r₂.exprs.length := by rw [hB2]; exact lt_of_lt_of_le h1.lt h2.ext.length_le
  have hlt2 : r₂.contentOf fD < r₂.exprs.length := by rw [hD2]; exact h2.lt
  -- step 3
  obtain ⟨c₃, h3⟩ := Record.mgJuxt_out ops r₂ (by rw [h2.facesLen, h1.facesLen]; exact hsh.fB_lt) hfo1 hfo2 hlt1 hlt2
    (by rw [hB2, hD2]; exact hc12)
  set r₃ := r₂.mgJuxt ops fB fD with hr₃
  rw [hB2, hD2] at h3
  have hfaces3 : r₃.faces.length = r.faces.length := by rw [h3.facesLen, h2.facesLen, h1.facesLen]
  have hext03 : r.Extends r₃ := (h1.ext.trans_mg h2.ext).trans_mg h3.ext
  -- step 4
  have hunf : r.mgContent i vis ops = (match S with
      | [it] => r₃.mgClose fB pos it.node (r.itemInv it)
      | _ => r₃).rotBy ops fB l₃ := rfl
  have hSlen : S.length ≤ 1 := by rw [hSd]; unfold Record.mgS; split <;> simp
  obtain ⟨r₄, hr₄, c₄, hext4, hfaces4, hB4, hform4, hlt4, hcase4⟩ : ∃ r₄ : Record,
      r.mgContent i vis ops = r₄.rotBy ops fB l₃ ∧ ∃ c₄, r₃.Extends r₄ ∧ r₄.faces.length = r₃.faces.length ∧
        r₄.contentOf fB = c₄ ∧ r₄.HasForm c₄ ∧ c₄ < r₄.exprs.length ∧
        ((S = [] ∧ c₄ = c₃) ∨
          (S ≠ [] ∧ c₃ < c₄ ∧ ∃ it, S = [it] ∧ ∃ p₀, p₀ < r₄.program.length ∧
            r₄.exprs[c₄]? = some (.close c₃ pos p₀) ∧
            CloseNode r₄.program r.program.length (r.itemInv it) it.node p₀)) := by
    obtain hS0 | ⟨it, hS1⟩ : S = [] ∨ ∃ it, S = [it] := by
      rcases h : S with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, rfl⟩
      · rw [h] at hSlen; simp at hSlen
    · refine ⟨r₃, by rw [hunf, hS0], c₃, Record.extends_refl_mg _, rfl, h3.content, h3.form, h3.lt,
        Or.inl ⟨hS0, rfl⟩⟩
    · obtain ⟨g, hg, -⟩ := Record.formOfNode_of_hasForm (s := r₃) (c := r₃.contentOf fB)
        (by rw [h3.content]; exact h3.form)
      have hlt3 : r₃.contentOf fB < r₃.exprs.length := by rw [h3.content]; exact h3.lt
      obtain ⟨c₄, h4⟩ := Record.mgClose_out r₃ (by rw [hfaces3]; exact hsh.fB_lt) hg hlt3 pos it.node (r.itemInv it)
      rw [h3.content] at h4
      have hitp : it.node < r₃.program.length := by
        have := hitB it (by rw [hS1]; simp)
        exact lt_of_lt_of_le this hext03.programLength_le
      obtain ⟨hpr4, he4⟩ := Record.mgClose_node r₃ (by rw [hfaces3]; exact hsh.fB_lt) hg pos it.node (r.itemInv it)
      rw [h3.content] at he4
      rw [h4.content] at he4
      refine ⟨_, by rw [hunf, hS1], c₄, h4.ext, h4.facesLen, h4.content, h4.form, h4.lt,
        Or.inr ⟨by rw [hS1]; simp, h4.ltC, it, hS1, _, ?_, he4, ?_⟩⟩
      · rw [hpr4]; cases r.itemInv it <;> simp [hitp]
      · rw [hpr4]
        cases r.itemInv it
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, hext03.programLength_le, by simp⟩
  -- step 5
  obtain ⟨g₄, hg₄, -⟩ := Record.formOfNode_of_hasForm (s := r₄) (c := r₄.contentOf fB) (by rw [hB4]; exact hform4)
  obtain ⟨c₅, h5⟩ := Record.rotBy_out ops r₄ (by rw [hfaces4, hfaces3]; exact hsh.fB_lt) hg₄
    (by rw [hB4]; exact hlt4) l₃
  rw [hB4] at h5
  have hc5 : (r.mgContent i vis ops).contentOf fB = c₅ := by rw [hr₄]; exact h5.content
  rw [hr₄] at hR
  have hext04 : r.Extends r₄ := hext03.trans_mg hext4
  -- in `R`
  have hR4 : r₄.Extends R := h5.ext.trans_mg hR
  have hR3 : r₃.Extends R := hext4.trans_mg hR4
  have hR2 : r₂.Extends R := h3.ext.trans_mg hR3
  have hR1 : r₁.Extends R := h2.ext.trans_mg hR2
  have hR0 : r.Extends R := h1.ext.trans_mg hR1
  obtain ⟨⟨xB, hxB⟩, hlB⟩ := plusAt_old Cat K hCat hK hS hcov hl hold hR0 hcB
  obtain ⟨⟨xD, hxD⟩, hlD⟩ := plusAt_old Cat K hCat hK hS hcov hl hold hR0 hcD
  obtain ⟨itsB, hitsB, -⟩ := hS.contentItems _ hmemB
  obtain ⟨itsD, hitsD, -⟩ := hS.contentItems _ hmemD
  have hlB' : R.exprLegs K (r.contentOf fB) = some ([], itsB.flatten) := by
    rw [hlB, hcont fB hsh.fB_lt]; exact hitsB
  have hlD' : R.exprLegs K (r.contentOf fD) = some ([], itsD.flatten) := by
    rw [hlD, hcont fD hsh.fD_lt]; exact hitsD
  -- the rotation of the content beyond
  obtain ⟨o₁, t₁, hI1, ho1, hL1, hP1⟩ := plusAt_rotO Cat K hT (l := l₁)
    (k := (itemsString r.program l₁).length) (by
      rcases h1.node with ⟨h0, hc, -⟩ | ⟨hne, hlt, -, he⟩
      · exact Or.inl ⟨h0, hc⟩
      · exact Or.inr ⟨hne, hlt, hR1.getElem?_mg he⟩) hxB hlB'
  -- the rotation of the disk
  have hk2 : itemsString r₁.program l₂ = itemsString r.program l₂ := by
    obtain ⟨more, hm⟩ := h1.ext.program; rw [hm]; exact itemsString_append_prog _ _ _ hl₂lt
  obtain ⟨o₂, t₂, hI2, ho2, hL2, hP2⟩ := plusAt_rotO Cat K hT (l := l₂)
    (k := (itemsString r.program l₂).length) (by
      rcases h2.node with ⟨h0, hc, -⟩ | ⟨hne, hlt, -, he⟩
      · exact Or.inl ⟨h0, hc⟩
      · rw [hk2] at he; exact Or.inr ⟨hne, hlt, hR2.getElem?_mg he⟩) hxD hlD'
  -- the juxtaposition
  obtain ⟨hL3, hP3⟩ := plusAt_juxt Cat K (hR3.getElem?_mg h3.node) h3.ltB h3.ltD hP1 hP2 hL1 hL2
  -- the closing
  obtain ⟨o₃, t₄, hI3, ho3, hL4, hP4, hY3⟩ := plusAt_closeO_node Cat K hT (S := S) (pos := pos)
    (P₀ := fun p₀ => ∃ it, S = [it] ∧ CloseNode R.program r.program.length (r.itemInv it) it.node p₀ ∧
      p₀ < (r.mgContent i vis ops).program.length) (by
      rcases hcase4 with ⟨h0, hc⟩ | ⟨hne, hlt, it, hit, p₀, hp₀, he, hcn⟩
      · exact Or.inl ⟨h0, hc⟩
      · exact Or.inr ⟨hne, hlt, p₀, lt_of_lt_of_le hp₀ hR4.programLength_le, hR4.getElem?_mg he,
          it, hit, hcn.extend hR4, lt_of_lt_of_le hp₀ (by rw [hr₄]; exact h5.ext.programLength_le)⟩) hP3 hL3
  -- the last rotation
  have hk5 : itemsString r₄.program l₃ = itemsString r.program l₃ := by
    obtain ⟨more, hm⟩ := hext04.program; rw [hm]; exact itemsString_append_prog _ _ _ hl₃lt
  obtain ⟨o₅, t₅, hI5, ho5, hL5, hP5⟩ := plusAt_rotO Cat K hT (l := l₃)
    (k := (itemsString r.program l₃).length) (by
      rcases h5.node with ⟨h0, hc, -⟩ | ⟨hne, hlt, -, he⟩
      · exact Or.inl ⟨h0, hc⟩
      · rw [hk5] at he; exact Or.inr ⟨hne, hlt, hR.getElem?_mg he⟩) hP4 hL4
  refine ⟨o₁, o₂, o₅, o₃, itsB.flatten, itsD.flatten, t₁, t₂, t₄, t₅, hlB', hlD', hI1, ?_, hI2, ?_, hI3, ho3, hI5,
    ?_, by rw [hc5]; exact hL5, ?_, by rw [hc5, hr₄]; exact h5.form, by rw [hc5, hr₄]; exact h5.lt,
    by rw [hc5, hP5, nodeTagged_of_plusAt Cat K hP5], by rw [hr₄]; exact hext04.trans_mg h5.ext, fun t ht => ?_⟩
  · rw [ho1, hl₁, List.map_eq_nil_iff]
  · rw [ho2, hl₂, List.map_eq_nil_iff]
  · rw [ho5, hl₃, List.map_eq_nil_iff]
  · rw [hc5, nodeTagged_of_plusAt Cat K hP5, nodeTagged_of_plusAt Cat K hxB, nodeTagged_of_plusAt Cat K hxD]
  · obtain ⟨p₀, hy, it, hit, hcn, hlt⟩ := hY3 t ht
    exact ⟨it, hit, p₀, hy, hcn, hlt⟩

/-- **The expansion of the content of the merged face after the merge with the dead root closed, with the nodes of the
bends of its two closings.** -/
theorem Record.nodeTagged_mergeCloseRoot_close (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hcov : r.Covered Cat K) (hsh : MergeContentShape r i vis)
    (hT : (r.mergeCloseRoot ops i vis).WellTyped K) :
    r.Extends (r.mergeCloseRoot ops i vis) ∧
    ∃ (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
      (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (tB tD t₁ t₂ t₄ t₅ t₆ : List Item),
      (r.mergeCloseRoot ops i vis).exprLegs K (r.contentOf (r.faceIdx (r.graph.mgKz i))) = some ([], tB) ∧
      (r.mergeCloseRoot ops i vis).exprLegs K (r.contentOf (r.faceIdx i)) = some ([], tD) ∧
      RotItems Cat (r.mergeCloseRoot ops i vis).program
        (itemsString r.program ((r.mgU i ++ r.mgS i vis).map r.itemPair)).length tB o₁ t₁ ∧
      (o₁ = none ↔ r.mgU i ++ r.mgS i vis = []) ∧
      RotItems Cat (r.mergeCloseRoot ops i vis).program
        (itemsString r.program ((r.mgDiskPre i vis).map r.itemPair)).length tD o₂ t₂ ∧
      (o₂ = none ↔ r.mgDiskPre i vis = []) ∧
      CloseItems Cat (r.mergeCloseRoot ops i vis).program
        (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length (t₁ ++ t₂) o₃ t₄ ∧
      (o₃ = none ↔ r.mgS i vis = []) ∧
      RotItems Cat (r.mergeCloseRoot ops i vis).program
        (itemsString r.program ((r.mgV i vis).map r.itemPair)).length t₄ o₅ t₅ ∧
      (o₅ = none ↔ r.mgV i vis = []) ∧
      Record.nodeTagged Cat K (r.mergeCloseRoot ops i vis)
          ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) =
        Cat.rotO (r.mergeCloseRoot ops i vis).program o₅ (Cat.closeO (r.mergeCloseRoot ops i vis).program o₃
          (.tensor (Cat.rotO (r.mergeCloseRoot ops i vis).program o₁
              (Record.nodeTagged Cat K (r.mergeCloseRoot ops i vis) (r.contentOf (r.faceIdx (r.graph.mgKz i)))))
            (Cat.rotO (r.mergeCloseRoot ops i vis).program o₂
              (Record.nodeTagged Cat K (r.mergeCloseRoot ops i vis) (r.contentOf (r.faceIdx i)))))) ∧
      CloseItems Cat (r.mergeCloseRoot ops i vis).program (itemsString r.program ((r.mgU i).map r.itemPair)).length
        t₅ o₆ t₆ ∧
      (o₆ = none ↔ ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves ≠ 0) ∧
      (r.mergeCloseRoot ops i vis).exprLegs K (Record.faceContent (r.mergeCloseRoot ops i vis) (r.mgFaceIdx i)) =
        some ([], t₆) ∧
      Record.nodeTagged Cat K (r.mergeCloseRoot ops i vis)
          (Record.faceContent (r.mergeCloseRoot ops i vis) (r.mgFaceIdx i)) =
        Cat.closeO (r.mergeCloseRoot ops i vis).program o₆
          (Record.nodeTagged Cat K (r.mergeCloseRoot ops i vis)
            ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)))) ∧
      (∀ t, o₃ = some t → ∃ it, r.mgS i vis = [it] ∧ ∃ p₀,
        t.2.1 = (Cat.flatAddr (r.mergeCloseRoot ops i vis).program p₀, true) ∧
        CloseNode (r.mergeCloseRoot ops i vis).program r.program.length (r.itemInv it) it.node p₀ ∧
        p₀ < (r.mergeOp i vis ops).program.length) ∧
      (∀ t, o₆ = some t → ∃ ρ, r.mgRoot i vis = some ρ ∧ ∃ p₀,
        t.2.1 = (Cat.flatAddr (r.mergeCloseRoot ops i vis).program p₀, true) ∧
        CloseNode (r.mergeCloseRoot ops i vis).program (r.mergeOp i vis ops).program.length
          (!r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) ρ.2.1 p₀) := by
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set c' := (r.mgContent i vis ops).contentOf fB with hc'
  have hcM : Record.faceContent (r.mergeOp i vis ops) (r.mgFaceIdx i) = c' := by
    rw [faceContent_mergeOp ops r i vis, Record.skipIdx_mgFaceIdx r i hsh.fB_ne]; rfl
  have hextM : (r.mgContent i vis ops).Extends (r.mergeOp i vis ops) :=
    ⟨⟨[], by rw [List.append_nil]; rfl⟩, ⟨[], by rw [List.append_nil]; rfl⟩⟩
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    rw [Record.mergeCloseRoot_dead r ops i vis hρ hd] at hT ⊢
    set M := r.mergeOp i vis ops with hM
    have hfM : (if r.faceIdx i < fB then fB - 1 else fB) = r.mgFaceIdx i := rfl
    rw [hfM] at hT ⊢
    set pos' := (itemsString r.program ((r.mgU i).map r.itemPair)).length with hpos'
    set v := rankBelow (ubKeep r.graph i) (r.graph.mgKz i) with hv
    set ρ' : ℕ × ℕ × Bool := (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) with hρ'
    set R := M.rootCloseOp (r.mgFaceIdx i) pos' v ρ' with hR
    set r₁ := M.mgClose (r.mgFaceIdx i) pos' ρ'.2.1 (!ρ'.2.2) with hr₁
    have hRp : R.program = r₁.program := rfl
    have hRe : R.exprs = r₁.exprs := rfl
    have hRf : ∀ f, Record.faceContent R f = r₁.contentOf f := fun f => faces_map_content _ _ f
    have hcont : M.contentOf (r.mgFaceIdx i) = c' := hcM
    have hfacesM : r.mgFaceIdx i < M.faces.length := by
      have h1 : M.faces.length + 1 = r.faces.length := faces_length_mergeOp ops r i vis hsh.fD_lt
      have h2 := hsh.fB_lt; have h3 := hsh.fD_lt; have h4 := hsh.fB_ne
      unfold Record.mgFaceIdx; split <;> omega
    have hext1R : r₁.Extends R := ⟨⟨[], by rw [List.append_nil]; rfl⟩, ⟨[], by rw [List.append_nil]; rfl⟩⟩
    have hextR : (r.mgContent i vis ops).Extends R :=
      hextM.trans_mg ((Record.mgClose_extends M _ _ _ _).trans_mg hext1R)
    obtain ⟨o₁, o₂, o₅, o₃, tB, tD, t₁, t₂, t₄, t₅, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hform, hlt,
      hP, hextC, hY3⟩ := Record.nodeTagged_mgContent_close Cat K ops hl hold hCat hK hS hF hcov hsh hextR hT
    obtain ⟨g, hg, -⟩ := Record.formOfNode_of_hasForm (s := M) (c := M.contentOf (r.mgFaceIdx i))
      (by rw [hcont]; exact hform)
    obtain ⟨c₆, h6⟩ := Record.mgClose_out M hfacesM hg (by rw [hcont]; exact hlt) pos' ρ'.2.1 (!ρ'.2.2)
    rw [hcont] at h6
    obtain ⟨p₀, hp₀, he₀⟩ := h6.node
    obtain ⟨hpr6, hn6⟩ := Record.mgClose_node M hfacesM hg pos' ρ'.2.1 (!ρ'.2.2)
    rw [h6.content, hcont, he₀] at hn6
    have hp₀e : p₀ = if (!ρ'.2.2) = true then M.program.length else ρ'.2.1 := by
      simp only [Option.some.injEq, ENode.close.injEq] at hn6; exact hn6.2.2
    have hρlt : ρ'.2.1 < M.program.length := by
      obtain ⟨more, hm⟩ := hextC.program
      have := Record.mgRoot_node_lt K hS hsh hρ
      show ρ.2.1 < (r.mgContent i vis ops).program.length
      rw [hm, List.length_append]; omega
    obtain ⟨c₁, c₂, d₁, d₂, hs₁, hs₂, hw, hL6, hP6⟩ :=
      plusAt_close Cat K hT (j := c₆) (by rw [hRe]; exact he₀) h6.ltC hP h₁₁
    have hfc : Record.faceContent R (r.mgFaceIdx i) = c₆ := by rw [hRf]; exact h6.content
    refine ⟨((hextC.trans_mg hextR)), o₁, o₂, o₅, o₃,
      some (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀, true), Cat.ports R.program d₂), tB, tD, t₁, t₂, t₄, t₅,
      c₁ ++ d₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₂,
      ⟨p₀, c₁, c₂, d₁, d₂, by rw [hRp]; exact hp₀ hρlt, hs₁, hs₂, hw, rfl, rfl, rfl, rfl⟩, ?_, by rw [hfc]; exact hL6, ?_,
      hY3, fun t ht => ⟨ρ, hρ, p₀, by cases ht; rfl, ?_⟩⟩
    · simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨ρ, hρ, by simp [hd]⟩
    · rw [hfc, nodeTagged_of_plusAt Cat K hP6, nodeTagged_of_plusAt Cat K hP]; rfl
    · rw [hRp, hpr6, hp₀e]
      cases hb : (!ρ'.2.2)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, le_refl _, by simp [hρ']⟩
  · have hlive : ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves ≠ 0 :=
      fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    rw [Record.mergeCloseRoot_live r ops i vis hlive] at hT ⊢
    obtain ⟨o₁, o₂, o₅, o₃, tB, tD, t₁, t₂, t₄, t₅, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, -, -,
      -, hextC, hY3⟩ := Record.nodeTagged_mgContent_close Cat K ops hl hold hCat hK hS hF hcov hsh hextM hT
    refine ⟨hextC.trans_mg hextM, o₁, o₂, o₅, o₃, none, tB, tD, t₁, t₂, t₄, t₅, t₅, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈,
      h₉, h₁₀, h₁₂, rfl, by simp only [true_iff]; exact hlive, by rw [hcM]; exact h₁₁, by rw [hcM]; rfl,
      fun t ht => ?_, fun t ht => absurd ht (by simp)⟩
    obtain ⟨it, h1, p₀, h2, h3, h4⟩ := hY3 t ht
    exact ⟨it, h1, p₀, h2, h3, by rw [mergeOp_program ops r i vis]; exact h4⟩

end SymPlGH.Paper.Section14Record
