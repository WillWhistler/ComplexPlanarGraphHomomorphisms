module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsContent

/-!
# The unshaded bigon on records: the five steps of the merged content (Theorem 14.10, `The diagram`)

`Record.mgContent_spec`: the content of the merged face, written in five steps (`Record.mgContent`), is the content
beyond rotated by the letters of `U S`, beside the content of the disk rotated by the letters before the near side of
`P`, closed at the letters of `V U` against the string of `S`, and rotated by the letters of `V`; it reads `U a V`. Its
form is sound, with bank wires and a generated map; the earlier nodes keep their values; at most two program nodes for
each item of `U`, `S`, `V` and of the disk before the near side of `P`, and seven more, and at most twenty-two
expression nodes are written; the graph, the trees and the exponent are kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem crossWord_append_prog (ws more : WordProgram) {p : ℕ} (hp : p < ws.length) (inv : Bool) :
    crossWord (ws ++ more) p inv = crossWord ws p inv := by
  simp only [crossWord]; rw [WordProgram.word_append ws more hp]

theorem closeOut_tgt_mg (dim : ℕ → ℕ) (x : NVal) {Y₁ X Y₂ : Word}
    (h : x.tgt = Y₁ ++ ((X ++ WordNode.dualWord X) ++ Y₂)) :
    (NVal.closeOut dim Y₁.length X.length x).tgt = Y₁ ++ Y₂ := by
  simp only [NVal.closeOut, h]
  have hX : (WordNode.dualWord X).length = X.length := length_dualWord' X
  rw [List.take_left, show Y₁.length + 2 * X.length = (Y₁ ++ X ++ WordNode.dualWord X).length by
    simp [hX]; omega, show Y₁ ++ (X ++ WordNode.dualWord X ++ Y₂) = (Y₁ ++ X ++ WordNode.dualWord X) ++ Y₂ by simp,
    List.drop_left]

/-- **A rotated value agrees with the rotation.** -/
theorem agree_of_rot {x y : NVal} {P R : Word} (hsrc : y.src = x.src) (hx : x.tgt = P ++ R) (hy : y.tgt = R ++ P)
    (hf : ∀ o i, o.length = x.tgt.length → y.f o i = (NVal.rotateOut P.length x).f o i) :
    y.AgreeOut (NVal.rotateOut P.length x) := by
  refine ⟨hsrc, by rw [hy]; simp [NVal.rotateOut, hx], fun o i ho => hf o i ?_⟩
  rw [ho, hy, hx]; simp [Nat.add_comm]

/-- The disk reads the items before the near side of `P`, then the rest. -/
theorem Record.reading_mgFD_split (r : Record) (i : ℕ) (vis : Bool) :
    Record.faceReading (r.mgFD i) =
      r.mgDiskPre i vis ++ (Record.faceReading (r.mgFD i)).drop (r.mgDiskPre i vis).length := by
  have hp : r.mgDiskPre i vis <+: Record.faceReading (r.mgFD i) := by
    unfold Record.mgDiskPre
    split
    · exact List.takeWhile_prefix _
    · exact List.nil_prefix
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.drop_left]

/-- Two replacements of the form of a node in a row, the second at the node of the first replacing form. -/
theorem forms_chain_rot (l : List BVForm) (a : ℕ) (x y : BVForm) (h : ∀ g ∈ l, g.node ≠ a → g.node ≠ x.node) :
    (l.map fun g => if g.node = a then x else g).map (fun g => if g.node = x.node then y else g) =
      l.map fun g => if g.node = a then y else g := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.map_cons]
    rw [ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')]
    by_cases e : g.node = a
    · simp [e]
    · simp [e, h g List.mem_cons_self e]

/-- **The forms after the two rotations and the juxtaposition.** -/
theorem forms_chain_juxt (l : List BVForm) {cB cD : ℕ} {B1 D2 J : BVForm} (hBD : cB ≠ cD)
    (hB1 : B1.node = cB ∨ ∀ g ∈ l, g.node ≠ B1.node) (hB1D : B1.node ≠ cD)
    (hD2 : D2.node = cD ∨ ∀ g ∈ l, g.node ≠ D2.node) (hB1D2 : B1.node ≠ D2.node) :
    ((((l.map fun g => if g.node = cB then B1 else g).map fun g => if g.node = cD then D2 else g).filter
        fun g => g.node ≠ D2.node).map fun g => if g.node = B1.node then J else g) =
      (l.filter fun g => g.node ≠ cD).map fun g => if g.node = cB then J else g := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have ih' := ih (hB1.imp_right fun H g' hg' => H g' (List.mem_cons_of_mem _ hg'))
      (hD2.imp_right fun H g' hg' => H g' (List.mem_cons_of_mem _ hg'))
    simp only [List.map_cons, List.filter_cons]
    by_cases e₁ : g.node = cB
    · have e₂ : g.node ≠ cD := by rw [e₁]; exact hBD
      simpa [e₁, hB1D, hB1D2, hBD] using ih'
    · by_cases e₂ : g.node = cD
      · simpa [e₂, Ne.symm hBD] using ih'
      · have e₃ : g.node ≠ D2.node := by
          rcases hD2 with h | h
          · rw [h]; exact e₂
          · exact h g List.mem_cons_self
        have e₄ : g.node ≠ B1.node := by
          rcases hB1 with h | h
          · rw [h]; exact e₁
          · exact h g List.mem_cons_self
        simpa [e₁, e₂, e₃, e₄] using ih'

/-- **The content of the merged face, step by step** (`Record.mgContent`). -/
theorem Record.mgContent_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    ∃ fm : BVForm, ∃ more : WordProgram, ∃ es : List ENode,
      (r.mgContent i vis ops).program = r.program ++ more ∧ (r.mgContent i vis ops).exprs = r.exprs ++ es ∧
      more.length ≤ 2 * ((r.mgU i).length + (r.mgS i vis).length + (r.mgDiskPre i vis).length + (r.mgV i vis).length) + 7 ∧
      es.length ≤ 22 ∧
      FaceRot K Kt letters (fun s b => K.bank s (K.wire b)) (r.mgContent i vis ops) (r.faceIdx (r.graph.mgKz i)) fm ∧
      fm.node = (r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)) ∧
      (nodeValue K (r.mgContent i vis ops) fm.node).AgreeOut
        (NVal.rotateOut (itemsString r.program ((r.mgV i vis).map r.itemPair)).length
          (NVal.closeOut K.A.dim ((itemsString r.program ((r.mgV i vis).map r.itemPair)).length +
              (itemsString r.program ((r.mgU i).map r.itemPair)).length)
            (itemsString r.program ((r.mgS i vis).map r.itemPair)).length
            ((NVal.rotateOut (itemsString r.program ((r.mgU i ++ r.mgS i vis).map r.itemPair)).length
                (nodeValue K r (r.contentOf (r.faceIdx (r.graph.mgKz i))))).tensor
              (NVal.rotateOut (itemsString r.program ((r.mgDiskPre i vis).map r.itemPair)).length
                (nodeValue K r (r.contentOf (r.faceIdx i))))))) ∧
      (nodeValue K (r.mgContent i vis ops) fm.node).tgt =
        (r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis).flatMap r.itemWord ∧
      (nodeValue K (r.mgContent i vis ops) fm.node).tgt.length +
          2 * (itemsString r.program ((r.mgS i vis).map r.itemPair)).length =
        (nodeValue K r (r.contentOf (r.faceIdx (r.graph.mgKz i)))).tgt.length +
          (nodeValue K r (r.contentOf (r.faceIdx i))).tgt.length ∧
      (∀ j < r.exprs.length, nodeValue K (r.mgContent i vis ops) j = nodeValue K r j) ∧
      K.gen (nodeValue K (r.mgContent i vis ops) fm.map).src (nodeValue K (r.mgContent i vis ops) fm.map).tgt
        (nodeValue K (r.mgContent i vis ops) fm.map).f ∧
      (∀ p < (r.program ++ more).length, (r.program ++ more).word p ≠ []) ∧
      (∀ e ∈ es, e.NodesBelow (r.program ++ more).length) ∧
      (r.mgContent i vis ops).graph = r.graph ∧ (r.mgContent i vis ops).vertexTrees = r.vertexTrees ∧
      (r.mgContent i vis ops).stretches = r.stretches ∧ (r.mgContent i vis ops).q = r.q ∧
      (r.mgContent i vis ops).forms = (r.forms.filter fun h => h.node ≠ r.contentOf (r.faceIdx i)).map
        (fun h => if h.node = r.contentOf (r.faceIdx (r.graph.mgKz i)) then fm else h) ∧
      r.exprs.length ≤ fm.node ∧
      ∃ cD, (r.mgContent i vis ops).faces = (r.faces.modify (r.faceIdx i) (fun f => (f.1, f.2.1, cD))).modify
        (r.faceIdx (r.graph.mgKz i)) (fun f => (f.1, f.2.1, fm.node)) := by
  -- names
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  set U := r.mgU i with hU
  set S := r.mgS i vis with hSd
  set V := r.mgV i vis with hV
  set DP := r.mgDiskPre i vis with hDP
  set l₁ := (U ++ S).map r.itemPair with hl₁
  set l₂ := DP.map r.itemPair with hl₂
  set l₃ := V.map r.itemPair with hl₃
  set Drest := ((Record.faceReading (r.mgFD i)).drop DP.length).flatMap r.itemWord with hDrest
  have hBD : fB ≠ fD := hsh.fB_ne
  -- the forms of the two faces
  obtain ⟨fmB, hfrB⟩ := faceRot_of_stage hS hF hsh.fB_lt
  obtain ⟨fmD, hfrD⟩ := faceRot_of_stage hS hF hsh.fD_lt
  have hnB : fmB.node = r.contentOf fB := by have := List.find?_some hfrB.form; simpa using this
  have hnD : fmD.node = r.contentOf fD := by have := List.find?_some hfrD.form; simpa using this
  have hcont : ∀ j (hj : j < r.faces.length), r.contentOf j = (r.faces[j]'hj).2.2 := fun j hj => by
    simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hj]
  have hBDn : fmB.node ≠ fmD.node := by
    intro h
    apply hBD
    have hnd := hS.contentsFree.1
    rw [hnB, hnD, hcont fB hsh.fB_lt, hcont fD hsh.fD_lt] at h
    have h' : (r.faces.map fun f => f.2.2)[fB]'(by simpa using hsh.fB_lt) =
        (r.faces.map fun f => f.2.2)[fD]'(by simpa using hsh.fD_lt) := by simpa using h
    exact (List.Nodup.getElem_inj_iff hnd).mp h'
  have hnDlt : fmD.node < r.exprs.length := hfrD.sound.1
  have hnBlt : fmB.node < r.exprs.length := hfrB.sound.1
  have hnd₀ : (r.forms.map BVForm.node).Nodup := hS.formsNodup.1
  have hne₀ : ∀ p < r.program.length, r.program.word p ≠ [] := hS.wordsNonempty
  -- the readings
  have hmemB : r.faces[fB]'hsh.fB_lt ∈ r.faces := List.getElem_mem _
  have hmemD : r.faces[fD]'hsh.fD_lt ∈ r.faces := List.getElem_mem _
  have hFB : r.faces[fB]'hsh.fB_lt = r.mgFB i := by
    simp only [Record.mgFB]; rw [List.getD_eq_getElem _ _ hsh.fB_lt]
  have hFD : r.faces[fD]'hsh.fD_lt = r.mgFD i := by
    simp only [Record.mgFD]; rw [List.getD_eq_getElem _ _ hsh.fD_lt]
  have hJ : r.mgJ i < (r.mgFB i).2.1.length := by
    have h1 := (hS.facesNodup.2.2 _ hmemB)
    rw [hFB] at h1
    rw [h1]
    exact List.idxOf_lt_length_of_mem hsh.kz_mem
  have hreadB : Record.faceReading (r.mgFB i) = U ++ S ++ V := Record.reading_mgFB r i vis hJ
  have hitB : ∀ it ∈ Record.faceReading (r.mgFB i), it.node < r.program.length := fun it hit =>
    allItems_node_lt_mg hS it (mem_allItems_of_reading_mg (hFB ▸ hmemB) hit)
  have hitD : ∀ it ∈ Record.faceReading (r.mgFD i), it.node < r.program.length := fun it hit =>
    allItems_node_lt_mg hS it (mem_allItems_of_reading_mg (hFD ▸ hmemD) hit)
  have hreadD := Record.reading_mgFD_split r i vis
  have hDPsub : ∀ it ∈ DP, it ∈ Record.faceReading (r.mgFD i) := fun it h => by
    rw [hreadD]; exact List.mem_append_left _ h
  have hcB : (nodeValue K r fmB.node).tgt = (U ++ S ++ V).flatMap r.itemWord := by
    have := hS.contentWord _ hmemB
    rw [hFB] at this
    rw [hnB, show r.contentOf fB = (r.mgFB i).2.2 from rfl, this, hreadB]
  have hcD : (nodeValue K r fmD.node).tgt = DP.flatMap r.itemWord ++ Drest := by
    have := hS.contentWord _ hmemD
    rw [hFD] at this
    rw [hnD, show r.contentOf fD = (r.mgFD i).2.2 from rfl, this]
    conv_lhs => rw [hreadD]
    rw [List.flatMap_append]
  -- step 1: the content beyond rotated by `U S`
  have hl₁lt : ∀ x ∈ l₁, x.1 < r.program.length := by
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact hitB it (by rw [hreadB]; exact List.mem_append_left _ hit)
  have hv1 : (nodeValue K r fmB.node).tgt = itemsString r.program l₁ ++ itemsString r.program l₃ := by
    rw [hcB, hl₁, hl₃, itemsString_itemPair, itemsString_itemPair, List.flatMap_append]
  obtain ⟨fmB1, more1, es1, hsh1, hfr1, hn1, hsrc1, htgt1, hf1, hkeep1, hm1, he1, hne1, hgen1, hnew1, hbel1⟩ :=
    Record.rotBy_spec hK hdim PL ops M hfrB hnd₀ hne₀ hl₁lt hv1
  set r₁ := r.rotBy ops fB l₁ with hr₁
  have hext1 : r.Extends r₁ := ⟨⟨more1, by rw [hsh1]⟩, ⟨es1, by rw [hsh1]⟩⟩
  have hp1 : r₁.program = r.program ++ more1 := by rw [hsh1]
  have hx1 : r₁.exprs = r.exprs ++ es1 := by rw [hsh1]
  -- step 2: the content of the disk rotated by the items before the near side of `P`
  have hcD1 : r.contentOf fD ≠ fmB1.node := by
    rcases hnew1 with h | h
    · rw [h, ← hnD]; exact Ne.symm hBDn
    · rw [← hnD]; omega
  have hfrD1 : FaceRot K Kt letters (fun s b => K.bank s (K.wire b)) r₁ fD fmD := by
    refine FaceRot.of_step hK hfrB hfr1 fD hext1 ?_ ?_ ?_ ?_ hfrD.sound hfrD.right hfrD.left hfrD.mapTgt
    · rw [hsh1]; simpa using hsh.fD_lt
    · rw [hsh1]; exact contentOf_modify_ne_mg _ (Ne.symm hBD) _
    · rw [hsh1]; unfold Record.formOfNode; simp only
      rw [find?_map_ite_ne _ (by rw [← hnD]; exact Ne.symm hBDn) hcD1]
      exact hfrD.form
    · rw [hsh1]; exact List.mem_map.mpr ⟨fmD, hfrD.mem, by simp [Ne.symm hBDn]⟩
  have hnd₁ : (r₁.forms.map BVForm.node).Nodup := by
    rw [hsh1]
    refine nodup_map_ite_form hnd₀ _ (hnew1.imp id fun h g hg => ?_)
    have := hfrB.nodes g hg; omega
  have hne₁ : ∀ p < r₁.program.length, r₁.program.word p ≠ [] := by rw [hp1]; exact hne1
  have hl₂lt : ∀ x ∈ l₂, x.1 < r₁.program.length := by
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    rw [hp1, List.length_append]
    have := hitD it (hDPsub it hit); simp only [Record.itemPair]; omega
  have hDPlt : ∀ x ∈ l₂, x.1 < r.program.length := by
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact hitD it (hDPsub it hit)
  have hl₃lt : ∀ x ∈ l₃, x.1 < r.program.length := by
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact hitB it (by rw [hreadB]; exact List.mem_append_right _ hit)
  have hv2 : (nodeValue K r₁ fmD.node).tgt = itemsString r₁.program l₂ ++ Drest := by
    rw [hkeep1 _ hnDlt, hcD, hp1, itemsString_append_prog _ _ _ hDPlt, hl₂, itemsString_itemPair]
  obtain ⟨fmD2, more2, es2, hsh2, hfr2, hn2, hsrc2, htgt2, hf2, hkeep2, hm2, he2, hne2, hgen2, hnew2, hbel2⟩ :=
    Record.rotBy_spec hK hdim PL ops M hfrD1 hnd₁ hne₁ hl₂lt hv2
  set r₂ := r₁.rotBy ops fD l₂ with hr₂
  have hext2 : r₁.Extends r₂ := ⟨⟨more2, by rw [hsh2]⟩, ⟨es2, by rw [hsh2]⟩⟩
  have hp2 : r₂.program = r₁.program ++ more2 := by rw [hsh2]
  have hx2 : r₂.exprs = r₁.exprs ++ es2 := by rw [hsh2]
  -- step 3: the juxtaposition
  have hB1lt : fmB1.node < r₁.exprs.length := hfr1.sound.1
  have hcB1a : r₁.contentOf fB ≠ fmD.node := by
    rw [← hn1]
    rcases hnew1 with h | h
    · rw [h]; exact hBDn
    · omega
  have hcB1b : r₁.contentOf fB ≠ fmD2.node := by
    rw [← hn1]
    rcases hnew2 with h | h
    · rw [h, ← hn1] at *; exact hcB1a
    · omega
  have hfrB2 : FaceRot K Kt letters (fun s b => K.bank s (K.wire b)) r₂ fB fmB1 := by
    refine FaceRot.of_step hK hfrD1 hfr2 fB hext2 ?_ ?_ ?_ ?_ hfr1.sound hfr1.right hfr1.left hfr1.mapTgt
    · rw [hsh2]; simpa using hfr1.face
    · rw [hsh2]; exact contentOf_modify_ne_mg _ hBD _
    · rw [hsh2]; unfold Record.formOfNode; simp only
      rw [find?_map_ite_ne _ hcB1a hcB1b, ← hn1]
      exact hn1 ▸ hfr1.form
    · rw [hsh2]
      refine List.mem_map.mpr ⟨fmB1, hfr1.mem, ?_⟩
      have : fmB1.node ≠ fmD.node := by rw [hn1]; exact hcB1a
      simp [this]
  have h12 : fmB1.node ≠ fmD2.node := by rw [hn1]; exact hcB1b
  have hne₂ : ∀ p < r₂.program.length, r₂.program.word p ≠ [] := by rw [hp2]; exact hne2
  obtain ⟨more3, es3, hsh3, hfr3, hv3, hkeep3, hm3, he3, hne3, hgen3, hbel3⟩ :=
    Record.mgJuxt_spec hK hdim ops M hbl hfrB2 hfr2 hne₂ h12
  set r₃ := r₂.mgJuxt ops fB fD with hr₃
  set fJ := mgJForm ops r₂ fmB1 fmD2 with hfJ
  have hp3 : r₃.program = r₂.program ++ more3 := by rw [hsh3]
  have hx3 : r₃.exprs = r₂.exprs ++ es3 := by rw [hsh3]
  have hx1l : r₁.exprs.length = r.exprs.length + es1.length := by rw [hx1, List.length_append]
  have hx2l : r₂.exprs.length = r₁.exprs.length + es2.length := by rw [hx2, List.length_append]
  have hx3l : r₃.exprs.length = r₂.exprs.length + es3.length := by rw [hx3, List.length_append]
  -- the values after the juxtaposition
  set Uw := U.flatMap r.itemWord with hUw
  set aw := (rootItems (r.mgRoot i vis)).flatMap r.itemWord with haw
  have hl₁s : itemsString r.program l₁ = Uw ++ itemsString r.program (S.map r.itemPair) := by
    rw [hl₁, List.map_append, itemsString_append_mg, itemsString_itemPair]
  have hl₂s : itemsString r₁.program l₂ = itemsString r.program l₂ := by
    rw [hp1]; exact itemsString_append_prog _ _ _ hDPlt
  have aB1 : (nodeValue K r₂ fmB1.node).AgreeOut
      (NVal.rotateOut (itemsString r.program l₁).length (nodeValue K r (r.contentOf fB))) := by
    rw [hkeep2 _ hB1lt, ← hnB]
    exact agree_of_rot hsrc1 hv1 htgt1 hf1
  have aD2 : (nodeValue K r₂ fmD2.node).AgreeOut
      (NVal.rotateOut (itemsString r.program l₂).length (nodeValue K r (r.contentOf fD))) := by
    have a := agree_of_rot hsrc2 hv2 htgt2 hf2
    rw [hkeep1 _ hnDlt, hl₂s, hnD] at a
    exact a
  have hJv : nodeValue K r₃ fJ.node = (nodeValue K r₂ fmB1.node).tensor (nodeValue K r₂ fmD2.node) := hv3
  have aJ : (nodeValue K r₃ fJ.node).AgreeOut
      ((NVal.rotateOut (itemsString r.program l₁).length (nodeValue K r (r.contentOf fB))).tensor
        (NVal.rotateOut (itemsString r.program l₂).length (nodeValue K r (r.contentOf fD)))) := by
    rw [hJv]; exact aB1.tensor aD2
  have hJt : (nodeValue K r₃ fJ.node).tgt =
      (itemsString r.program l₃ ++ itemsString r.program l₁) ++ (Drest ++ itemsString r.program l₂) := by
    rw [hJv]
    show (nodeValue K r₂ fmB1.node).tgt ++ (nodeValue K r₂ fmD2.node).tgt = _
    rw [hkeep2 _ hB1lt, htgt1, htgt2, hl₂s]
  have hnd₂ : (r₂.forms.map BVForm.node).Nodup := by
    rw [hsh2]
    refine nodup_map_ite_form hnd₁ _ (hnew2.imp id fun h g hg => ?_)
    have := hfrD1.nodes g hg; omega
  have hnd₃ : (r₃.forms.map BVForm.node).Nodup := by
    rw [hsh3]
    have hf : ((r₂.forms.filter fun h => h.node ≠ fmD2.node).map BVForm.node).Nodup :=
      hnd₂.sublist ((List.filter_sublist (l := r₂.forms)).map _)
    refine nodup_map_ite_form hf _ (Or.inr fun g hg => ?_)
    have := hfrB2.nodes g (List.mem_filter.mp hg).1
    show g.node ≠ r₂.exprs.length + 4; omega
  have hne₃ : ∀ p < r₃.program.length, r₃.program.word p ≠ [] := by rw [hp3]; exact hne3
  have hgB1 : K.gen (nodeValue K r₂ fmB1.map).src (nodeValue K r₂ fmB1.map).tgt (nodeValue K r₂ fmB1.map).f := by
    rw [hkeep2 _ hfr1.sound.2.1]; exact hgen1 hbl (hS.formsGen fmB hfrB.mem)
  have hgD2 : K.gen (nodeValue K r₂ fmD2.map).src (nodeValue K r₂ fmD2.map).tgt (nodeValue K r₂ fmD2.map).f :=
    hgen2 hbl (by rw [hkeep1 _ hfrD.sound.2.1]; exact hS.formsGen fmD hfrD.mem)
  have hgJ : K.gen (nodeValue K r₃ fJ.map).src (nodeValue K r₃ fJ.map).tgt (nodeValue K r₃ fJ.map).f :=
    hgen3 hgB1 hgD2
  have keep3 : ∀ j < r.exprs.length, nodeValue K r₃ j = nodeValue K r j := fun j hj => by
    rw [hkeep3 j (by omega), hkeep2 j (by omega), hkeep1 j hj]
  have hP3 : r₃.program = r.program ++ (more1 ++ more2 ++ more3) := by rw [hp3, hp2, hp1]; simp
  have hX3 : r₃.exprs = r.exprs ++ (es1 ++ es2 ++ es3) := by rw [hx3, hx2, hx1]; simp
  have hbelow3 : ∀ e ∈ es1 ++ es2 ++ es3, e.NodesBelow (r.program ++ (more1 ++ more2 ++ more3)).length := by
    intro e he
    have hmono : ∀ (b : ℕ), b ≤ (r.program ++ (more1 ++ more2 ++ more3)).length → e.NodesBelow b →
        e.NodesBelow (r.program ++ (more1 ++ more2 ++ more3)).length := fun b hb h => ENode.nodesBelow_mono hb e h
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · exact hmono _ (by simp) (hbel1 e he)
    · exact hmono _ (by rw [hp1]; simp) (hbel2 e he)
    · exact hmono _ (by rw [hp2, hp1]; simp) (hbel3 e he)
  have hfa1 : r₁.faces = r.faces.modify fB (fun f => (f.1, f.2.1, fmB1.node)) := by rw [hsh1]
  have hfa2 : r₂.faces = r₁.faces.modify fD (fun f => (f.1, f.2.1, fmD2.node)) := by rw [hsh2]
  have hfa3 : r₃.faces = r₂.faces.modify fB (fun f => (f.1, f.2.1, fJ.node)) := by rw [hsh3]; rfl
  have hfo3 : r₃.forms = (r.forms.filter fun h => h.node ≠ r.contentOf fD).map
      (fun h => if h.node = r.contentOf fB then fJ else h) := by
    have e : r₃.forms = (((r.forms.map fun g => if g.node = fmB.node then fmB1 else g).map
        fun g => if g.node = fmD.node then fmD2 else g).filter fun g => g.node ≠ fmD2.node).map
        fun g => if g.node = fmB1.node then fJ else g := by
      rw [hsh3, hsh2, hsh1]
    rw [e, ← hnB, ← hnD]
    refine forms_chain_juxt _ hBDn (hnew1.imp id fun h g hg => ?_) (by rw [hn1]; exact hcB1a)
      (hnew2.imp id fun h g hg => ?_) h12
    · have := hfrB.nodes g hg; omega
    · have := hfrB.nodes g hg; omega
  have hfJnew : r.exprs.length ≤ fJ.node := by show r.exprs.length ≤ r₂.exprs.length + 4; omega
  have hG3 : r₃.graph = r.graph ∧ r₃.vertexTrees = r.vertexTrees ∧ r₃.stretches = r.stretches ∧ r₃.q = r.q := by
    rw [hsh3, hsh2, hsh1]; exact ⟨rfl, rfl, rfl, rfl⟩
  -- the last rotation
  obtain ⟨r₄, fm₄, more₄, es₄, Z, cD, hF4, hFo4, hnew4, hunf, hp4, hx4, hm4, he4, hfr4, hnd₄, hne₄, hZ, ht4, hLen, hkeep4, hg4, hbel4, hG4, hZT⟩ :
      ∃ (r₄ : Record) (fm₄ : BVForm) (more₄ : WordProgram) (es₄ : List ENode) (Z : NVal) (cD : ℕ),
      r₄.faces = (r.faces.modify fD (fun f => (f.1, f.2.1, cD))).modify fB (fun f => (f.1, f.2.1, fm₄.node)) ∧
      r₄.forms = (r.forms.filter fun h => h.node ≠ r.contentOf fD).map
        (fun h => if h.node = r.contentOf fB then fm₄ else h) ∧ r.exprs.length ≤ fm₄.node ∧
      r.mgContent i vis ops = r₄.rotBy ops fB l₃ ∧ r₄.program = r.program ++ more₄ ∧ r₄.exprs = r.exprs ++ es₄ ∧
      more₄.length ≤ 2 * (U.length + S.length + DP.length) + 7 ∧ es₄.length ≤ 17 ∧
      FaceRot K Kt letters (fun s b => K.bank s (K.wire b)) r₄ fB fm₄ ∧ (r₄.forms.map BVForm.node).Nodup ∧
      (∀ p < r₄.program.length, r₄.program.word p ≠ []) ∧ (nodeValue K r₄ fm₄.node).AgreeOut Z ∧
      (nodeValue K r₄ fm₄.node).tgt = itemsString r.program l₃ ++ (Uw ++ aw) ∧
      (itemsString r.program l₃ ++ (Uw ++ aw)).length + 2 * (itemsString r.program (S.map r.itemPair)).length =
        (nodeValue K r fmB.node).tgt.length + (nodeValue K r fmD.node).tgt.length ∧
      (∀ j < r.exprs.length, nodeValue K r₄ j = nodeValue K r j) ∧
      K.gen (nodeValue K r₄ fm₄.map).src (nodeValue K r₄ fm₄.map).tgt (nodeValue K r₄ fm₄.map).f ∧
      (∀ e ∈ es₄, e.NodesBelow (r.program ++ more₄).length) ∧
      (r₄.graph = r.graph ∧ r₄.vertexTrees = r.vertexTrees ∧ r₄.stretches = r.stretches ∧ r₄.q = r.q) ∧
      (NVal.rotateOut (itemsString r.program l₃).length Z).AgreeOut
        (NVal.rotateOut (itemsString r.program ((r.mgV i vis).map r.itemPair)).length
          (NVal.closeOut K.A.dim ((itemsString r.program ((r.mgV i vis).map r.itemPair)).length +
              (itemsString r.program ((r.mgU i).map r.itemPair)).length)
            (itemsString r.program ((r.mgS i vis).map r.itemPair)).length
            ((NVal.rotateOut (itemsString r.program ((r.mgU i ++ r.mgS i vis).map r.itemPair)).length
                (nodeValue K r (r.contentOf (r.faceIdx (r.graph.mgKz i))))).tensor
              (NVal.rotateOut (itemsString r.program ((r.mgDiskPre i vis).map r.itemPair)).length
                (nodeValue K r (r.contentOf (r.faceIdx i))))))) := by
    have hSlen : S.length ≤ 1 := by
      rw [hSd]; unfold Record.mgS; split <;> simp
    have hunf0 : r.mgContent i vis ops = (match S with
        | [it] => r₃.mgClose fB (itemsString r.program ((V ++ U).map r.itemPair)).length it.node (r.itemInv it)
        | _ => r₃).rotBy ops fB l₃ := rfl
    have hm1' : more1.length ≤ 2 * (U.length + S.length) := by
      have := hm1; rw [hl₁, List.length_map, List.length_append] at this; exact this
    have hm2' : more2.length ≤ 2 * DP.length := by
      have := hm2; rw [hl₂, List.length_map] at this; exact this
    obtain hS0 | ⟨it, hS1⟩ : S = [] ∨ ∃ it, S = [it] := by
      rcases h : S with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, rfl⟩
      · rw [h] at hSlen; simp at hSlen
    · -- `P` bare
      have hhasP := hsh.s_iff.mp hS0
      have hpk : r.mgPKey i vis = none := by simpa [Record.mgHasP] using hhasP
      have hDP0 : DP = [] := by rw [hDP]; unfold Record.mgDiskPre; rw [hpk]
      have hl₂0 : itemsString r.program l₂ = [] := by rw [hl₂, hDP0]; rfl
      have hDr : Drest = aw := by rw [hDrest, hDP0, hsh.bare hS0, haw]; simp
      have hS0w : itemsString r.program (S.map r.itemPair) = [] := by rw [hS0]; rfl
      refine ⟨r₃, fJ, more1 ++ more2 ++ more3, es1 ++ es2 ++ es3, nodeValue K r₃ fJ.node, fmD2.node, ?_, hfo3,
        hfJnew, ?_, hP3, hX3, ?_, ?_, hfr3,
        hnd₃, hne₃, NVal.AgreeOut.refl _, ?_, ?_, keep3, hgJ, hbelow3, hG3, ?_⟩
      · rw [hfa3, hfa2, hfa1, List.modify_modify_ne _ _ _ hBD, List.modify_modify_eq]; rfl
      · rw [hunf0, hS0]
      · simp only [List.length_append]; omega
      · simp only [List.length_append]; omega
      · rw [hJt, hl₁s, hS0w, hl₂0, hDr]; simp
      · rw [hv1, hcD, hl₁s, hS0w, hDP0, hDr]; simp; omega
      · rw [hS0w, List.length_nil]
        exact (aJ.rotateOut _).trans ((NVal.AgreeOut.closeOut_zero _ _ _).symm.rotateOut _)
    · -- `P` with its crossing
      obtain ⟨κ, p, hpk, hit, post, hrd, hperm⟩ := hsh.far it hS1
      subst hit
      have hpa : post ++ DP = rootItems (r.mgRoot i vis) := eq_of_perm_length_le_one hperm (rootItems_length _)
      have hDr : Drest = r.itemWord ⟨κ, some false, p⟩ ++ post.flatMap r.itemWord := by
        rw [hDrest, hrd, List.drop_left]; simp
      have hSw : itemsString r.program (S.map r.itemPair) = crossWord r.program p (r.itemInv ⟨κ, some true, p⟩) := by
        rw [hS1]; simp [itemsString, Record.itemPair]
      have hcw : r.itemWord ⟨κ, some false, p⟩ =
          WordNode.dualWord (crossWord r.program p (r.itemInv ⟨κ, some true, p⟩)) := rfl
      have hplt : p < r.program.length := hitB ⟨κ, some true, p⟩ (by rw [hreadB, hS1]; simp)
      set Y₁ := itemsString r.program ((V ++ U).map r.itemPair) with hY₁
      have hY₁e : Y₁ = itemsString r.program l₃ ++ Uw := by
        rw [hY₁, List.map_append, itemsString_append_mg, hl₃, itemsString_itemPair r U]
      set inv := r.itemInv ⟨κ, some true, p⟩ with hinv
      have hXc : crossWord r₃.program p inv = crossWord r.program p inv := by
        rw [hP3]; exact crossWord_append_prog _ _ hplt _
      have hl₂w : itemsString r.program l₂ = DP.flatMap r.itemWord := by rw [hl₂, itemsString_itemPair]
      have hv4 : (nodeValue K r₃ fJ.node).tgt = Y₁ ++ ((crossWord r₃.program p inv ++
          WordNode.dualWord (crossWord r₃.program p inv)) ++ aw) := by
        rw [hJt, hXc, hY₁e, hl₁s, hSw, hDr, hl₂w, haw, ← hpa, hcw]
        simp [List.flatMap_append]
      have hp3' : p < r₃.program.length := by rw [hP3, List.length_append]; omega
      obtain ⟨more4, es4, hsh4, hfr4, hv4', hkeep4, hm4, he4, hne4, hgen4, hbel4⟩ :=
        Record.mgClose_spec hK hdim PL M hfr3 hnd₃ hne₃ hp3' inv hv4
      set r₄ := r₃.mgClose fB Y₁.length p inv with hr₄
      have hnd₄ : (r₄.forms.map BVForm.node).Nodup := by
        rw [hsh4]
        refine nodup_map_ite_form hnd₃ _ (Or.inr fun g hg => ?_)
        have := hfr3.nodes g hg
        show g.node ≠ r₃.exprs.length + 1; omega
      have e1 : Y₁.length = (itemsString r.program l₃).length + (itemsString r.program (U.map r.itemPair)).length := by
        rw [hY₁e, List.length_append, itemsString_itemPair r U]
      have e2 : (crossWord r₃.program p inv).length = (itemsString r.program (S.map r.itemPair)).length := by
        rw [hXc, hSw]
      refine ⟨r₄, mgCForm r₃ fJ, more1 ++ more2 ++ more3 ++ more4, es1 ++ es2 ++ es3 ++ es4,
        NVal.closeOut K.A.dim Y₁.length (crossWord r₃.program p inv).length (nodeValue K r₃ fJ.node), fmD2.node, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, hfr4, hnd₄, ?_, NVal.AgreeOut.of_eq hv4', ?_, ?_, fun j hj => ?_, hgen4 hgJ, ?_, ?_, ?_⟩
      · have hfa4 : r₄.faces = r₃.faces.modify fB (fun f => (f.1, f.2.1, (mgCForm r₃ fJ).node)) := by rw [hsh4]; rfl
        rw [hfa4, hfa3, hfa2, hfa1, List.modify_modify_ne _ _ _ hBD, List.modify_modify_eq, List.modify_modify_eq]; rfl
      · have e : r₄.forms = r₃.forms.map fun g => if g.node = fJ.node then mgCForm r₃ fJ else g := by
          rw [hsh4]
        rw [e, hfo3]
        refine forms_chain_rot _ _ _ _ fun g hg _ => ?_
        have := hfrB.nodes g (List.mem_filter.mp hg).1; omega
      · show r.exprs.length ≤ r₃.exprs.length + 1; omega
      · rw [hunf0, hS1]
      · rw [hsh4]; simp [hP3]
      · rw [hsh4]; simp [hX3]
      · simp only [List.length_append]; omega
      · simp only [List.length_append]; omega
      · rw [hsh4]; exact hne4 |> fun h q hq => h q hq
      · show (nodeValue K r₄ (r₃.exprs.length + 1)).tgt = _
        rw [hv4', closeOut_tgt_mg _ _ hv4, hY₁e, List.append_assoc]
      · rw [hv1, hcD, hl₁s, hSw, hDr, hcw, haw, ← hpa]; simp [length_dualWord']; omega
      · rw [hkeep4 j (by rw [hX3, List.length_append]; omega), keep3 j hj]
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact ENode.nodesBelow_mono (by simp) e (hbelow3 e he)
        · have := hbel4 e he; rw [hP3] at this; simpa using this
      · rw [hsh4]; exact hG3
      · rw [← e1, ← e2]
        have hlen : Y₁.length + 2 * (crossWord r₃.program p inv).length ≤ (nodeValue K r₃ fJ.node).tgt.length := by
          rw [hv4]; simp [length_dualWord']; omega
        exact (aJ.closeOut K.A.dim hlen).rotateOut _
  have hl₃' : ∀ x ∈ l₃, x.1 < r₄.program.length := fun x hx => by
    rw [hp4, List.length_append]; have := hl₃lt x hx; omega
  have hs₃ : itemsString r₄.program l₃ = itemsString r.program l₃ := by
    rw [hp4]; exact itemsString_append_prog _ _ _ hl₃lt
  have hv5 : (nodeValue K r₄ fm₄.node).tgt = itemsString r₄.program l₃ ++ (Uw ++ aw) := by rw [ht4, hs₃]
  obtain ⟨fm5, more5, es5, hsh5, hfr5, hn5, hsrc5, htgt5, hf5, hkeep5, hm5, he5, hne5, hgen5, hnew5, hbel5⟩ :=
    Record.rotBy_spec hK hdim PL ops M hfr4 hnd₄ hne₄ hl₃' hv5
  have hp5 : (r₄.rotBy ops fB l₃).program = r.program ++ (more₄ ++ more5) := by rw [hsh5]; simp [hp4]
  have hx5 : (r₄.rotBy ops fB l₃).exprs = r.exprs ++ (es₄ ++ es5) := by rw [hsh5]; simp [hx4]
  have hx4l : r₄.exprs.length = r.exprs.length + es₄.length := by rw [hx4, List.length_append]
  have hl3len : l₃.length = V.length := by rw [hl₃, List.length_map]
  rw [hunf]
  refine ⟨fm5, more₄ ++ more5, es₄ ++ es5, hp5, hx5, ?_, ?_, hfr5, hn5, ?_, ?_, ?_, fun j hj => ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, cD, ?_⟩
  · simp only [List.length_append]; rw [hl3len] at hm5; omega
  · simp only [List.length_append]; omega
  · have a5 := agree_of_rot hsrc5 hv5 htgt5 hf5
    rw [hs₃] at a5
    exact a5.trans ((hZ.rotateOut _).trans hZT)
  · rw [htgt5, hs₃, hl₃, itemsString_itemPair]; simp [hUw, haw, List.flatMap_append]
  · rw [htgt5, hs₃, ← hnB, ← hnD, ← hLen]; simp; omega
  · rw [hkeep5 j (by omega), hkeep4 j hj]
  · exact hgen5 hbl hg4
  · intro p hp; rw [← hp5] at hp ⊢; rw [hsh5] at hp ⊢; exact hne5 p (by simpa [hp4] using hp) |> fun h => by
      simpa [hp4] using h
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact ENode.nodesBelow_mono (by simp) e (hbel4 e he)
    · have := hbel5 e he; rw [hp4] at this; simpa using this
  · rw [hsh5]; exact hG4.1
  · rw [hsh5]; exact hG4.2.1
  · rw [hsh5]; exact hG4.2.2.1
  · rw [hsh5]; exact hG4.2.2.2
  · have e : (r₄.rotBy ops fB l₃).forms = r₄.forms.map fun g => if g.node = fm₄.node then fm5 else g := by
      rw [hsh5]
    rw [e, hFo4]
    refine forms_chain_rot _ _ _ _ fun g hg _ => ?_
    have := hfrB.nodes g (List.mem_filter.mp hg).1; omega
  · rcases hnew5 with h | h
    · rw [h]; exact hnew4
    · omega
  · rw [hsh5]; simp only; rw [hF4, List.modify_modify_eq]; rfl

end SymPlGH.Paper.Section14Record
