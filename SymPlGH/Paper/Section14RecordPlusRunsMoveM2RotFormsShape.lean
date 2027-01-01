module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotContent
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvContents
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The stored forms of the view of the rotated record (Lemma 14.8, Lemma 14.23)

When the content of the white face around `z` is rotated (`m2Wrap`), the view of the rotated record
(`Record.m2RotView`) is, against the record with the grown program (`Record.m2RotGrow`), the record with the five
nodes of the rotation after the old expressions and the form of the old content replaced by the rotated form
(`rotateForm`); the other forms stay, the old nodes expand as before, the content of the white face expands to the
rotation of the old content, and the shared leaves among the old nodes of the program are those before
(`m2Rot_formShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData}

/-- **The view of a rotated record against the record before**, for its stored forms: the program, the five nodes
of the rotation of the node of the form `fm` across the node `p`, the forms with the form of `fm.node` replaced by the
rotated form, the contents, the shared leaves among the old nodes, the expansions of the old nodes and of the rotated
content. -/
structure Record.RotFormShape (Cat : PlusCatalogue P) {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (s V : Record) (fi : ℕ)
    (fm : BVForm) (p : ℕ) : Prop where
  prog : V.program = s.program
  exprs : V.exprs = s.exprs ++ rotateNodes ops s fm p (s.program.word p).length
  plen : p < s.program.length
  kpos : 0 < (s.program.word p).length
  forms : V.forms = s.forms.map fun h => if h.node = fm.node then rotateForm ops s fm p else h
  mem : fm ∈ s.forms
  hfi : fi < s.faces.length
  len : V.faces.length = s.faces.length
  contentW : Record.faceContent s fi = fm.node
  contentV : Record.faceContent V fi = s.exprs.length + 4
  contentO : ∀ f, f ≠ fi → Record.faceContent V f = Record.faceContent s f
  shared : ∀ q < s.program.length, Record.SharedLeaf K V q ↔ Record.SharedLeaf K s q
  tagged : ∀ c < s.exprs.length, Record.nodeTagged Cat K V c = Record.nodeTagged Cat K s c
  tagW : ∃ Y C : List (ℕ × Bool),
    Record.nodeTagged Cat K V (s.exprs.length + 4) = Cat.rotE s.program (Record.nodeTagged Cat K s fm.node) Y C
  grow : Record.GrowInv K s
  ext : s.Extends V
  legs : ∃ S T : List Item, s.exprLegs K fm.node = some ([], T) ∧ s.exprLegs K fm.map = some (S, T)
  legsV : ∀ c < s.exprs.length, V.exprLegs K c = s.exprLegs K c

section Stage

variable (Cat : PlusCatalogue P) {K : RecordKit} {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The view of the rotated record against the record with the grown program**, for the stored forms. -/
theorem m2Rot_formShape (hrot : ops.rotInv = true) (hI : RunInv K r) (hFS : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hw : r.m2Wrap d = true)
    (hCat : Cat.FlatRename) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hcovs : Record.Covered Cat K (r.m2RotGrow d)) :
    ∃ (fm : BVForm) (p : ℕ),
      Record.RotFormShape Cat ops (r.m2RotGrow d) (r.m2RotView ops d) (r.m2WhiteIdx d) fm p ∧
        (r.m2RotView ops d).WellTyped K ∧
        (Cat.RotCovered K ops → Record.Covered Cat K (r.m2RotView ops d)) ∧
        (∀ c < r.exprs.length, (r.m2RotGrow d).exprLegs K c = r.exprLegs K c) ∧
        (∀ q < (r.m2RotView ops d).program.length, MagicBlocks.OnWord letters ((r.m2RotView ops d).program.word q)) ∧
        ∀ q < (r.m2RotView ops d).program.length, (r.m2RotView ops d).program.word q ≠ [] := by
  have hon' := m2RotStage_progOn (d := d) ops hI hon
  obtain ⟨fm, p, its, hfm, hfn, hfiL, hget, hpeq, hp, hVprog, hVex, hVfaces, hVvt, hVst, -, hlegc, -, hwT, -, -,
    -, -, -⟩ := m2Rot_setup ops hrot hI hFS hK hdim PL MC hbank hon' hw
  set s := r.m2RotGrow d with hsdef
  set V := r.m2RotView ops d with hVdef
  set fi := r.m2WhiteIdx d
  set W := r.m2White d
  set n := r.exprs.length
  set T₁ := (its.take (r.m2RotPre d).length).flatten
  set T₂ := (its.drop (r.m2RotPre d).length).flatten
  have hl : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := m2RotItems_below hI
  obtain ⟨hB', ⟨more, hmore⟩, -, -⟩ := m2RotDual_spec hI.backward (m2RotItems_ne hw) hl
  have hsp : s.program = r.program ++ more := hmore
  have hEs : r.Extends s := ⟨⟨more, hsp⟩, ⟨[], by simp [hsdef, Record.m2RotGrow]⟩⟩
  have hTs : s.WellTyped K := wellTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ hEs
    (fun i h₁ h₂ => by simp [hsdef, Record.m2RotGrow] at h₂; omega)
  have hbelow : ∀ e ∈ s.exprs, e.NodesBelow s.program.length := fun e he =>
    ENode.nodesBelow_mono (by rw [hsp, List.length_append]; omega) e (hI.exprsBelow e he)
  have hEBs : s.ExprsBackward := hI.exprBackward
  have hBs : Backward s.program := hB'
  have hEV : s.Extends V := ⟨⟨[], by rw [hVprog]; simp [hsdef, Record.m2RotGrow]⟩, ⟨_, hVex⟩⟩
  have hErV : r.Extends V := ⟨⟨more, by rw [hVprog]; exact hmore⟩, ⟨_, hVex⟩⟩
  have hc0 : fm.node < n := (form_lt hI.toCore hfm).1
  have hWfi : r.faces[fi] = W := by
    have := List.getElem?_eq_getElem hfiL; rw [hget] at this; exact (Option.some.inj this).symm
  -- the contents
  have hfcO : ∀ f, f ≠ fi → Record.faceContent V f = Record.faceContent s f := by
    intro f hf
    unfold Record.faceContent; rw [hVfaces, getD_modify_of_ne _ _ _ _ _ hf]; rfl
  have hfcW : Record.faceContent V fi = n + 4 := by
    unfold Record.faceContent; rw [hVfaces, getD_modify_self _ _ _ _ hfiL]
  have hfcsW : Record.faceContent s fi = fm.node := by
    show (r.faces.getD fi ([], [], 0)).2.2 = fm.node
    rw [List.getD_eq_getElem _ _ hfiL, hWfi, hfn]
  have hgrow : ∀ c < n, Record.nodeTagged Cat K V c = Record.nodeTagged Cat K s c := fun c hc =>
    nodeTagged_grow_same Cat K hCat hK hBs hTs hbelow hEBs hcovs hVprog ⟨_, hVex⟩ hc
  have hlsr : ∀ c < n, s.exprLegs K c = r.exprLegs K c := fun c hc =>
    exprLegs_extend hK hEs hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) c hc
  have hlVr : ∀ c < n, V.exprLegs K c = r.exprLegs K c := fun c hc =>
    exprLegs_extend hK hErV hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) c hc
  have hlegs : s.exprLegs K fm.node = some ([], T₁ ++ T₂) := by rw [hlsr _ hc0]; exact hlegc
  -- the map of the form
  obtain ⟨S, tgt, hl1, hl2⟩ := hI.formItems fm hfm
  rw [hlegc] at hl1
  cases hl1
  have hfml : fm.map < n := (form_lt hI.toCore hfm).2
  have hmS : s.exprLegs K fm.map = some (S, T₁ ++ T₂) := by rw [hlsr _ hfml]; exact hl2
  -- the items of the white content
  obtain ⟨srcW, tgtW, heW, -, -, honW⟩ := hI.typed _ hc0
  rw [hlegc] at heW
  cases heW
  have hin : ∀ it ∈ T₁ ++ T₂, it.InProgram r.program := fun it hit => honW it (by simpa using hit)
  have hin₁ : ∀ it ∈ T₁, it.InProgram r.program := fun it hit => hin it (List.mem_append_left _ hit)
  have hT₁V : itemsWord V.program T₁ = itemsWord r.program T₁ := by
    rw [hVprog, show (r.m2RotDual d).2 = r.program ++ more from hmore]; exact itemsWord_append_prog _ _ _ hin₁
  have hneT : ∀ it ∈ T₁, it.word V.program ≠ [] := by
    intro it hit
    rw [hVprog, show (r.m2RotDual d).2 = r.program ++ more from hmore, Item.word_append _ _ _ (hin₁ it hit)]
    exact item_word_ne_m2r hI.wordsNonempty (hin₁ it hit)
  have hkk : ((r.m2RotDual d).2.word p).length = (itemsWord V.program T₁).length := by
    rw [hT₁V, hwT, length_dualWord']
  have hsplit : splitItems V.program ((r.m2RotDual d).2.word p).length (T₁ ++ T₂) = some (T₁, T₂) := by
    rw [hkk]; exact splitItems_of_append _ T₁ T₂ hneT
  -- the expansion of the white content
  obtain ⟨X, hX⟩ := Record.plusFrom_some (hWL _) (hOW _) hTs hcovs hlegs
  have hXs : Record.nodeTagged Cat K s fm.node = X := by unfold Record.nodeTagged; rw [hX]; rfl
  have hXV : (Cat.plusFrom V.program (Cat.legTag V.program) K (V.exprLegs K) 0 [] V.exprs).getD fm.node none =
      some X := by
    rw [plusFrom_extendOf hCat hK hBs hTs hbelow hEBs hcovs hEV hc0, hX]
    have e : extRen Cat s V = fun a => a := by
      funext a; show Cat.plusRen s.program V.program a = a; rw [hVprog]; exact plusRen_self Cat _ a
    rw [e]; simp [renameP_self]
  have hiV : n + 4 < V.exprs.length := by rw [hVex, List.length_append]; simp [rotateNodes, n]
  have heV : V.exprs[n + 4] = .rotate fm.node ((r.m2RotDual d).2.word p).length := by
    have : V.exprs[n + 4]? = some (.rotate fm.node ((r.m2RotDual d).2.word p).length) := by
      rw [hVex, List.getElem?_append_right (by simp [n])]; simp [rotateNodes, n]
    exact (List.getElem?_eq_some_iff.mp this).2
  obtain ⟨hrotT, -⟩ := nodeTagged_rotate Cat K V hiV heV (by omega) (by rw [hlVr _ hc0]; exact hlegc) hsplit hXV
  -- the items of the faces
  have hpre : ∀ it ∈ r.m2RotPre d ++ r.m2RotPost d, it.node < r.program.length := by
    intro it hit
    rw [← m2White_reading] at hit
    have hm := m2White_mem hw
    have hit' : it ∈ r.allItems := by
      unfold Record.faceReading at hit
      exact List.mem_flatMap.mpr ⟨_, hm, (List.reverse_perm _).flatten.subset hit⟩
    obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
    exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
  have hall : (V.allItems).Perm s.allItems := by
    show ((V.faces).flatMap fun f => f.2.1.flatten).Perm (r.faces.flatMap fun f => f.2.1.flatten)
    rw [hVfaces, List.modify_eq_take_cons_drop hfiL]
    conv_rhs => rw [← List.take_append_drop fi r.faces, ← List.getElem_cons_drop hfiL]
    simp only [List.flatMap_append, List.flatMap_cons]
    exact List.Perm.append_left _ (List.Perm.append_right _ (List.rotate_perm _ _).flatten)
  have hcrV : Record.crossingItems V = Record.crossingItems s := by
    unfold Record.crossingItems Record.trees; rw [hVvt, hVst]; rfl
  have hroV : Record.readoutItems V = Record.readoutItems s := by
    unfold Record.readoutItems Record.trees; rw [hVvt, hVst]; rfl
  have hitemN : ∀ x, x ∈ Record.itemNodes V ↔ x ∈ Record.itemNodes s := by
    intro x
    unfold Record.itemNodes
    rw [hcrV, hroV]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro ((⟨it, hit, rfl⟩ | h) | h)
      · exact .inl (.inl ⟨it, hall.subset hit, rfl⟩)
      · exact .inl (.inr h)
      · exact .inr h
    · rintro ((⟨it, hit, rfl⟩ | h) | h)
      · exact .inl (.inl ⟨it, hall.symm.subset hit, rfl⟩)
      · exact .inl (.inr h)
      · exact .inr h
  -- the new port reaches only what the items read first reach
  set lI := (r.m2RotItems d).reverse.map fun x => (x.1, !x.2) with hlI
  have hlI' : ∀ x ∈ lI, x.1 < r.program.length := by
    intro x hx
    simp only [hlI, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hl y hy
  have hkpos : 0 < ((r.m2RotDual d).2.word p).length :=
    List.length_pos_iff.mpr (words_ne_pushAll hI.backward hI.wordsNonempty lI hlI' p hp)
  obtain ⟨P₀, hP₀⟩ : ∃ P₀, (pushAll r.program lI).1 = some P₀ := by
    have hne : lI ≠ [] := by
      simp only [hlI, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]; exact m2RotItems_ne hw
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    rw [hx]; exact ⟨_, rfl⟩
  have hpP : p = P₀ := by rw [hpeq]; show (pushAll r.program lI).1.getD 0 = P₀; rw [hP₀]; rfl
  have hshared : ∀ q < s.program.length, Record.SharedLeaf K V q ↔ Record.SharedLeaf K s q := by
    intro q _
    refine sharedLeaf_congr_roots (by rw [hVprog]; rfl) fun hbk => ?_
    obtain ⟨c, o, hco, -⟩ := hbk
    constructor
    · rintro ⟨p', hp', hr⟩
      rw [hVprog] at hr
      unfold Record.roots at hp' ⊢
      rw [hVex, List.flatMap_append] at hp'
      simp only [List.mem_append] at hp'
      rcases hp' with h1 | h1 | h1
      · exact ⟨p', List.mem_append_left _ ((hitemN p').mp h1), hr⟩
      · exact ⟨p', List.mem_append_right _ h1, hr⟩
      · rw [portRoots_rotateNodes ops _ fm p _ p' h1, hpP] at hr
        have hq : q < r.program.length := by
          by_contra hq
          exact pushAll_not_letter lI q (by omega) c o hco
        obtain ⟨x, hx, hrx⟩ := pushAll_reach hI.backward lI hlI' P₀ hP₀ q hq hr
        simp only [hlI, List.mem_map, List.mem_reverse] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [m2RotItems_eq, List.mem_map] at hy
        obtain ⟨it, hit, rfl⟩ := hy
        have hitA : it ∈ s.allItems := by
          have : it ∈ Record.faceReading (r.m2White d) := by rw [m2White_reading]; exact List.mem_append_left _ hit
          unfold Record.faceReading at this
          exact List.mem_flatMap.mpr ⟨_, m2White_mem hw, (List.reverse_perm _).flatten.subset this⟩
        refine ⟨it.node, List.mem_append_left _ ?_, ?_⟩
        · unfold Record.itemNodes
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨it, hitA, rfl⟩))
        · show ProgReach s.program it.node q
          rw [hsp]
          exact (progReach_append hI.backward more (hpre it (List.mem_append_left _ hit))).mpr hrx
    · rintro ⟨p', hp', hr⟩
      refine ⟨p', ?_, by rw [hVprog]; exact hr⟩
      unfold Record.roots at hp' ⊢
      rw [hVex, List.flatMap_append]
      simp only [List.mem_append] at hp' ⊢
      rcases hp' with h1 | h1
      · exact .inl ((hitemN p').mpr h1)
      · exact .inr (.inl h1)
  -- the stored form found at the white content, and the forms of the view
  have hfo : s.formOfNode (s.contentOf fi) = some fm := by
    have hsm : (s.forms.find? fun g => decide (g.node = fm.node)).isSome := by
      rw [List.find?_isSome]; exact ⟨fm, hfm, by simp⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hsm
    have hgm : g ∈ r.forms := List.mem_of_find?_eq_some hg
    have hgn : g.node = fm.node := by simpa using List.find?_some hg
    have e : g = fm := List.inj_on_of_nodup_map hI.formsNodup.1 hgm hfm hgn
    have hc : s.contentOf fi = fm.node := hfcsW
    unfold Record.formOfNode
    rw [hc, hg, e]
  have hst : m2RotStage ops r d = s.rotFace ops fi p (s.program.word p).length := by
    simp only [m2RotStage, hw, ↓reduceIte]; rw [hpeq]; rfl
  have hVst' : V = (m2RotStage ops r d).rotDarts fi ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))) := by
    show r.m2RotView ops d = _
    unfold Record.m2RotView; rw [if_pos hw]
  have hforms : V.forms = s.forms.map fun h => if h.node = fm.node then rotateForm ops s fm p else h := by
    have h1 : V.forms = (m2RotStage ops r d).forms := by rw [hVst']; rfl
    rw [h1, hst]
    unfold Record.rotFace
    rw [hfo]
    simp only [Record.setForm, Record.setContent, Record.pushExprs_forms]
  -- the invariants of the record with the grown program
  have hGs : Record.GrowInv K s := by
    have hS := hI.stageInv hon
    exact ⟨hBs, hTs, hbelow, hEBs, fun t ht => RTree.nodesBelow_mono (by rw [hsp, List.length_append]; omega) t
      (hI.treesBelow t ht), hI.itemsOfTrees, fun f hf => contentItems_extend hS hK hEs hf⟩
  -- the view is well typed and covered
  have hTV : V.WellTyped K := by
    have h := (m2RotStage_runInvCore ops hrot hI hFS hK hdim PL MC hbank hon').1.typed
    rw [hVst']; exact h
  have hCV : Cat.RotCovered K ops → Record.Covered Cat K V := by
    intro hrc
    have hon_p : MagicBlocks.OnWord letters (s.program.word p) := by
      have h := hon' p (by rw [hst, rotFace_program]; exact hp)
      rwa [hst, rotFace_program] at h
    have hc := rotFace_covered ops hrc hcovs fi p (s.program.word p).length hp hon_p (fun g hg =>
      ⟨fun b hb => (hI.formsInBanks g (List.mem_of_find?_eq_some hg)).1 b hb,
        fun b hb => (hI.formsInBanks g (List.mem_of_find?_eq_some hg)).2 b hb⟩)
    rw [hVst', hst]; exact hc
  have honV : ∀ q < V.program.length, MagicBlocks.OnWord letters (V.program.word q) := by
    rw [hVst']; exact hon'
  have hneV : ∀ q < V.program.length, V.program.word q ≠ [] := by
    have h := (m2RotStage_runInvCore ops hrot hI hFS hK hdim PL MC hbank hon').1.wordsNonempty
    rw [hVst']; exact h
  refine ⟨fm, p, ⟨hVprog, hVex, hp, hkpos, hforms, hfm, hfiL, by rw [hVfaces, List.length_modify]; rfl, hfcsW, hfcW,
    hfcO, hshared, hgrow, ⟨Cat.ports V.program T₁, Cat.ports V.program T₂, ?_⟩, hGs, hEV, ⟨S, T₁ ++ T₂, hlegs, hmS⟩,
    fun c hc => by rw [hlVr c hc, hlsr c hc]⟩, hTV, hCV, hlsr, honV, hneV⟩
  show Record.nodeTagged Cat K V (n + 4) = _
  rw [hrotT, hXs, hVprog]
  rfl

end Stage

end SymPlGH.Paper.Section14Record
