module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsClose
public import SymPlGH.Paper.Section14RecordMoveShadedExtends

/-!
# The scratch record of the merged content (proof of Lemma 14.23, `Boxes`)

The scratch record of the merged content (`Record.sbScratch`) holds the two faces across the bigon with the forms of
their contents. For a record of the run with sound forms and a program of listed letters, each of the two faces keeps
the invariants of a rotated face, with the form of its content found for it and no other form of its node
(`sbScratch_faceRot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- The banks of the forms of a record kit, read on the wire types. -/
abbrev kbank (K : RecordKit) : Bool → ℕ → Prop := fun s b => K.bank s (K.wire b)

/-- The generated maps of a record kit. -/
abbrev kgen (K : RecordKit) : NVal → Prop := fun v => K.gen v.src v.tgt v.f

/-- **The map of a form of a record of the run has the string of its node.** -/
theorem RunInv.form_mapTgt {r : Record} (hI : RunInv K r) {fm : BVForm} (hfm : fm ∈ r.forms)
    (hn : fm.node < r.exprs.length) (hm : fm.map < r.exprs.length) :
    (nodeValue K r fm.map).tgt = (nodeValue K r fm.node).tgt := by
  obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems fm hfm
  obtain ⟨s₁, t₁, e₁, -, w₁, -⟩ := hI.typed fm.node hn
  obtain ⟨s₂, t₂, e₂, -, w₂, -⟩ := hI.typed fm.map hm
  rw [h₁] at e₁; rw [h₂] at e₂
  simp only [Option.some.injEq, Prod.mk.injEq] at e₁ e₂
  rw [← w₁, ← w₂, ← e₁.2, ← e₂.2]

variable {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The forms after rotations of one face past items**: the form of its content replaced by the new form. -/
theorem rotItems_forms (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) (fi : ℕ) :
    ∀ (its : List Item) (s : Record) (fm : BVForm), FaceRot K Kt letters bank s fi fm →
      (∀ x ∈ s.forms, x.node = fm.node → x = fm) →
      (∀ it ∈ its, it.InProgram s.program) → (∀ it ∈ its, ∀ a, it = .wire a → a.1 ∈ letters) →
      (∃ R, (nodeValue K s fm.node).tgt = itemsWord s.program its ++ R) →
      ∃ fm', FaceRot K Kt letters bank (Record.rotItems ops fi its s) fi fm' ∧
        (Record.rotItems ops fi its s).forms = s.forms.map (fun h => if h.node = fm.node then fm' else h) ∧
        (fm'.node = fm.node ∨ s.exprs.length ≤ fm'.node)
  | [], s, fm, hr, hu, _, _, _ => ⟨fm, hr, by
      show s.forms = _
      conv_lhs => rw [← List.map_id s.forms]
      exact List.map_congr_left fun h hh => by
        split
        · next e => exact hu h hh e
        · rfl, .inl rfl⟩
  | it :: its, s, fm, hr, hu, hin, hwire, ⟨R, hv⟩ => by
    have hin₀ : it.InProgram s.program := hin it List.mem_cons_self
    have hw₀ : ∀ a, it = .wire a → a.1 ∈ letters := hwire it List.mem_cons_self
    have hv₀ : (nodeValue K s fm.node).tgt = it.word s.program ++ (itemsWord s.program its ++ R) := by
      rw [hv]; simp [itemsWord, List.append_assoc]
    have hJ₀ : (nodeValue K s fm.map).tgt = it.word s.program ++ (itemsWord s.program its ++ R) := by
      rw [hr.mapTgt, hv₀]
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, ⟨more, hmore, h₇⟩, h₈, h₉, h₁₀⟩ :=
      Record.rotItemFace_spec hK hdim PL ops M hr.backward hr.below hr.on hr.face hr.form hr.mem hr.nodes hr.sound
        hr.right hr.left hin₀ hw₀ hv₀ hJ₀
    have hmt := Record.rotItemFace_mapTgt hK hdim PL ops M hr.backward hr.below hr.on hr.face hr.form hr.mem hr.nodes
      hr.sound hr.right hr.left hin₀ hw₀ hv₀ hJ₀
    obtain ⟨pB, pE, pO, -, -⟩ := Record.rotItemFace_prog ops hr.backward hr.below hr.on fi hin₀ hw₀
    set s₁ := s.rotItemFace ops fi it with hs₁
    set g₁ := rotItemForm ops s.exprs.length fm (it.word s.program) with hg₁
    have hnode : fm.node = s.contentOf fi := by have := List.find?_some hr.form; simpa using this
    have hgm : g₁ ∈ s₁.forms := by
      rw [h₈]; exact List.mem_map.mpr ⟨fm, hr.mem, by simp⟩
    have hr₁ : FaceRot K Kt letters bank s₁ fi g₁ := by
      refine ⟨pB, pE, pO, by rw [h₉, List.length_modify]; exact hr.face, by rw [h₁]; exact h₂, hgm, ?_, h₃,
        optBank_rotWire ops (onWord_item_dual hr.on hin₀ hw₀) hr.right,
        optBank_rotWire ops (onWord_item_dual hr.on hin₀ hw₀) hr.left, hmt⟩
      intro h hh
      rw [h₈] at hh
      obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
      have := hr.nodes h' hh'
      split <;> simp [hg₁, rotItemForm] <;> omega
    have hin₁ : ∀ it' ∈ its, it'.InProgram s₁.program := fun it' h' => by
      rw [h₇]; exact (hin it' (List.mem_cons_of_mem _ h')).append more
    have hws : itemsWord s₁.program its = itemsWord s.program its := by
      rw [h₇]; exact itemsWord_append_prog _ _ _ fun it' h' => hin it' (List.mem_cons_of_mem _ h')
    have hv₁ : (nodeValue K s₁ g₁.node).tgt = itemsWord s₁.program its ++ (R ++ it.word s.program) := by
      show (nodeValue K s₁ (s.exprs.length + 4)).tgt = _
      rw [h₄, ← hnode]
      simp only [NVal.rotateOut]
      rw [hv₀, List.drop_left, List.take_left, hws, List.append_assoc]
    have hu₁ : ∀ x ∈ s₁.forms, x.node = g₁.node → x = g₁ := by
      intro x hx hxn
      rw [h₈] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      split at hxn
      · next e => simp [e]
      · have := hr.nodes y hy
        simp [hg₁, rotItemForm] at hxn; omega
    obtain ⟨fm', hr', hf', hn'⟩ := rotItems_forms hK hdim PL ops M fi its s₁ g₁ hr₁ hu₁ hin₁
      (fun it' h' => hwire it' (List.mem_cons_of_mem _ h')) ⟨R ++ it.word s.program, hv₁⟩
    refine ⟨fm', hr', ?_, .inr ?_⟩
    · show (Record.rotItems ops fi its s₁).forms = _
      rw [hf', h₈, List.map_map]
      refine List.map_congr_left fun h hh => ?_
      have := hr.nodes h hh
      simp only [Function.comp_apply]
      by_cases e : h.node = fm.node
      · rw [_root_.if_pos e, _root_.if_pos e, _root_.if_pos (show g₁.node = g₁.node from rfl)]
      · rw [_root_.if_neg e, _root_.if_neg e, _root_.if_neg (show h.node ≠ g₁.node by simp [hg₁, rotItemForm]; omega)]
    · have := hr₁.nodes g₁ hgm
      rcases hn' with h | h
      · rw [h]; show s.exprs.length ≤ s.exprs.length + 4; omega
      · rw [h₆] at h; omega

theorem FaceRot.unique {s : Record} {fi : ℕ} {a b : BVForm} (ha : FaceRot K Kt letters bank s fi a)
    (hb : FaceRot K Kt letters bank s fi b) : a = b := by
  have := ha.form.symm.trans hb.form
  simpa using this

/-- **A form replaced by a new one stays alone at its node**, the new node being the old one or above all nodes. -/
theorem uniq_map_replace {l : List BVForm} {fm new : BVForm} (hu : ∀ x ∈ l, x.node = fm.node → x = fm)
    (hnew : new.node = fm.node ∨ ∀ y ∈ l, y.node < new.node) :
    ∀ x ∈ l.map (fun h => if h.node = fm.node then new else h), x.node = new.node → x = new := by
  intro x hx hxn
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split at hxn
  · simp_all
  · rcases hnew with e | e
    · rename_i hne; exact absurd (hxn.trans e) hne
    · have := e y hy; omega

/-- **The form of a wrapped content stays alone at its node.** -/
theorem sbWrap_uniq (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {fi : ℕ} (o : Option ℕ)
    {s : Record} {fm : BVForm} (hr : FaceRot K Kt letters bank s fi fm) (hu : ∀ x ∈ s.forms, x.node = fm.node → x = fm)
    (hP : ∀ p, o = some p → p < s.program.length) {fm' : BVForm}
    (hr' : FaceRot K Kt letters bank (Record.sbWrap ops fi o s) fi fm') :
    ∀ x ∈ (Record.sbWrap ops fi o s).forms, x.node = fm'.node → x = fm' := by
  cases o with
  | none =>
    have := FaceRot.unique hr hr'
    subst this
    exact hu
  | some p =>
    have hp := hP p rfl
    obtain ⟨hc, -, hc₂, -, hc₄, hc₅, -, hc₇⟩ := cupFace_faceRot_sb hdim PL hr hp (Nat.zero_le _)
    set s₁ := s.cupFace p fi 0
    set fm₁ : BVForm := ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩
    have hu₁ : ∀ x ∈ s₁.forms, x.node = fm₁.node → x = fm₁ := by
      rw [hc₇]; exact uniq_map_replace hu (.inr fun y hy => by have := hr.nodes y hy; simp [fm₁]; omega)
    have hin : ∀ it ∈ [Item.node p false], it.InProgram s₁.program := by
      intro it hit
      simp only [List.mem_singleton] at hit
      subst hit
      show p < s₁.program.length
      rw [hc₅]; exact hp
    have hw : ∀ it ∈ [Item.node p false], ∀ a, it = .wire a → a.1 ∈ letters := by
      intro it hit a ha; simp only [List.mem_singleton] at hit; subst hit; cases ha
    have hpre : ∃ R, (nodeValue K s₁ fm₁.node).tgt = itemsWord s₁.program [Item.node p false] ++ R := by
      refine ⟨WordNode.dualWord (s.program.word p) ++ (nodeValue K s fm.node).tgt, ?_⟩
      show (nodeValue K s₁ (s.exprs.length + 1)).tgt = _
      rw [hc₂]
      simp [NVal.insertOut, NVal.cupOf, itemsWord, Item.word, hc₅]
    obtain ⟨fm₂, hr₂, hf₂, hn₂⟩ := rotItems_forms hK hdim PL ops M fi [Item.node p false] s₁ fm₁ hc hu₁ hin hw hpre
    have e : fm₂ = fm' := FaceRot.unique hr₂ hr'
    subst e
    show ∀ x ∈ (Record.rotItems ops fi [Item.node p false] s₁).forms, _
    rw [hf₂]
    refine uniq_map_replace hu₁ ?_
    rcases hn₂ with h | h
    · exact .inl h
    · exact .inr fun y hy => by have := hc.nodes y hy; omega

variable (r : Record) (d : ℕ)

/-- **A face of the scratch record keeps the invariants of a rotated face**, with the form of its content in the
record, no other form being of its node. -/
theorem sbScratch_faceRot (hK : K.DetachedLocal) (hI : RunInv K r) (hfs : r.FormsSound K Kt)
    (hon : ∀ p < (r.sb d).program.length, MagicBlocks.OnWord letters ((r.sb d).program.word p))
    (h₁ : r.sbF₁ d ∈ r.faces) (h₂ : r.sbF₂ d ∈ r.faces) (h₁₂ : (r.sbF₁ d).2.2 ≠ (r.sbF₂ d).2.2) (i : ℕ) (hi : i < 2) :
    ∃ g, FaceRot K Kt letters (kbank K) (r.sbScratch d) i g ∧ g.node = (r.sbScratch d).contentOf i ∧ g ∈ r.forms ∧
      ∀ x ∈ (r.sbScratch d).forms, x.node = g.node → x = g := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have hB : Backward (r.sb d).program := Record.sb_backward hI d
  have hv : ∀ j, nodeValue K (r.sbScratch d) j = nodeValue K r j := by
    intro j
    show nodeValue K { r with program := (r.sb d).program, faces := _ } j = _
    simp only [nodeValue]
    rw [hmore, valuesFrom_append K hK r.program more hI.backward [] r.exprs hI.exprsBelow]
  set F := (r.sbScratch d).faces.getD i ([], [], 0) with hF
  have hFmem : F ∈ r.faces := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h₁
    · exact h₂
  obtain ⟨g, hg, hgn⟩ := hfs.2 F hFmem
  have hgs := hfs.1 g hg
  have hcont : (r.sbScratch d).contentOf i = F.2.2 := rfl
  have hc12 : F.2.2 = (r.sbF₁ d).2.2 ∨ F.2.2 = (r.sbF₂ d).2.2 := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  have hgmem : g ∈ (r.sbScratch d).forms := hg
  have huniq : ∀ x ∈ (r.sbScratch d).forms, x.node = g.node → x = g := by
    intro x hx hxn
    have hx' : x ∈ r.forms := hx
    have hnd := hI.formsNodup.1
    exact List.inj_on_of_nodup_map hnd hx' hg hxn
  refine ⟨g, ⟨hB, fun e he => ?_, hon, ?_, ?_, hgmem, fun x hx => ?_, ?_, ?_, ?_, ?_⟩, by rw [hcont, hgn], hg, huniq⟩
  · show e.NodesBelow (r.sb d).program.length
    rw [hmore]
    exact ENode.nodesBelow_mono (by simp) e (hI.exprsBelow e he)
  · show i < (r.sbF₁ d :: r.sbF₂ d :: r.sbRestFaces d).length; simp; omega
  · unfold Record.formOfNode
    rw [hcont, ← hgn]
    exact find?_eq_some_of_unique hgmem (by simp) fun x hx hp => huniq x hx (by simpa using hp)
  · exact (hfs.1 x hx).1
  · obtain ⟨hn, hm, hs, hf⟩ := hgs
    exact ⟨hn, hm, by rw [hv]; exact hs, by rw [hv, hv]; exact hf⟩
  · intro N hN
    exact (hI.formsInBanks g hg).1 N hN
  · intro N hN
    exact (hI.formsInBanks g hg).2 N hN
  · rw [hv, hv]
    exact hI.form_mapTgt hg hgs.1 hgs.2.1

end SymPlGH.Paper.Section14Record
