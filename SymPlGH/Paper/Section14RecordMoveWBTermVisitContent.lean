module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRot

/-!
# The unshaded bigon on records: the content of one face after the visit (Theorem 14.10, `The diagram`)

The content of a face after the visit (`WBVisitKeys.contentStep`): rotated by the first items of its old reading
(`Record.rotItems_spec`), the cups of `T` placed from left to right (`Record.cupsAt_spec`), and rotated back by the
leaving side of the cup that wraps (`Record.rotItemFace_spec`). At each step the new content keeps a sound form found
for it (`FaceRot`), its value is the old one rotated and with the cups inserted (`NVal.insertCups`), the earlier nodes
keep their values, and the program and the expressions grow by the nodes counted
(`WBVisitKeys.contentStep_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The cups of the word `W` inserted** into the output at the letter positions `ps`, from left to right. -/
def NVal.insertCups (W : Word) : List ℕ → NVal → NVal
  | [], x => x
  | p :: ps, x => NVal.insertCups W ps (NVal.insertOut p (NVal.cupOf W) x)

/-- **The positions fit the target**: each position lies within the target as it is at its turn. -/
def CupsFit (W : Word) : List ℕ → Word → Prop
  | [], _ => True
  | p :: ps, Y => p ≤ Y.length ∧ CupsFit W ps (Y.take p ++ (W ++ WordNode.dualWord W) ++ Y.drop p)

/-- The target after the cups are inserted. -/
def cupsWord (W : Word) : List ℕ → Word → Word
  | [], Y => Y
  | p :: ps, Y => cupsWord W ps (Y.take p ++ (W ++ WordNode.dualWord W) ++ Y.drop p)

theorem NVal.insertCups_src (W : Word) : ∀ (ps : List ℕ) (x : NVal), (NVal.insertCups W ps x).src = x.src
  | [], _ => rfl
  | _ :: ps, _ => NVal.insertCups_src W ps _

theorem NVal.insertCups_tgt (W : Word) : ∀ (ps : List ℕ) (x : NVal),
    (NVal.insertCups W ps x).tgt = cupsWord W ps x.tgt
  | [], _ => rfl
  | _ :: ps, _ => NVal.insertCups_tgt W ps _

/-! ## A cup placed, with the form found -/

/-- **A cup placed in a content with a sound form keeps the invariants of a rotated face** (`FaceRot`): the new
content `|r.exprs| + 1` has the form with the same wires and the map `|r.exprs|`; the values are the cup inserted. -/
theorem Record.cupFace_faceRot (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) {r : Record} {fi : ℕ}
    {fm : BVForm} (hr : FaceRot K Kt letters bank r fi fm) {P pos : ℕ} (hP : P < r.program.length)
    (hpos : pos ≤ (nodeValue K r fm.node).tgt.length) :
    FaceRot K Kt letters bank (r.cupFace P fi pos) fi ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩ ∧
      (r.cupFace P fi pos).contentOf fi = r.exprs.length + 1 ∧
      nodeValue K (r.cupFace P fi pos) (r.exprs.length + 1) =
        NVal.insertOut pos (NVal.cupOf (r.program.word P)) (nodeValue K r fm.node) ∧
      nodeValue K (r.cupFace P fi pos) r.exprs.length =
        NVal.insertOut pos (NVal.cupOf (r.program.word P)) (nodeValue K r fm.map) ∧
      (∀ i < r.exprs.length, nodeValue K (r.cupFace P fi pos) i = nodeValue K r i) ∧
      (r.cupFace P fi pos).exprs = r.exprs ++ [.placeCup P fm.map pos, .placeCup P fm.node pos] ∧
      (r.cupFace P fi pos).program = r.program ∧
      (r.cupFace P fi pos).faces = r.faces.modify fi (fun f => (f.1, f.2.1, r.exprs.length + 1)) ∧
      (∀ h ∈ r.forms, h.node ≠ fm.node → h ∈ (r.cupFace P fi pos).forms) := by
  have hnode : fm.node = r.contentOf fi := by have := List.find?_some hr.form; simpa using this
  have hlen : ((nodeValue K r fm.node).tgt.take pos).length = pos := by
    rw [List.length_take]; exact Nat.min_eq_left hpos
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
    Record.cupFace_spec hdim PL hr.face hr.form hr.mem hr.nodes hr.sound (hr.on P hP) hlen
      (List.take_append_drop _ _).symm hr.mapTgt
  rw [← hnode] at h₄
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h₃, hr.right, hr.left, ?_⟩, h₁, h₄, h₅, h₆, h₇, h₈, h₁₀, ?_⟩
  · rw [h₈]; exact hr.backward
  · intro e he
    rw [h₈]
    rw [h₇] at he
    rcases List.mem_append.mp he with he | he
    · exact hr.below e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact hP
  · rw [h₈]; exact hr.on
  · rw [h₁₀, List.length_modify]; exact hr.face
  · rw [h₁]; exact h₂
  · rw [h₉]; exact List.mem_map.mpr ⟨fm, hr.mem, by simp⟩
  · intro h hh
    rw [h₉] at hh
    obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
    rw [h₇]
    have := hr.nodes h' hh'
    split <;> simp <;> omega
  · show (nodeValue K _ (r.exprs.length)).tgt = (nodeValue K _ (r.exprs.length + 1)).tgt
    rw [h₄, h₅]
    simp only [NVal.insertOut, hr.mapTgt]
  · intro h hh hne
    rw [h₉]
    exact List.mem_map.mpr ⟨h, hh, by simp [hne]⟩

/-- **The cups placed at the positions `ps`**, from left to right, with the form found: the content keeps the
invariants of a rotated face with the same wires, its value is the old value with the cups inserted, the earlier
nodes keep their values, two expression nodes for each cup, the program kept. -/
theorem Record.cupsAt_spec (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen)
    {P fi : ℕ} : ∀ (ps : List ℕ) (r : Record) (fm : BVForm), FaceRot K Kt letters bank r fi fm →
      P < r.program.length → CupsFit (r.program.word P) ps (nodeValue K r fm.node).tgt →
      ∃ fm', FaceRot K Kt letters bank (Record.cupsAt P fi ps r) fi fm' ∧
        fm'.node = (Record.cupsAt P fi ps r).contentOf fi ∧
        nodeValue K (Record.cupsAt P fi ps r) fm'.node =
          NVal.insertCups (r.program.word P) ps (nodeValue K r fm.node) ∧
        fm'.right = fm.right ∧ fm'.left = fm.left ∧
        (∀ i < r.exprs.length, nodeValue K (Record.cupsAt P fi ps r) i = nodeValue K r i) ∧
        (∃ new : List ENode, new.length = 2 * ps.length ∧ (Record.cupsAt P fi ps r).exprs = r.exprs ++ new) ∧
        (Record.cupsAt P fi ps r).program = r.program ∧
        (Record.cupsAt P fi ps r).faces = r.faces.modify fi (fun f => (f.1, f.2.1, fm'.node)) ∧
        (∀ h ∈ r.forms, h.node ≠ fm.node → h ∈ (Record.cupsAt P fi ps r).forms) ∧
        (Gen (nodeValue K r fm.map) → Gen (nodeValue K (Record.cupsAt P fi ps r) fm'.map)) ∧
        (fm'.node = fm.node ∨ r.exprs.length ≤ fm'.node)
  | [], r, fm, hr, _, _ => by
    have hnode : fm.node = r.contentOf fi := by have := List.find?_some hr.form; simpa using this
    refine ⟨fm, hr, hnode, rfl, rfl, rfl, fun _ _ => rfl, ⟨[], rfl, by simp [Record.cupsAt]⟩, rfl, ?_,
      fun h hh _ => hh, fun g => g, Or.inl rfl⟩
    show r.faces = _
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    rw [List.getElem_modify]
    split
    · next e =>
      subst e
      have hc : fm.node = (r.faces[fi]'h₁).2.2 := by
        rw [hnode]; simp only [Record.contentOf]; rw [List.getD_eq_getElem]
      exact Prod.ext rfl (Prod.ext rfl hc.symm)
    · rfl
  | pos :: ps, r, fm, hr, hP, ⟨hpos, hfit⟩ => by
    obtain ⟨hr₁, -, hv₁, hm₁, he₁, hx₁, hp₁, hf₁, hfo₁⟩ := Record.cupFace_faceRot hdim PL hr hP hpos
    set r₁ := r.cupFace P fi pos with hr₁def
    have hP₁ : P < r₁.program.length := by rw [hp₁]; exact hP
    have hW : r₁.program.word P = r.program.word P := by rw [hp₁]
    have hfit₁ : CupsFit (r₁.program.word P) ps
        (nodeValue K r₁ (⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩ : BVForm).node).tgt := by
      rw [hW]
      show CupsFit _ ps (nodeValue K r₁ (r.exprs.length + 1)).tgt
      rw [hv₁]; exact hfit
    obtain ⟨fm', hr', hn', hv', hR', hL', hearly', ⟨new', hlen', hex'⟩, hprog', hfaces', hforms', hgen', hnw'⟩ :=
      Record.cupsAt_spec hdim PL M ps r₁ _ hr₁ hP₁ hfit₁
    have hrw : Record.cupsAt P fi (pos :: ps) r = Record.cupsAt P fi ps r₁ := rfl
    rw [hrw]
    refine ⟨fm', hr', hn', ?_, hR', hL', fun i hi => ?_,
      ⟨[.placeCup P fm.map pos, .placeCup P fm.node pos] ++ new', by simp [hlen']; ring,
        by rw [hex', hx₁, List.append_assoc]⟩, by rw [hprog', hp₁], ?_, fun h hh hne => ?_, fun gm => ?_, Or.inr ?_⟩
    · rw [hv', hW]
      show NVal.insertCups _ ps (nodeValue K r₁ (r.exprs.length + 1)) = _
      rw [hv₁]; rfl
    · rw [hearly' i (by rw [hx₁]; simp; omega), he₁ i hi]
    · rw [hfaces', hf₁]
      apply List.ext_getElem (by simp)
      intro j h₁' h₂'
      simp only [List.getElem_modify]
      split <;> rfl
    · refine hforms' h (hfo₁ h hh hne) ?_
      show h.node ≠ r.exprs.length + 1
      have := hr.nodes h hh; omega
    · apply hgen'
      show Gen (nodeValue K r₁ r.exprs.length)
      rw [hm₁]
      have hmt : (nodeValue K r fm.map).tgt =
          (nodeValue K r fm.map).tgt.take pos ++ (nodeValue K r fm.map).tgt.drop pos :=
        (List.take_append_drop _ _).symm
      have hl : ((nodeValue K r fm.map).tgt.take pos).length = pos := by
        rw [List.length_take, hr.mapTgt]; exact Nat.min_eq_left hpos
      have := M.cup (Y := r.program.word P) (hr.on P hP) hmt gm
      rwa [hl] at this
    · rw [hx₁] at hnw'
      simp at hnw'
      rcases hnw' with e | e
      · rw [e]; omega
      · omega

/-! ## Rotated, cups placed, rotated back -/

/-- **The value of a content after the visit**: rotated by its first `n` letters, the cups of `W` inserted at the
positions `ps`, and rotated back by `|W|` letters when a cup wraps. -/
def NVal.visitVal (W : Word) (n : ℕ) (ps : List ℕ) (wrap : Bool) (x : NVal) : NVal :=
  if wrap then NVal.rotateOut W.length (NVal.insertCups W ps (NVal.rotateOut n x))
  else NVal.insertCups W ps (NVal.rotateOut n x)

/-- A cup inserted within the target depends only on the entries at the outputs of the length of the target. -/
theorem NVal.insertOut_congr {x y : NVal} (c : NVal) {p : ℕ} (hp : p ≤ x.tgt.length) (ht : x.tgt = y.tgt)
    (hf : ∀ o i, o.length = x.tgt.length → x.f o i = y.f o i) :
    ∀ o i, o.length = (NVal.insertOut p c x).tgt.length →
      (NVal.insertOut p c x).f o i = (NVal.insertOut p c y).f o i := by
  intro o i ho
  simp only [NVal.insertOut, List.length_append, List.length_take, List.length_drop] at ho ⊢
  rw [hf]
  simp only [List.length_append, List.length_take, List.length_drop]
  have : min p x.tgt.length = p := Nat.min_eq_left hp
  rw [this] at ho
  have h2 : min p o.length = p := Nat.min_eq_left (by omega)
  rw [h2]; omega

theorem NVal.insertCups_congr (W : Word) : ∀ (ps : List ℕ) {x y : NVal}, CupsFit W ps x.tgt →
    x.tgt = y.tgt → (∀ o i, o.length = x.tgt.length → x.f o i = y.f o i) →
    (NVal.insertCups W ps x).tgt = (NVal.insertCups W ps y).tgt ∧
      ∀ o i, o.length = (NVal.insertCups W ps x).tgt.length →
        (NVal.insertCups W ps x).f o i = (NVal.insertCups W ps y).f o i
  | [], _, _, _, ht, hf => ⟨ht, hf⟩
  | p :: ps, x, y, ⟨hp, hfit⟩, ht, hf => by
    refine NVal.insertCups_congr W ps (x := NVal.insertOut p (NVal.cupOf W) x)
      (y := NVal.insertOut p (NVal.cupOf W) y) hfit (by simp only [NVal.insertOut, ht])
      (NVal.insertOut_congr _ hp ht hf)

theorem NVal.rotateOut_congr {x y : NVal} (n : ℕ) (ht : x.tgt = y.tgt)
    (hf : ∀ o i, o.length = x.tgt.length → x.f o i = y.f o i) :
    (NVal.rotateOut n x).tgt = (NVal.rotateOut n y).tgt ∧
      ∀ o i, o.length = (NVal.rotateOut n x).tgt.length → (NVal.rotateOut n x).f o i = (NVal.rotateOut n y).f o i := by
  refine ⟨by simp only [NVal.rotateOut, ht], fun o i ho => ?_⟩
  simp only [NVal.rotateOut, List.length_append, List.length_drop, List.length_take] at ho ⊢
  rw [ht, hf]
  simp only [List.length_append, List.length_drop, List.length_take]
  rw [← ht]; omega

/-- **A content rotated by the items `its`, the cups of the node `P` placed at the positions `ps`, and rotated back
by the leaving side of a cup when `wrap`**, with its form: the new content keeps the invariants of a rotated face,
its value is `NVal.visitVal` of the old one at the outputs of the length of its target, the earlier nodes keep their
values, five expression nodes for each rotation and two for each cup, at most one program node for each rotation;
only the content of the face changes among the faces, and only its form among the forms. -/
theorem Record.rotCups_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {fi P : ℕ} {r : Record}
    {fm : BVForm} (hr : FaceRot K Kt letters bank r fi fm) {its : List Item} (ps : List ℕ) (wrap : Bool)
    (hin : ∀ it ∈ its, it.InProgram r.program) (hwire : ∀ it ∈ its, ∀ a, it = .wire a → a.1 ∈ letters)
    (hpre : ∃ R, (nodeValue K r fm.node).tgt = itemsWord r.program its ++ R) (hP : P < r.program.length)
    (hfit : CupsFit (r.program.word P) ps (NVal.rotateOut (itemsWord r.program its).length (nodeValue K r fm.node)).tgt)
    (hwrap : wrap = true → ∃ R, cupsWord (r.program.word P) ps
      (NVal.rotateOut (itemsWord r.program its).length (nodeValue K r fm.node)).tgt = r.program.word P ++ R) :
    let r₂ := Record.cupsAt P fi ps (Record.rotItems ops fi its r)
    let r' := if wrap then Record.rotItems ops fi [.node P false] r₂ else r₂
    ∃ fm', FaceRot K Kt letters bank r' fi fm' ∧ fm'.node = r'.contentOf fi ∧
      (nodeValue K r' fm'.node).tgt =
        (NVal.visitVal (r.program.word P) (itemsWord r.program its).length ps wrap (nodeValue K r fm.node)).tgt ∧
      (∀ o i, o.length = (nodeValue K r' fm'.node).tgt.length → (nodeValue K r' fm'.node).f o i =
        (NVal.visitVal (r.program.word P) (itemsWord r.program its).length ps wrap (nodeValue K r fm.node)).f o i) ∧
      (∀ i < r.exprs.length, nodeValue K r' i = nodeValue K r i) ∧
      (∃ new : List ENode, new.length = 5 * its.length + 2 * ps.length + (if wrap then 5 else 0) ∧
        r'.exprs = r.exprs ++ new) ∧
      (∃ more : WordProgram, more.length ≤ its.length + (if wrap then 1 else 0) ∧ r'.program = r.program ++ more) ∧
      r'.faces = r.faces.modify fi (fun f => (f.1, f.2.1, fm'.node)) ∧
      (∀ h ∈ r.forms, h.node ≠ fm.node → h ∈ r'.forms) ∧
      ((∀ s b, bank s b → (K.wire b).1 ∈ letters) → Gen (nodeValue K r fm.map) → Gen (nodeValue K r' fm'.map)) := by
  intro r₂ r'
  obtain ⟨fm₁, hr₁, hn₁, ht₁, hf₁, -, -, he₁, ⟨new₁, hl₁, hx₁⟩, ⟨more₁, hm₁, hp₁⟩, hfa₁, hfo₁, hg₁, hnw₁⟩ :=
    Record.rotItems_spec hK hdim PL ops M fi its r fm hr hin hwire hpre
  set r₁ := Record.rotItems ops fi its r with hr₁def
  have hW₁ : r₁.program.word P = r.program.word P := by rw [hp₁]; exact WordProgram.word_append _ _ hP
  have hP₁ : P < r₁.program.length := by rw [hp₁, List.length_append]; omega
  have hfit₁ : CupsFit (r₁.program.word P) ps (nodeValue K r₁ fm₁.node).tgt := by rw [hW₁, ht₁]; exact hfit
  obtain ⟨fm₂, hr₂, hn₂, hv₂, -, -, he₂, ⟨new₂, hl₂, hx₂⟩, hp₂, hfa₂, hfo₂, hg₂, hnw₂⟩ :=
    Record.cupsAt_spec hdim PL M ps r₁ fm₁ hr₁ hP₁ hfit₁
  set X := NVal.rotateOut (itemsWord r.program its).length (nodeValue K r fm.node) with hX
  set W := r.program.word P with hWdef
  have hv₂' : nodeValue K r₂ fm₂.node = NVal.insertCups W ps (nodeValue K r₁ fm₁.node) := by rw [hv₂, hW₁]
  obtain ⟨hct, hcf⟩ := NVal.insertCups_congr W ps (x := nodeValue K r₁ fm₁.node) (y := X)
    (by rw [ht₁]; exact hfit) ht₁ (fun o i ho => hf₁ o i (by
      rw [ho, ht₁]; simp only [hX, NVal.rotateOut, List.length_append, List.length_drop, List.length_take]; omega))
  have hp₂' : r₂.program = r.program ++ more₁ := by rw [hp₂, hp₁]
  have hx₂' : r₂.exprs = r.exprs ++ (new₁ ++ new₂) := by rw [hx₂, hx₁, List.append_assoc]
  have he₂' : ∀ i < r.exprs.length, nodeValue K r₂ i = nodeValue K r i := fun i hi => by
    rw [he₂ i (by rw [hx₁]; simp; omega), he₁ i hi]
  have hfa₂' : r₂.faces = r.faces.modify fi (fun f => (f.1, f.2.1, fm₂.node)) := by
    rw [hfa₂, hfa₁]
    apply List.ext_getElem (by simp)
    intro j h₁' h₂'
    simp only [List.getElem_modify]
    split <;> rfl
  have hfo₂' : ∀ h ∈ r.forms, h.node ≠ fm.node → h ∈ r₂.forms := fun h hh hne =>
    hfo₂ h (hfo₁ h hh hne) (by
      have := hr.nodes h hh
      rcases hnw₁ with e | e
      · rw [e]; exact hne
      · omega)
  have hg₂' : (∀ s b, bank s b → (K.wire b).1 ∈ letters) → Gen (nodeValue K r fm.map) →
      Gen (nodeValue K r₂ fm₂.map) := fun hb gm => hg₂ (hg₁ hb gm)
  cases wrap with
  | false =>
    have hr' : r' = r₂ := rfl
    rw [hr']
    refine ⟨fm₂, hr₂, hn₂, ?_, fun o i ho => ?_, he₂', ⟨new₁ ++ new₂, by simp [hl₁, hl₂], hx₂'⟩,
      ⟨more₁, by simp; omega, hp₂'⟩, hfa₂', hfo₂', hg₂'⟩
    · rw [hv₂']; exact hct
    · rw [hv₂'] at ho ⊢; exact hcf o i ho
  | true =>
    have hr' : r' = Record.rotItems ops fi [.node P false] r₂ := rfl
    rw [hr']
    obtain ⟨R', hR'⟩ := hwrap rfl
    have hP₂ : P < r₂.program.length := by rw [hp₂', List.length_append]; omega
    have hW₂ : r₂.program.word P = W := by rw [hp₂']; exact WordProgram.word_append _ _ hP
    have hiw : itemsWord r₂.program [.node P false] = W := by simp [itemsWord, Item.word, hW₂]
    have hpre₂ : ∃ R, (nodeValue K r₂ fm₂.node).tgt = itemsWord r₂.program [.node P false] ++ R := by
      refine ⟨R', ?_⟩
      rw [hiw, hv₂', hct, NVal.insertCups_tgt]; exact hR'
    obtain ⟨fm₃, hr₃, hn₃, ht₃, hf₃, -, -, he₃, ⟨new₃, hl₃, hx₃⟩, ⟨more₃, hm₃, hp₃⟩, hfa₃, hfo₃, hg₃, hnw₃⟩ :=
      Record.rotItems_spec hK hdim PL ops M fi [.node P false] r₂ fm₂ hr₂
        (by simpa [Item.InProgram] using hP₂) (by simp) hpre₂
    rw [hiw] at ht₃ hf₃
    obtain ⟨hrt, hrf⟩ := NVal.rotateOut_congr W.length (x := nodeValue K r₂ fm₂.node)
      (y := NVal.insertCups W ps X) (by rw [hv₂']; exact hct) (by rw [hv₂']; exact hcf)
    refine ⟨fm₃, hr₃, hn₃, ?_, fun o i ho => ?_, fun i hi => ?_,
      ⟨new₁ ++ new₂ ++ new₃, by simp [hl₁, hl₂, hl₃]; ring, by rw [hx₃, hx₂']; simp⟩,
      ⟨more₁ ++ more₃, by simp at hm₃ ⊢; omega, by rw [hp₃, hp₂', List.append_assoc]⟩, ?_, fun h hh hne => ?_,
      fun hb gm => hg₃ hb (hg₂' hb gm)⟩
    · rw [ht₃]; exact hrt
    · have ho' : o.length = (nodeValue K r₂ fm₂.node).tgt.length := by
        rw [ho, ht₃]
        simp only [NVal.rotateOut, List.length_append, List.length_drop, List.length_take]; omega
      rw [hf₃ o i ho']
      exact hrf o i (by rw [ho, ht₃])
    · rw [he₃ i (by rw [hx₂']; simp; omega), he₂' i hi]
    · rw [hfa₃, hfa₂']
      apply List.ext_getElem (by simp)
      intro j h₁' h₂'
      simp only [List.getElem_modify]
      split <;> rfl
    · refine hfo₃ h (hfo₂' h hh hne) ?_
      have := hr.nodes h hh
      have hl₁' : r.exprs.length ≤ r₁.exprs.length := by rw [hx₁]; simp
      rcases hnw₂ with e' | e'
      · rw [e']; rcases hnw₁ with e | e
        · rw [e]; exact hne
        · omega
      · omega

/-! ## The content of one face after the visit -/

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The items the content of the face `fi` is rotated by first: those of the old reading before the shift. -/
def stepItems (fi : ℕ) : List Item :=
  ((Record.faceReading (r.faces.getD fi ([], [], 0))).take
    (V.shift r (V.faceCups r (r.faces.getD fi ([], [], 0))) (Record.faceReading (r.faces.getD fi ([], [], 0)))
      (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))))).map r.itemOf

/-- The letter positions of the cups placed in the content of the face `fi`. -/
def stepCups (fi : ℕ) : List ℕ :=
  cupPositions r (V.faceCups r (r.faces.getD fi ([], [], 0)))
    (startReading (V.faceCups r (r.faces.getD fi ([], [], 0)))
      (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))))

/-- A cup wraps in the face `fi`. -/
def stepWraps (fi : ℕ) : Bool :=
  wraps (V.faceCups r (r.faces.getD fi ([], [], 0))) (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0))))

theorem contentStep_eq (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) (s : Record) :
    V.contentStep (K := K) r ops fi s =
      if V.stepWraps r fi then
        Record.rotItems ops fi [.node V.PQ false] (Record.cupsAt V.PQ fi (V.stepCups r fi)
          (Record.rotItems ops fi (V.stepItems r fi) s))
      else Record.cupsAt V.PQ fi (V.stepCups r fi) (Record.rotItems ops fi (V.stepItems r fi) s) := by
  unfold contentStep stepWraps stepCups stepItems
  cases h : wraps (V.faceCups r (r.faces.getD fi ([], [], 0)))
      (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))) <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- **The content of the face `fi` after the visit** (proof of Theorem 14.10, `The diagram`), acting on a record `s`
whose content of that face has the sound form `fm`: rotated by `stepItems`, the cups of `PQ` placed at `stepCups`,
rotated back when a cup wraps. The new content keeps the invariants of a rotated face (`FaceRot`) with a form found
for it, its value is `NVal.visitVal` of the old one at the outputs of the length of its target, the earlier nodes
keep their values, five expression nodes for each rotation and two for each cup, at most one program node for each
rotation; only the content of the face changes among the faces, and only its form among the forms. -/
theorem contentStep_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) (fi : ℕ) {s : Record}
    {fm : BVForm} (hr : FaceRot K Kt letters bank s fi fm)
    (hin : ∀ it ∈ V.stepItems r fi, it.InProgram s.program)
    (hwire : ∀ it ∈ V.stepItems r fi, ∀ a, it = .wire a → a.1 ∈ letters)
    (hpre : ∃ R, (nodeValue K s fm.node).tgt = itemsWord s.program (V.stepItems r fi) ++ R)
    (hP : V.PQ < s.program.length)
    (hfit : CupsFit (s.program.word V.PQ) (V.stepCups r fi)
      (NVal.rotateOut (itemsWord s.program (V.stepItems r fi)).length (nodeValue K s fm.node)).tgt)
    (hwrap : V.stepWraps r fi = true → ∃ R, cupsWord (s.program.word V.PQ) (V.stepCups r fi)
      (NVal.rotateOut (itemsWord s.program (V.stepItems r fi)).length (nodeValue K s fm.node)).tgt =
        s.program.word V.PQ ++ R) :
    ∃ fm', FaceRot K Kt letters bank (V.contentStep (K := K) r ops fi s) fi fm' ∧
      fm'.node = (V.contentStep (K := K) r ops fi s).contentOf fi ∧
      (nodeValue K (V.contentStep (K := K) r ops fi s) fm'.node).tgt =
        (NVal.visitVal (s.program.word V.PQ) (itemsWord s.program (V.stepItems r fi)).length (V.stepCups r fi)
          (V.stepWraps r fi) (nodeValue K s fm.node)).tgt ∧
      (∀ o i, o.length = (nodeValue K (V.contentStep (K := K) r ops fi s) fm'.node).tgt.length →
        (nodeValue K (V.contentStep (K := K) r ops fi s) fm'.node).f o i =
          (NVal.visitVal (s.program.word V.PQ) (itemsWord s.program (V.stepItems r fi)).length (V.stepCups r fi)
            (V.stepWraps r fi) (nodeValue K s fm.node)).f o i) ∧
      (∀ i < s.exprs.length, nodeValue K (V.contentStep (K := K) r ops fi s) i = nodeValue K s i) ∧
      (∃ new : List ENode, new.length = 5 * (V.stepItems r fi).length + 2 * (V.stepCups r fi).length +
          (if V.stepWraps r fi then 5 else 0) ∧ (V.contentStep (K := K) r ops fi s).exprs = s.exprs ++ new) ∧
      (∃ more : WordProgram, more.length ≤ (V.stepItems r fi).length + (if V.stepWraps r fi then 1 else 0) ∧
        (V.contentStep (K := K) r ops fi s).program = s.program ++ more) ∧
      (V.contentStep (K := K) r ops fi s).faces = s.faces.modify fi (fun f => (f.1, f.2.1, fm'.node)) ∧
      (∀ h ∈ s.forms, h.node ≠ fm.node → h ∈ (V.contentStep (K := K) r ops fi s).forms) ∧
      ((∀ s b, bank s b → (K.wire b).1 ∈ letters) → Gen (nodeValue K s fm.map) →
        Gen (nodeValue K (V.contentStep (K := K) r ops fi s) fm'.map)) := by
  rw [contentStep_eq]
  exact Record.rotCups_spec hK hdim PL ops M hr (V.stepCups r fi) (V.stepWraps r fi) hin hwire hpre hP hfit hwrap

end WBVisitKeys

end SymPlGH.Paper.Section14Record
