module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsFaces

/-!
# The values of the merged content with its forms (proof of Lemma 14.23, `Boxes`)

Two vectors *agree on their outputs* (`NVal.AgreeL`) when they have the same output string and the same entries at
every index list of its length, with the empty input. The rotations, the insertions of cups, the tensor products and
the closings keep this (`NVal.AgreeL.rotateOut`, ...). A cup placed at the head of a content with a sound form and
rotated past its string keeps the invariants of a rotated face, and its value agrees with the content wrapped in the
cup (`sbWrap_spec`); the other face keeps its form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **Two vectors agree on their outputs**: the same output string, and the same entries at the index lists of its
length, with the empty input. -/
def NVal.AgreeL (x y : NVal) : Prop := x.tgt = y.tgt ∧ ∀ o : List ℕ, o.length = x.tgt.length → x.f o [] = y.f o []

namespace NVal.AgreeL

theorem refl (x : NVal) : NVal.AgreeL x x := ⟨rfl, fun _ _ => rfl⟩

theorem symm {x y : NVal} (h : NVal.AgreeL x y) : NVal.AgreeL y x :=
  ⟨h.1.symm, fun o ho => (h.2 o (by rw [h.1]; exact ho)).symm⟩

theorem trans {x y z : NVal} (h : NVal.AgreeL x y) (h' : NVal.AgreeL y z) : NVal.AgreeL x z :=
  ⟨h.1.trans h'.1, fun o ho => (h.2 o ho).trans (h'.2 o (by rw [← h.1]; exact ho))⟩

theorem rotateOut {x y : NVal} (h : NVal.AgreeL x y) (n : ℕ) : NVal.AgreeL (x.rotateOut n) (y.rotateOut n) := by
  refine ⟨by simp only [NVal.rotateOut, h.1], fun o ho => ?_⟩
  simp only [NVal.rotateOut] at ho ⊢
  rw [h.1]
  refine h.2 _ ?_
  simp only [List.length_append, List.length_drop, List.length_take, List.length_append] at ho ⊢
  rw [← h.1]
  omega

theorem insertOut {x y : NVal} (h : NVal.AgreeL x y) {n : ℕ} (hn : n ≤ x.tgt.length) (c : NVal) :
    NVal.AgreeL (NVal.insertOut n c x) (NVal.insertOut n c y) := by
  refine ⟨by simp only [NVal.insertOut, h.1], fun o ho => ?_⟩
  simp only [NVal.insertOut] at ho ⊢
  congr 1
  refine h.2 _ ?_
  simp only [List.length_append, List.length_drop, List.length_take] at ho ⊢
  omega

theorem tensor {x y x' y' : NVal} (h : NVal.AgreeL x y) (h' : NVal.AgreeL x' y') :
    NVal.AgreeL (x.tensor x') (y.tensor y') := by
  refine ⟨by simp only [NVal.tensor, h.1, h'.1], fun o ho => ?_⟩
  simp only [NVal.tensor, List.take_nil, List.drop_nil] at ho ⊢
  rw [h.1, h.2 _ (by simp only [List.length_append] at ho; rw [List.length_take, ← h.1]; omega),
    h'.2 _ (by simp only [List.length_append] at ho; rw [List.length_drop, ← h.1]; omega)]

theorem closeOut {x y : NVal} (h : NVal.AgreeL x y) (dim : ℕ → ℕ) {n m : ℕ} (hnm : n + 2 * m ≤ x.tgt.length) :
    NVal.AgreeL (NVal.closeOut dim n m x) (NVal.closeOut dim n m y) := by
  refine ⟨by simp only [NVal.closeOut, h.1], fun o ho => ?_⟩
  simp only [NVal.closeOut] at ho ⊢
  rw [h.1]
  refine sumOver_congr' dim _ fun u hu => h.2 _ ?_
  have hu' := valid_length hu
  rw [← h.1] at hu'
  simp only [List.length_append, List.length_take, List.length_drop, List.length_reverse, List.length_map] at ho hu' ⊢
  omega

end NVal.AgreeL

/-- **A content wrapped in the cup of a word and rotated past it** (unchanged without a word). -/
def wrapVal : Option Word → NVal → NVal
  | none, x => x
  | some W, x => NVal.rotateOut W.length (NVal.insertOut 0 (NVal.cupOf W) x)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A content wrapped in a cup with its form** (proof of Lemma 14.23, `Boxes`): the new content keeps the
invariants of a rotated face with a form found for it, a new node, and its value agrees with the content wrapped;
the earlier nodes keep their values, the program grows by at most one node; the other face keeps its form. -/
theorem sbWrap_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {fi fj : ℕ} (hij : fi ≠ fj)
    {g : BVForm} (o : Option ℕ) {s : Record} {fm : BVForm} (hr : FaceRot K Kt letters bank s fi fm)
    (hg : FaceRot K Kt letters bank s fj g) (hu : ∀ x ∈ s.forms, x.node = g.node → x = g) (hne : fm.node ≠ g.node)
    (hP : ∀ p, o = some p → p < s.program.length) :
    ∃ fm', FaceRot K Kt letters bank (Record.sbWrap ops fi o s) fi fm' ∧ fm'.node = (Record.sbWrap ops fi o s).contentOf fi ∧
      NVal.AgreeL (nodeValue K (Record.sbWrap ops fi o s) fm'.node) (wrapVal (o.map s.program.word) (nodeValue K s fm.node)) ∧
      (∀ i < s.exprs.length, nodeValue K (Record.sbWrap ops fi o s) i = nodeValue K s i) ∧
      (∃ more : WordProgram, (Record.sbWrap ops fi o s).program = s.program ++ more) ∧
      (fm'.node = fm.node ∨ s.exprs.length ≤ fm'.node) ∧
      FaceRot K Kt letters bank (Record.sbWrap ops fi o s) fj g ∧
      ∀ x ∈ (Record.sbWrap ops fi o s).forms, x.node = g.node → x = g := by
  cases o with
  | none =>
    have hnode : fm.node = s.contentOf fi := by have := List.find?_some hr.form; simpa using this
    exact ⟨fm, hr, hnode, NVal.AgreeL.refl _, fun _ _ => rfl, ⟨[], by simp [Record.sbWrap]⟩, .inl rfl, hg, hu⟩
  | some p =>
    have hp := hP p rfl
    obtain ⟨hc, hc₁, hc₂, hc₃, hc₄, hc₅, hc₆, hc₇⟩ := cupFace_faceRot_sb hdim PL hr hp (Nat.zero_le _)
    obtain ⟨hgc, huc⟩ := cupFace_keep hdim PL hij hr hg hu hne hp (Nat.zero_le _)
    set s₁ := s.cupFace p fi 0
    set fm₁ : BVForm := ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩
    have hgn := hg.nodes g hg.mem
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
    obtain ⟨fm', hr', hnode', ht', hf', -, -, hearly, -, ⟨more, -, hprog⟩, -, -, -, hnew⟩ :=
      Record.rotItems_spec hK hdim PL ops M fi [Item.node p false] s₁ fm₁ hc hin hw hpre
    obtain ⟨hg', hu'⟩ := rotItems_keep hK hdim PL ops M hij g [Item.node p false] s₁ fm₁ hc hgc huc
      (by show s.exprs.length + 1 ≠ g.node; omega) hin hw hpre
    have hiw : (itemsWord s₁.program [Item.node p false]).length = (s.program.word p).length := by
      simp [itemsWord, Item.word, hc₅]
    have hv₁ : nodeValue K s₁ fm₁.node = NVal.insertOut 0 (NVal.cupOf (s.program.word p)) (nodeValue K s fm.node) :=
      hc₂
    rw [show Record.sbWrap ops fi (some p) s = Record.rotItems ops fi [Item.node p false] s₁ from rfl]
    refine ⟨fm', hr', hnode', ⟨?_, fun o ho => ?_⟩, fun i hi => ?_, ⟨more, ?_⟩, ?_, hg', hu'⟩
    · show _ = (NVal.rotateOut (s.program.word p).length _).tgt
      rw [ht', hv₁, hiw]
    · show _ = (NVal.rotateOut (s.program.word p).length _).f o []
      rw [hf' o [] (by
        rw [ht'] at ho; rw [ho]; obtain ⟨R, hR⟩ := hpre
        simp only [NVal.rotateOut, List.length_append, List.length_drop, List.length_take, hR]; omega), hv₁, hiw]
    · show nodeValue K (Record.rotItems ops fi [Item.node p false] s₁) i = _
      rw [hearly i (by rw [hc₄]; simp; omega), hc₃ i hi]
    · show (Record.rotItems ops fi [Item.node p false] s₁).program = _
      rw [hprog, hc₅]
    · rcases hnew with h | h
      · right; rw [h]; show s.exprs.length ≤ s.exprs.length + 1; omega
      · right; rw [hc₄] at h; simp at h; omega

end SymPlGH.Paper.Section14Record
