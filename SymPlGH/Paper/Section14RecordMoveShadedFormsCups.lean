module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsPipe

/-!
# The cups of the merged content, piece by piece (proof of Lemma 14.23, `Boxes`)

The cup of a string placed piece by piece, the cups nested (`Record.sbCupsP`), is the cup of the string
(`insertOut_cup_nested`, `sbCupsP_spec`); with the rotation past the node of the string it is the wrapping of the
content in the cup (`sbWrapF_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Nested cups -/

theorem cupOf_tgt (W : Word) : (NVal.cupOf W).tgt = W ++ WordNode.dualWord W := rfl

/-- The cup of the empty word placed at the head changes nothing. -/
theorem agreeL_insertOut_cup_nil (X : NVal) : NVal.AgreeL X (NVal.insertOut 0 (NVal.cupOf []) X) := by
  refine ⟨by simp [NVal.insertOut, NVal.cupOf, WordNode.dualWord], fun o _ => ?_⟩
  simp [NVal.insertOut, NVal.cupOf, WordNode.dualWord]

/-- **A cup placed in the middle of a cup** is the cup of the joined word. -/
theorem insertOut_cup_nested (V w : Word) (X : NVal) :
    NVal.AgreeL (NVal.insertOut V.length (NVal.cupOf w) (NVal.insertOut 0 (NVal.cupOf V) X))
      (NVal.insertOut 0 (NVal.cupOf (V ++ w)) X) := by
  have hdV : (WordNode.dualWord V).length = V.length := by simp [WordNode.dualWord]
  have hdw : (WordNode.dualWord w).length = w.length := by simp [WordNode.dualWord]
  refine ⟨?_, fun o ho => ?_⟩
  · simp only [NVal.insertOut, cupOf_tgt, List.take_zero, List.drop_zero, List.nil_append,
      WordNode.dualWord_append]
    rw [List.append_assoc V, List.take_left, List.drop_left]
    simp
  · have hlen : o.length = V.length + w.length + w.length + V.length + X.tgt.length := by
      rw [ho]; simp only [NVal.insertOut, cupOf_tgt, List.take_zero, List.drop_zero, List.nil_append,
        List.length_append, List.length_take, List.length_drop, hdV, hdw]; omega
    set a := o.take V.length
    set b := (o.drop V.length).take w.length
    set c := (o.drop (V.length + w.length)).take w.length
    set dd := (o.drop (V.length + w.length + w.length)).take V.length
    set e := o.drop (V.length + w.length + w.length + V.length)
    have hcol : ∀ k n : ℕ, (o.drop k).take n ++ o.drop (k + n) = o.drop k := fun k n => by
      rw [← List.drop_drop]; exact List.take_append_drop n _
    have ho' : o = a ++ b ++ c ++ dd ++ e := by
      simp only [a, b, c, dd, e, List.append_assoc]
      rw [hcol, hcol, hcol, List.take_append_drop]
    have la : a.length = V.length := by simp [a] <;> omega
    have lb : b.length = w.length := by simp [b] <;> omega
    have lc : c.length = w.length := by simp [c] <;> omega
    have ld : dd.length = V.length := by simp [dd] <;> omega
    rw [ho']
    have hdVw : (WordNode.dualWord (V ++ w)).length = w.length + V.length := by simp [WordNode.dualWord] <;> omega
    simp only [NVal.insertOut, cupOf_tgt, List.take_zero, List.drop_zero, List.nil_append, List.length_append, hdV,
      hdw, hdVw, Nat.zero_add, NVal.cupOf]
    have e1 : (a ++ b ++ c ++ dd ++ e).drop V.length = b ++ c ++ dd ++ e := by
      rw [show a ++ b ++ c ++ dd ++ e = a ++ (b ++ c ++ dd ++ e) by simp]; exact List.drop_left' la
    have e2 : (b ++ c ++ dd ++ e).take (w.length + w.length) = b ++ c := by
      rw [show b ++ c ++ dd ++ e = (b ++ c) ++ (dd ++ e) by simp]; exact List.take_left' (by simp [lb, lc])
    have t1 : (a ++ b ++ c ++ dd ++ e).take V.length = a := by
      rw [show a ++ b ++ c ++ dd ++ e = a ++ (b ++ c ++ dd ++ e) by simp]; exact List.take_left' la
    have t2 : (a ++ b ++ c ++ dd ++ e).drop (V.length + (w.length + w.length)) = dd ++ e := by
      rw [show a ++ b ++ c ++ dd ++ e = (a ++ (b ++ c)) ++ (dd ++ e) by simp]
      exact List.drop_left' (by simp [la, lb, lc])
    have e3 : (a ++ b ++ c ++ dd ++ e).take V.length ++ (a ++ b ++ c ++ dd ++ e).drop (V.length + (w.length + w.length))
        = a ++ dd ++ e := by
      rw [t1, t2]; simp
    have e4 : (a ++ dd ++ e).take (V.length + V.length) = a ++ dd := List.take_left' (by simp [la, ld])
    have e5 : (a ++ dd ++ e).drop (V.length + V.length) = e := List.drop_left' (by simp [la, ld])
    have e6 : (a ++ b ++ c ++ dd ++ e).take (V.length + w.length + (w.length + V.length)) = a ++ b ++ c ++ dd :=
      List.take_left' (by simp [la, lb, lc, ld]; omega)
    have e7 : (a ++ b ++ c ++ dd ++ e).drop (V.length + w.length + (w.length + V.length)) = e :=
      List.drop_left' (by simp [la, lb, lc, ld]; omega)
    rw [e1, e2, e3, e4, e5, e6, e7]
    have f1 : (b ++ c).drop w.length = c := List.drop_left' lb
    have f2 : (b ++ c).take w.length = b := List.take_left' lb
    have f3 : (a ++ dd).drop V.length = dd := List.drop_left' la
    have f4 : (a ++ dd).take V.length = a := List.take_left' la
    have f5 : (a ++ b ++ c ++ dd).drop (V.length + w.length) = c ++ dd := by
      rw [show a ++ b ++ c ++ dd = (a ++ b) ++ (c ++ dd) by simp]; exact List.drop_left' (by simp [la, lb])
    have f6 : (a ++ b ++ c ++ dd).take (V.length + w.length) = a ++ b := by
      rw [show a ++ b ++ c ++ dd = (a ++ b) ++ (c ++ dd) by simp]; exact List.take_left' (by simp [la, lb])
    rw [f1, f2, f3, f4, f5, f6]
    have hiff : (c ++ dd = (a ++ b).reverse) ↔ (c = b.reverse ∧ dd = a.reverse) := by
      rw [List.reverse_append]
      constructor
      · intro h; exact List.append_inj h (by simp [lc, lb])
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    simp only [true_and, hiff]
    have key : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (z : ℂ),
        (if P then (1:ℂ) else 0) * ((if Q then 1 else 0) * z) = (if P ∧ Q then 1 else 0) * z := by
      intro P Q _ _ z; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    exact key _ _ _

/-! ## The string of a dual node -/

theorem word_of_dual_node {ws : WordProgram} (hB : Backward ws) {q p : ℕ} (hq : q < ws.length)
    (h : ws[q] = WordNode.dual p) : p < q ∧ ws.word q = WordNode.dualWord (ws.word p) := by
  have hp : p < q := by have := hB q hq; rw [h] at this; exact this
  refine ⟨hp, ?_⟩
  have e : ws = (ws.take q ++ [WordNode.dual p]) ++ ws.drop (q + 1) := by
    conv_lhs => rw [← List.take_append_drop q ws, List.drop_eq_getElem_cons hq, h]
    simp
  have hl : (ws.take q).length = q := by simp; omega
  have h1 : ws.word q = WordProgram.word (ws.take q ++ [WordNode.dual p]) q := by
    conv_lhs => rw [e]
    exact WordProgram.word_append _ _ (by simp [hl])
  have h2 : ws.word p = WordProgram.word (ws.take q) p := by
    conv_lhs => rw [show ws = ws.take q ++ ws.drop q from (List.take_append_drop q ws).symm]
    exact WordProgram.word_append _ _ (by rw [hl]; exact hp)
  have h3 : WordProgram.word (ws.take q ++ [WordNode.dual p]) (ws.take q).length =
      WordNode.dualWord (WordProgram.word (ws.take q) p) := word_snoc _ _
  rw [hl] at h3
  rw [h1, h2, h3]

/-! ## The nested cups with the stored forms -/

/-- **The cups of the pieces of a string with the stored forms** (proof of Lemma 14.23, `Boxes`): the content of the
face `fi`, which agrees with the cup of `V` placed at the head of `X`, gets the cups of the pieces `l` nested after
`V`; the content then agrees with the cup of `V` and the string of the pieces placed at the head of `X`. -/
theorem sbCupsP_spec (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) {fi fj : ℕ} (hij : fi ≠ fj)
    {g : BVForm} (ws : WordProgram) (hB : Backward ws) (X : NVal) :
    ∀ (l : List ℕ) (V : Word) (s : Record) (fm : BVForm),
      FaceRot K Kt letters bank s fi fm → FaceRot K Kt letters bank s fj g →
      (∀ x ∈ s.forms, x.node = g.node → x = g) → fm.node ≠ g.node →
      (∀ x ∈ s.forms, x.node = fm.node → x = fm) → s.program = ws →
      (∀ x ∈ l, x < ws.length) →
      NVal.AgreeL (nodeValue K s fm.node) (NVal.insertOut 0 (NVal.cupOf V) X) →
      ∃ fm', FaceRot K Kt letters bank (Record.sbCupsP fi ws l V.length s) fi fm' ∧
        NVal.AgreeL (nodeValue K (Record.sbCupsP fi ws l V.length s) fm'.node)
          (NVal.insertOut 0 (NVal.cupOf (V ++ l.flatMap ws.word)) X) ∧
        (∀ i < s.exprs.length, nodeValue K (Record.sbCupsP fi ws l V.length s) i = nodeValue K s i) ∧
        (Record.sbCupsP fi ws l V.length s).program = s.program ∧
        (fm'.node = fm.node ∨ s.exprs.length ≤ fm'.node) ∧
        FaceRot K Kt letters bank (Record.sbCupsP fi ws l V.length s) fj g ∧
        (∀ x ∈ (Record.sbCupsP fi ws l V.length s).forms, x.node = g.node → x = g) ∧
        (∀ x ∈ (Record.sbCupsP fi ws l V.length s).forms, x.node = fm'.node → x = fm') ∧
        (∀ x ∈ (Record.sbCupsP fi ws l V.length s).forms, x = fm' ∨ (x ∈ s.forms ∧ x.node ≠ fm.node))
  | [], V, s, fm, hr, hg, hu, hne, hufm, _, _, ha => by
    refine ⟨fm, hr, by simpa [Record.sbCupsP] using ha, fun _ _ => rfl, rfl, .inl rfl, hg, hu, hufm, fun x hx => ?_⟩
    by_cases e : x.node = fm.node
    · exact .inl (hufm x hx e)
    · exact .inr ⟨hx, e⟩
  | x :: l, V, s, fm, hr, hg, hu, hne, hufm, hws, hl, ha => by
    have hPl : x < ws.length := hl x List.mem_cons_self
    set P := x
    set w := ws.word x
    have hP : P < s.program.length := by rw [hws]; exact hPl
    have hpos : V.length ≤ (nodeValue K s fm.node).tgt.length := by
      rw [ha.1]; simp [NVal.insertOut, cupOf_tgt]
    obtain ⟨hc, -, hc₂, hc₃, hc₄, hc₅, -, hc₇⟩ := cupFace_faceRot_sb hdim PL hr hP hpos
    obtain ⟨hgc, huc⟩ := cupFace_keep hdim PL hij hr hg hu hne hP hpos
    set s₁ := s.cupFace P fi V.length
    set fm₁ : BVForm := ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩
    have hgn := hg.nodes g hg.mem
    have hu₁ : ∀ y ∈ s₁.forms, y.node = fm₁.node → y = fm₁ := by
      rw [hc₇]; exact uniq_map_replace hufm (.inr fun y hy => by have := hr.nodes y hy; simp [fm₁]; omega)
    have hne₁ : fm₁.node ≠ g.node := by show s.exprs.length + 1 ≠ g.node; omega
    have ha₁ : NVal.AgreeL (nodeValue K s₁ fm₁.node) (NVal.insertOut 0 (NVal.cupOf (V ++ w)) X) := by
      show NVal.AgreeL (nodeValue K s₁ (s.exprs.length + 1)) _
      rw [hc₂, hws]
      exact (ha.insertOut hpos _).trans (insertOut_cup_nested V w X)
    obtain ⟨fm', hr', ha', he', hp', hn', hg', hu', hufm', hsub'⟩ := sbCupsP_spec hdim PL hij ws hB X l (V ++ w) s₁
      fm₁ hc hgc huc hne₁ hu₁ (by rw [hc₅, hws]) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      ha₁
    have hcups : Record.sbCupsP fi ws (x :: l) V.length s = Record.sbCupsP fi ws l (V ++ w).length s₁ := by
      show Record.sbCupsP fi ws l (V.length + w.length) s₁ = _
      rw [List.length_append]
    rw [hcups]
    have hlen₁ : s₁.exprs.length = s.exprs.length + 2 := by rw [hc₄]; simp
    refine ⟨fm', hr', by simpa [List.append_assoc] using ha', fun i hi => ?_, by rw [hp', hc₅], ?_,
      hg', hu', hufm', fun y hy => ?_⟩
    · rw [he' i (by omega), hc₃ i hi]
    · rcases hn' with h | h
      · right; rw [h]; show s.exprs.length ≤ s.exprs.length + 1; omega
      · right; omega
    · rcases hsub' y hy with e | ⟨hy₁, hn₁⟩
      · exact .inl e
      · rw [hc₇] at hy₁
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy₁
        by_cases e : z.node = fm.node
        · rw [_root_.if_pos e] at hn₁; exact absurd rfl hn₁
        · rw [_root_.if_neg e]; exact .inr ⟨hz, e⟩

/-- **A content wrapped in a cup, item by item, with its form** (proof of Lemma 14.23, `Boxes`): the new content
keeps the invariants of a rotated face with a form found for it, a new node, and its value agrees with the content
wrapped in the cup of the string; the earlier nodes keep their values, the program grows by at most one node; the
other face keeps its form; the other forms are kept. -/
theorem sbWrapF_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {fi fj : ℕ} (hij : fi ≠ fj)
    {g : BVForm} (l : List ℕ) (o : Option ℕ) {s : Record} {fm : BVForm}
    (hr : FaceRot K Kt letters bank s fi fm) (hg : FaceRot K Kt letters bank s fj g)
    (hu : ∀ x ∈ s.forms, x.node = g.node → x = g) (hne : fm.node ≠ g.node)
    (hufm : ∀ x ∈ s.forms, x.node = fm.node → x = fm)
    (hP : ∀ p, o = some p → p < s.program.length)
    (hw : ∀ p, o = some p → s.program.word p = l.flatMap s.program.word)
    (hl : ∀ x ∈ l, x < s.program.length) :
    ∃ fm', FaceRot K Kt letters bank (Record.sbWrapF ops fi l o s) fi fm' ∧
      fm'.node = (Record.sbWrapF ops fi l o s).contentOf fi ∧
      NVal.AgreeL (nodeValue K (Record.sbWrapF ops fi l o s) fm'.node)
        (wrapVal (o.map s.program.word) (nodeValue K s fm.node)) ∧
      (∀ i < s.exprs.length, nodeValue K (Record.sbWrapF ops fi l o s) i = nodeValue K s i) ∧
      (∃ more : WordProgram, (Record.sbWrapF ops fi l o s).program = s.program ++ more) ∧
      (fm'.node = fm.node ∨ s.exprs.length ≤ fm'.node) ∧
      FaceRot K Kt letters bank (Record.sbWrapF ops fi l o s) fj g ∧
      (∀ x ∈ (Record.sbWrapF ops fi l o s).forms, x.node = g.node → x = g) ∧
      (∀ x ∈ (Record.sbWrapF ops fi l o s).forms, x.node = fm'.node → x = fm') ∧
      (∀ x ∈ (Record.sbWrapF ops fi l o s).forms, x = fm' ∨ (x ∈ s.forms ∧ x.node ≠ fm.node)) := by
  cases o with
  | none =>
    have hnode : fm.node = s.contentOf fi := by have := List.find?_some hr.form; simpa using this
    refine ⟨fm, hr, hnode, NVal.AgreeL.refl _, fun _ _ => rfl, ⟨[], by simp [Record.sbWrapF]⟩, .inl rfl, hg, hu,
      hufm, fun x hx => ?_⟩
    by_cases e : x.node = fm.node
    · exact .inl (hufm x hx e)
    · exact .inr ⟨hx, e⟩
  | some p =>
    have hp := hP p rfl
    set X := nodeValue K s fm.node
    obtain ⟨fm₁, hc, ha₁, hc₃, hc₅, hn₁, hgc, huc, hu₁, hsub₁⟩ := sbCupsP_spec hdim PL hij s.program hr.backward X l []
      s fm hr hg hu hne hufm rfl hl (agreeL_insertOut_cup_nil X)
    set s₁ := Record.sbCupsP fi s.program l [].length s
    have hW : l.flatMap s.program.word = s.program.word p := (hw p rfl).symm
    rw [List.nil_append, hW] at ha₁
    have hgn := hg.nodes g hg.mem
    have hin : ∀ it ∈ [Item.node p false], it.InProgram s₁.program := by
      intro it hit
      simp only [List.mem_singleton] at hit
      subst hit
      show p < s₁.program.length
      rw [hc₅]; exact hp
    have hwi : ∀ it ∈ [Item.node p false], ∀ a, it = .wire a → a.1 ∈ letters := by
      intro it hit a ha; simp only [List.mem_singleton] at hit; subst hit; cases ha
    have hiw : itemsWord s₁.program [Item.node p false] = s.program.word p := by
      simp [itemsWord, Item.word, hc₅]
    have hpre : ∃ R, (nodeValue K s₁ fm₁.node).tgt = itemsWord s₁.program [Item.node p false] ++ R := by
      refine ⟨WordNode.dualWord (s.program.word p) ++ X.tgt, ?_⟩
      rw [ha₁.1, hiw]
      simp [NVal.insertOut, cupOf_tgt]
    have hne₁ : fm₁.node ≠ g.node := by
      rcases hn₁ with h | h
      · rw [h]; exact hne
      · omega
    obtain ⟨fm', hr', hnode', ht', hf', -, -, hearly, -, ⟨more, -, hprog⟩, -, -, -, hnew⟩ :=
      Record.rotItems_spec hK hdim PL ops M fi [Item.node p false] s₁ fm₁ hc hin hwi hpre
    obtain ⟨hg', hu'⟩ := rotItems_keep hK hdim PL ops M hij g [Item.node p false] s₁ fm₁ hc hgc huc hne₁ hin hwi hpre
    obtain ⟨fm'', hr'', hf'', -⟩ := rotItems_forms hK hdim PL ops M fi [Item.node p false] s₁ fm₁ hc hu₁ hin hwi hpre
    have e := FaceRot.unique hr'' hr'
    subst e
    have hs : Record.sbWrapF ops fi l (some p) s = Record.rotItems ops fi [Item.node p false] s₁ := rfl
    rw [hs]
    have hag : NVal.AgreeL (nodeValue K (Record.rotItems ops fi [Item.node p false] s₁) fm''.node)
        (NVal.rotateOut (s.program.word p).length (nodeValue K s₁ fm₁.node)) := by
      refine ⟨by rw [ht', hiw], fun o ho => ?_⟩
      rw [hf' o [] (by rw [ht'] at ho; rw [ho, rotateOut_tgt_length]), hiw]
    refine ⟨fm'', hr'', hnode', hag.trans (ha₁.rotateOut _), fun i hi => ?_, ⟨more, ?_⟩, ?_, hg', hu',
      ?_, fun x hx => ?_⟩
    · rw [hearly i (by obtain ⟨n, en, -⟩ := (Record.grows_sbCupsP fi s.program l 0 s).2
                       have : s₁.exprs = s.exprs ++ n := en
                       rw [this]; simp; omega), hc₃ i hi]
    · rw [hprog, hc₅]
    · rcases hnew with h | h
      · rcases hn₁ with h' | h'
        · left; rw [h, h']
        · right; rw [h]; exact h'
      · right
        obtain ⟨n, en, -⟩ := (Record.grows_sbCupsP fi s.program l 0 s).2
        have : s₁.exprs = s.exprs ++ n := en
        rw [this] at h; simp at h; omega
    · rw [hf'']
      refine uniq_map_replace hu₁ ?_
      rcases hnew with h | h
      · exact .inl h
      · exact .inr fun y hy => by have := hc.nodes y hy; omega
    · rw [hf''] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      by_cases e : y.node = fm₁.node
      · rw [_root_.if_pos e]; exact .inl rfl
      · rw [_root_.if_neg e]
        rcases hsub₁ y hy with e' | h
        · exact absurd (congrArg BVForm.node e') e
        · exact .inr h

end SymPlGH.Paper.Section14Record
