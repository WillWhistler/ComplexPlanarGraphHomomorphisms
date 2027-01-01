module

public import SymPlGH.Paper.Section14RecordContentFaceWords
public import SymPlGH.Paper.Section14RecordMoveShadedCupsPieces

/-!
# The merged content with its form, group by group (proof of Lemma 14.23, `Boxes`)

Through the pipeline of the merged content (`Record.sbPipe`) the record keeps the invariants of the expressions and
forms (`Record.GState`), and the content of the merged face reads, group by group of its items, the strings of the
pieces of the two contents: before the closings (`Record.sbPipe₆`), the entries of the second face before `P_x`, the
items past which it was rotated, the cups of `pI`, the dual cups of `pL`, the rest of the entry of `Q_y` and the
entries before it, the items past which the first content was rotated, the cups of `pL`, the dual cups of `pI` and
the rest of the entry of `P_x` (`Record.sbPre`, `sbPipe₆_words`). When these groups, merged, are the strings `V` of
the items of the merged reading, and the removed crossings find their two sides next to each other in it, the
closings take these sides out (`sbPipe_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Words of lists -/

/-- The groups of one word each. -/
def singleGroups (L : List Word) : List (List Word) := L.map fun w => [w]

theorem flatten_singleGroups (L : List Word) : (singleGroups L).flatten = L := by
  induction L with
  | nil => rfl
  | cons w L ih => simp [singleGroups] at ih ⊢; exact ih

theorem dualWord_flatten : ∀ L : List Word, WordNode.dualWord L.flatten = (L.map WordNode.dualWord).reverse.flatten
  | [] => rfl
  | w :: L => by
    simp only [List.flatten_cons, List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, ← dualWord_flatten L]
    simp [WordNode.dualWord]

/-- The strings of the items of a contour. -/
def cupWords (ws : WordProgram) (l : List (ℕ × Bool)) : List Word := l.map fun x => crossWord ws x.1 x.2

/-- The duals of the strings of the items of a contour, the last first. -/
def dualCupWords (ws : WordProgram) (l : List (ℕ × Bool)) : List Word :=
  (l.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)).reverse

/-- The strings of a contour when its string has a node, nothing otherwise. -/
def cupWordsO (ws : WordProgram) (o : Option ℕ) (l : List (ℕ × Bool)) : List Word :=
  match o with
  | some _ => cupWords ws l
  | none => []

/-- The duals of the strings of a contour when its string has a node, nothing otherwise. -/
def dualCupWordsO (ws : WordProgram) (o : Option ℕ) (l : List (ℕ × Bool)) : List Word :=
  match o with
  | some _ => dualCupWords ws l
  | none => []

theorem itemsString_eq_cupWords (ws : WordProgram) (l : List (ℕ × Bool)) :
    itemsString ws l = (cupWords ws l).flatten := by
  simp [itemsString, cupWords, List.flatMap]

theorem cupWords_grow {ws more : WordProgram} {l : List (ℕ × Bool)} (h : ∀ x ∈ l, x.1 < ws.length) :
    cupWords (ws ++ more) l = cupWords ws l :=
  List.map_congr_left fun x hx => by
    unfold crossWord; rw [WordProgram.word_append _ _ (h x hx)]

theorem dualCupWords_grow {ws more : WordProgram} {l : List (ℕ × Bool)} (h : ∀ x ∈ l, x.1 < ws.length) :
    dualCupWords (ws ++ more) l = dualCupWords ws l := by
  unfold dualCupWords
  congr 1
  exact List.map_congr_left fun x hx => by
    unfold crossWord; rw [WordProgram.word_append _ _ (h x hx)]

/-! ## The cups of a contour, nested -/

namespace Record.FaceW

/-- **The nested cups of the pieces of a string** insert the strings of the items of its contour and, after them,
their duals the last first. -/
theorem sbCupsP (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen) {fi : ℕ}
    (ws : WordProgram) :
    ∀ (pn : List ℕ) (l : List (ℕ × Bool)) (A D X : List Word) (s : Record) (pos : ℕ),
      s.GState K Kt letters bank Gen →
      fi < s.faces.length → s.program = ws → s.FaceW K fi (A ++ D ++ X) → pos = (A.map List.length).sum →
      List.Forall₂ (fun p x => p < ws.length ∧ ws.word p = crossWord ws x.1 x.2) pn l →
      (Record.sbCupsP fi ws pn pos s).GState K Kt letters bank Gen ∧
        (Record.sbCupsP fi ws pn pos s).FaceW K fi (A ++ cupWords ws l ++ dualCupWords ws l ++ D ++ X) ∧
        (Record.sbCupsP fi ws pn pos s).program = ws ∧ s.FaceStep (Record.sbCupsP fi ws pn pos s) fi
  | [], [], A, D, X, s, pos, hg, hfi, hp, h, _, _ => by
    refine ⟨hg, by simpa [cupWords, dualCupWords, Record.sbCupsP] using h, hp, Record.FaceStep.refl s fi hfi⟩
  | q :: pn, x :: l, A, D, X, s, pos, hg, hfi, hp, h, hpos, .cons hx hc => by
    have h' : s.FaceW K fi (A ++ (D ++ X)) := by simpa [List.append_assoc] using h
    obtain ⟨g₁, f₁, -, p₁, st₁⟩ := cupFace hg hdim PL M hfi h' (P := q) (by rw [hp]; exact hx.1)
    rw [← hpos] at g₁ f₁ p₁ st₁
    have hfi₁ : fi < (s.cupFace q fi pos).faces.length := by rw [st₁.faces]; simpa using hfi
    have hw : s.program.word q = crossWord ws x.1 x.2 := by rw [hp]; exact hx.2
    rw [hw] at f₁
    obtain ⟨g₂, f₂, p₂, st₂⟩ := sbCupsP hdim PL M ws pn l (A ++ [crossWord ws x.1 x.2])
      ([WordNode.dualWord (crossWord ws x.1 x.2)] ++ D) X (s.cupFace q fi pos)
      (pos + (crossWord ws x.1 x.2).length) g₁ hfi₁ (by rw [p₁, hp]) (by simpa [List.append_assoc] using f₁)
      (by simp [hpos]) hc
    have hrw : Record.sbCupsP fi ws (q :: pn) pos s = Record.sbCupsP fi ws pn (pos + (crossWord ws x.1 x.2).length)
        (s.cupFace q fi pos) := by rw [Record.sbCupsP, hx.2]
    rw [hrw]
    refine ⟨g₂, by simpa [cupWords, dualCupWords, List.append_assoc] using f₂, p₂, ?_⟩
    exact st₁.trans hfi (fun h hh => (hg.below.forms h hh).1) st₂

/-- **The cup of a string, piece by piece, rotated past the string**: the duals of the strings of the contour, the
last first, then the old groups, then the strings of the contour. -/
theorem sbWrapF (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {fi : ℕ} {s : Record} (hg : s.GState K Kt letters bank Gen)
    (hfi : fi < s.faces.length) {X : List Word} (h : s.FaceW K fi X) (pn : List ℕ) (l : List (ℕ × Bool))
    (o : Option ℕ) (hpo : ∀ p, o = some p → p < s.program.length)
    (hwo : ∀ p, o = some p → s.program.word p = itemsString s.program l)
    (hl : List.Forall₂ (fun p x => p < s.program.length ∧ s.program.word p = crossWord s.program x.1 x.2) pn l) :
    (Record.sbWrapF ops fi pn o s).GState K Kt letters bank Gen ∧
      (Record.sbWrapF ops fi pn o s).FaceW K fi (dualCupWordsO s.program o l ++ X ++ cupWordsO s.program o l) ∧
      (∃ more : WordProgram, (Record.sbWrapF ops fi pn o s).program = s.program ++ more) ∧
      s.FaceStep (Record.sbWrapF ops fi pn o s) fi := by
  cases o with
  | none =>
    refine ⟨hg, by simpa [dualCupWordsO, cupWordsO, Record.sbWrapF] using h, ⟨[], by simp [Record.sbWrapF]⟩,
      Record.FaceStep.refl s fi hfi⟩
  | some p =>
    obtain ⟨g₁, f₁, p₁, st₁⟩ := sbCupsP (bank := bank) hdim PL M s.program pn l [] [] X s 0 hg hfi rfl
      (by simpa using h) rfl hl
    have hfi₁ : fi < (Record.sbCupsP fi s.program pn 0 s).faces.length := by rw [st₁.faces]; simpa using hfi
    have hpw : (Item.node p false).word (Record.sbCupsP fi s.program pn 0 s).program =
        (cupWords s.program l).flatten := by
      rw [p₁]; show s.program.word p = _; rw [hwo p rfl, itemsString_eq_cupWords]
    have hel : List.Forall₂ (fun (x : List Word) (it : Item) =>
        it.InProgram (Record.sbCupsP fi s.program pn 0 s).program ∧
        (∀ a, it = .wire a → a.1 ∈ letters) ∧ it.word (Record.sbCupsP fi s.program pn 0 s).program = x.flatten)
        [cupWords s.program l] [Item.node p false] := by
      refine .cons ⟨?_, ?_, hpw⟩ .nil
      · rw [p₁]; exact hpo p rfl
      · intro a e; cases e
    obtain ⟨g₂, f₂, -, ⟨more, -, p₂⟩, st₂⟩ := rotItems hK hdim PL ops hrot M hbl [cupWords s.program l]
      [Item.node p false] (Record.sbCupsP fi s.program pn 0 s) (dualCupWords s.program l ++ X) g₁ hfi₁
      (by simpa [List.append_assoc] using f₁) hel
    have e : Record.sbWrapF ops fi pn (some p) s =
        Record.rotItems ops fi [Item.node p false] (Record.sbCupsP fi s.program pn 0 s) := rfl
    rw [e]
    refine ⟨g₂, by simpa [dualCupWordsO, cupWordsO, List.append_assoc] using f₂, ⟨more, by rw [p₂, p₁]⟩, ?_⟩
    exact st₁.trans hfi (fun h hh => (hg.below.forms h hh).1) st₂

end Record.FaceW

/-! ## The pipeline before the closings -/

namespace Record

variable (r : Record) (d : ℕ)

/-- The rest of the entry of `Q_y` after the items of `I`, then the entries before it. -/
def sbY₁ : List RItem :=
  ((r.sbF₁ d).2.1.getD ((r.sbF₁ d).1.idxOf (r.graph.sbQ d)) []).drop (stretchItemsOf (r.sbParts d).I).length ++
    ((r.sbF₁ d).2.1.take ((r.sbF₁ d).1.idxOf (r.graph.sbQ d))).reverse.flatten

/-- The entries of the second face before the entry of `P_x`. -/
def sbZ₂ : List RItem := ((r.sbF₂ d).2.1.take ((r.sbF₂ d).1.idxOf (r.graph.sbP d))).reverse.flatten

/-- The contour of the trees of the left side. -/
abbrev sbLc : List (ℕ × Bool) := stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)

/-- The contour of `I`. -/
abbrev sbIc : List (ℕ × Bool) := stretchContour (r.sbParts d).I

variable (ops : KitFormOps K Kt letters bank Gen)

/-- **The pipeline of the merged content before the closings.** -/
def sbPipe₆ : Record :=
  let r₀ := r.sbScratch d
  let r₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) r₀
  let r₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁
  let r₃ := sbWrapF ops 0 (r.sbLeftPieces d)
    (r.sbParts d).sLL.1 r₂
  let r₄ := sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃
  let r₅ := (r₄.sbJuxt ops 1 0).dropFace 0
  Record.rotItems ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf) r₅

theorem sbPipe_eq : r.sbPipe d ops = Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) (r.sbPipe₆ d ops) := rfl

/-- **The strings of the groups of the merged content before the closings.** -/
def sbPre : List Word :=
  (r.sbZ₂ d).map r.itemWord ++ (r.sbRot₂ d).map r.itemWord ++
    cupWordsO (r.sb d).program (r.sbParts d).sI.1 (r.sbIc d) ++
    dualCupWordsO (r.sb d).program (r.sbParts d).sLL.1 (r.sbLc d) ++ (r.sbY₁ d).map r.itemWord ++
    (r.sbRot₁ d).map r.itemWord ++ cupWordsO (r.sb d).program (r.sbParts d).sLL.1 (r.sbLc d) ++
    dualCupWordsO (r.sb d).program (r.sbParts d).sI.1 (r.sbIc d) ++ (r.sbRest₂ d).map r.itemWord

end Record

/-! ## The chain -/

theorem Record.faceReading_rot_split {f : List ℕ × List (List RItem) × ℕ}
    (hlen : f.2.1.length = f.1.length) {i : ℕ} (hi : i ∈ f.1) (n : ℕ) :
    Record.faceReading f = ((f.2.1.drop (f.1.idxOf i + 1)).reverse.flatten ++ (f.2.1.getD (f.1.idxOf i) []).take n) ++
      ((f.2.1.getD (f.1.idxOf i) []).drop n ++ (f.2.1.take (f.1.idxOf i)).reverse.flatten) := by
  have hj : f.1.idxOf i < f.2.1.length := by rw [hlen]; exact List.idxOf_lt_length_of_mem hi
  rw [Record.faceReading, reverse_flatten_split f.2.1 _ hj, List.getD_eq_getElem _ _ hj]
  conv_lhs => rw [← List.take_append_drop n f.2.1[f.1.idxOf i]]
  simp only [List.append_assoc]

theorem forall₂_singleGroups {ws : WordProgram} {W : RItem → Word} {g : RItem → Item} {P : Item → Prop} :
    ∀ l : List RItem, (∀ x ∈ l, P (g x) ∧ (g x).word ws = W x) →
      List.Forall₂ (fun (x : List Word) (it : Item) => P it ∧ it.word ws = x.flatten) (singleGroups (l.map W))
        (l.map g)
  | [], _ => .nil
  | x :: l, h => .cons ⟨(h x List.mem_cons_self).1, by simp [(h x List.mem_cons_self).2]⟩
      (forall₂_singleGroups l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem Record.FaceStep.faces_length {s s' : Record} {fi : ℕ} (h : s.FaceStep s' fi) :
    s'.faces.length = s.faces.length := by rw [h.faces]; simp

/-! ## The closings -/

/-- **The two sides of every removed crossing stand next to each other in the reading**, the near side reading the
string closed against and the far side its dual, once the earlier crossings are taken out; `V` gives the strings of the
items. -/
def SbClosesItems (ws : WordProgram) (V : RItem → Word) : List (ℕ × ℕ × Bool) → List RItem → Prop
  | [], _ => True
  | (key, p, inv) :: rest, its => ∃ (N : List RItem) (a b : RItem) (C : List RItem), its = N ++ a :: b :: C ∧
      (∀ x ∈ N, x.key ≠ key) ∧ a.key = key ∧ b.key = key ∧ (∀ x ∈ C, x.key ≠ key) ∧
      V a = closeWord ws p (!inv) ∧ V b = WordNode.dualWord (closeWord ws p (!inv)) ∧
      SbClosesItems ws V rest (N ++ C)

/-- The reading with the items of the removed crossings taken out, one crossing after the other. -/
def stubsFilter : List (ℕ × ℕ × Bool) → List RItem → List RItem
  | [], its => its
  | (key, _, _) :: rest, its => stubsFilter rest (its.filter fun it => decide (it.key ≠ key))

theorem stubsFilter_eq : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem),
    stubsFilter l its = its.filter fun it => decide (it.key ∉ l.map Prod.fst)
  | [], its => by simp [stubsFilter]
  | (key, p, inv) :: rest, its => by
    rw [stubsFilter, stubsFilter_eq rest, List.filter_filter]
    congr 1; funext it
    by_cases e : it.key = key <;> simp [e]

theorem takeWhile_split {key : ℕ} {N : List RItem} {a : RItem} {T : List RItem} (hN : ∀ x ∈ N, x.key ≠ key)
    (ha : a.key = key) : (N ++ a :: T).takeWhile (fun it => decide (it.key ≠ key)) = N := by
  induction N with
  | nil => simp [List.takeWhile, ha]
  | cons x N ih =>
    simp only [List.cons_append, List.takeWhile_cons, decide_eq_true_eq]
    rw [if_pos (hN x List.mem_cons_self), ih fun y hy => hN y (List.mem_cons_of_mem _ hy)]

theorem filter_split {key : ℕ} {N : List RItem} {a b : RItem} {C : List RItem} (hN : ∀ x ∈ N, x.key ≠ key)
    (ha : a.key = key) (hb : b.key = key) (hC : ∀ x ∈ C, x.key ≠ key) :
    (N ++ a :: b :: C).filter (fun it => decide (it.key ≠ key)) = N ++ C := by
  rw [List.filter_append, List.filter_cons, List.filter_cons, List.filter_eq_self.mpr (by simpa using hN),
    List.filter_eq_self.mpr (by simpa using hC)]
  simp [ha, hb]

namespace Record.FaceW

/-- **The closings of the removed crossings take their sides out.** -/
theorem sbCloses (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen)
    (ws : WordProgram) (V : RItem → Word) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (s : Record), s.GState K Kt letters bank Gen →
      0 < s.faces.length → (∃ more : WordProgram, s.program = ws ++ more) → (∀ x ∈ l, x.2.1 < ws.length) →
      s.FaceW K 0 (its.map V) → (∀ x ∈ its, (V x).length = (ws.word x.node).length) → SbClosesItems ws V l its →
      (Record.sbCloses ws 0 l its s).GState K Kt letters bank Gen ∧
        (Record.sbCloses ws 0 l its s).FaceW K 0 ((stubsFilter l its).map V) ∧
        (∃ more : WordProgram, (Record.sbCloses ws 0 l its s).program = ws ++ more) ∧
        s.FaceStep (Record.sbCloses ws 0 l its s) 0
  | [], its, s, hg, hfi, hp, _, h, _, _ => ⟨hg, h, hp, Record.FaceStep.refl s 0 hfi⟩
  | (key, p, inv) :: rest, its, s, hg, hfi, ⟨more, hp⟩, hl, h, hV, ⟨N, a, b, C, hits, hN, ha, hb, hC, hVa, hVb, hrest⟩ => by
    subst hits
    have hpl : p < ws.length := hl _ List.mem_cons_self
    have hps : p < s.program.length := by rw [hp]; simp; omega
    have hcw : closeWord s.program p (!inv) = closeWord ws p (!inv) := by rw [hp]; exact closeWord_append _ _ hpl _
    have h' : s.FaceW K 0 (N.map V ++ [closeWord s.program p (!inv), WordNode.dualWord (closeWord s.program p (!inv))] ++
        C.map V) := by
      rw [hcw, ← hVa, show WordNode.dualWord (V a) = V b by rw [hVa, hVb]]; simpa [List.append_assoc] using h
    obtain ⟨g₁, f₁, -, ⟨m₁, -, p₁⟩, st₁⟩ := sbClose hg hdim PL M hfi hps (!inv) h'
    have hpos : sbItemsLen ws ((N ++ a :: b :: C).takeWhile fun it => decide (it.key ≠ key)) =
        ((N.map V).map List.length).sum := by
      rw [takeWhile_split hN ha, sbItemsLen, List.map_map]
      congr 1
      exact List.map_congr_left fun x hx => by simp [hV x (by simp [hx])]
    have hrw : Record.sbCloses ws 0 ((key, p, inv) :: rest) (N ++ a :: b :: C) s =
        Record.sbCloses ws 0 rest ((N ++ a :: b :: C).filter fun it => decide (it.key ≠ key))
          (s.sbClose 0 (sbItemsLen ws ((N ++ a :: b :: C).takeWhile fun it => decide (it.key ≠ key))) p (!inv)) := rfl
    rw [hrw, hpos, filter_split hN ha hb hC]
    have hfi₁ : 0 < (s.sbClose 0 ((N.map V).map List.length).sum p (!inv)).faces.length := by
      rw [st₁.faces_length]; exact hfi
    obtain ⟨g₂, f₂, p₂, st₂⟩ := sbCloses hdim PL M ws V rest (N ++ C) _ g₁ hfi₁ ⟨more ++ m₁, by rw [p₁, hp,
      List.append_assoc]⟩ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by rw [List.map_append]; exact f₁)
      (fun x hx => hV x (by simp at hx ⊢; tauto)) hrest
    refine ⟨g₂, ?_, p₂, st₁.trans hfi (fun h hh => (hg.below.forms h hh).1) st₂⟩
    rw [stubsFilter, filter_split hN ha hb hC]; exact f₂

end Record.FaceW

section Chain

variable {r : Record} {d : ℕ}

/-- **The merged content before the closings, group by group**: the pipeline keeps the invariants of the expressions,
and the content of its face `0` reads the strings `Record.sbPre`. -/
theorem sbPipe₆_words (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hFS : SBFaceShape r d) :
    (r.sbPipe₆ d ops).GState K Kt letters (kbank K) (kgen K) ∧ (r.sbPipe₆ d ops).FaceW K 0 (r.sbPre d) ∧
      (∃ more : WordProgram, (r.sbPipe₆ d ops).program = (r.sb d).program ++ more) ∧
      0 < (r.sbPipe₆ d ops).faces.length := by
  obtain ⟨more₀, hm₀⟩ := (Record.sb_extends hI d).program
  have h₁ : r.sbF₁ d ∈ r.faces := by
    unfold Record.sbF₁; rw [List.getD_eq_getElem _ _ hFS.i₁_lt]; exact List.getElem_mem _
  have h₂ : r.sbF₂ d ∈ r.faces := by
    unfold Record.sbF₂; rw [List.getD_eq_getElem _ _ hFS.i₂_lt]; exact List.getElem_mem _
  have hpi := Record.sb_pipeItems hI d h₁ h₂
  obtain ⟨hwL, hlL, hwI, hlI⟩ := Record.sb_cupsHyps hI d
  -- the items of the faces
  have hall : ∀ f ∈ r.faces, ∀ x ∈ f.2.1.flatten, x ∈ r.allItems := fun f hf x hx =>
    List.mem_flatMap.mpr ⟨f, hf, hx⟩
  have hword : ∀ x ∈ r.allItems, ∀ more : WordProgram, (r.itemOf x).word (r.program ++ more) = r.itemWord x := by
    intro x hx more
    rw [Record.itemWord_eq_itemOf]
    refine Item.word_append _ _ _ ?_
    have := Record.item_node_lt hI hx
    unfold Record.itemOf; split <;> (show x.node < _; omega)
  have hR₁ : ∀ x ∈ r.sbRot₁ d, x ∈ r.allItems := fun x hx => hall _ h₁ x (rot_mem_flatten _ _ _ (.inl hx))
  have hR₂ : ∀ x ∈ r.sbRot₂ d, x ∈ r.allItems := fun x hx => hall _ h₂ x (rot_mem_flatten _ _ _ (.inl hx))
  have hR₆ : ∀ x ∈ r.sbRest₂ d, x ∈ r.allItems := fun x hx => hall _ h₂ x (rot_mem_flatten _ _ _ (.inr hx))
  have hwd : ∀ x ∈ r.allItems, ∀ more : WordProgram, (r.itemOf x).word ((r.sb d).program ++ more) = r.itemWord x := by
    intro x hx more; rw [hm₀, List.append_assoc]; exact hword x hx _
  have m₁i : ∀ {x : RItem}, x ∈ r.sbRot₁ d → r.itemOf x ∈ (r.sbRot₁ d).map r.itemOf ++ (r.sbRot₂ d).map r.itemOf ++
      r.sbIts₆ d := fun hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hx))
  have m₂i : ∀ {x : RItem}, x ∈ r.sbRot₂ d → r.itemOf x ∈ (r.sbRot₁ d).map r.itemOf ++ (r.sbRot₂ d).map r.itemOf ++
      r.sbIts₆ d := fun hx => List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hx))
  have m₆i : ∀ {x : RItem}, x ∈ r.sbRest₂ d → r.itemOf x ∈ (r.sbRot₁ d).map r.itemOf ++ (r.sbRot₂ d).map r.itemOf ++
      r.sbIts₆ d := fun hx => by
    unfold Record.sbIts₆; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hx))
  -- the scratch record
  set s₀ := r.sbScratch d
  have hg₀ : s₀.GState K Kt letters (kbank K) (kgen K) := Record.sbScratch_gstate hI hfs hK hon hFS
  have hl₀ : 2 ≤ s₀.faces.length := by show 2 ≤ (r.sbF₁ d :: r.sbF₂ d :: r.sbRestFaces d).length; simp
  have hp₀ : s₀.program = (r.sb d).program := rfl
  have fw₁ : s₀.FaceW K 0 ((r.sbRot₁ d).map r.itemWord ++ (r.sbY₁ d).map r.itemWord) := by
    have := Record.FaceW.of_runInv hI hfs hK h₁ (s := s₀) ⟨more₀, hm₀⟩ rfl rfl (fi := 0) rfl
    have e : Record.faceReading (r.sbF₁ d) = r.sbRot₁ d ++ r.sbY₁ d :=
      Record.faceReading_rot_split (hI.facesNodup.2.2 _ h₁) hFS.q_mem (stretchItemsOf (r.sbParts d).I).length
    rw [e, List.map_append] at this
    exact this
  have fw₂ : s₀.FaceW K 1 ((r.sbRot₂ d).map r.itemWord ++ ((r.sbRest₂ d).map r.itemWord ++ (r.sbZ₂ d).map r.itemWord)) := by
    have := Record.FaceW.of_runInv hI hfs hK h₂ (s := s₀) ⟨more₀, hm₀⟩ rfl rfl (fi := 1) rfl
    have e : Record.faceReading (r.sbF₂ d) = r.sbRot₂ d ++ (r.sbRest₂ d ++ r.sbZ₂ d) :=
      Record.faceReading_rot_split (hI.facesNodup.2.2 _ h₂) hFS.p_mem (stretchItemsOf (r.sbParts d).J).length
    rw [e, List.map_append, List.map_append] at this
    exact this
  -- step 1: the first content rotated
  have hf₁ : List.Forall₂ (fun (x : List Word) (it : Item) => (it.InProgram s₀.program ∧
      (∀ a, it = .wire a → a.1 ∈ letters)) ∧ it.word s₀.program = x.flatten)
      (singleGroups ((r.sbRot₁ d).map r.itemWord)) ((r.sbRot₁ d).map r.itemOf) :=
    forall₂_singleGroups _ fun x hx => ⟨⟨(hpi _ (m₁i hx)).1, fun a e => absurd e ((hpi _ (m₁i hx)).2 a)⟩,
      by rw [hp₀]; simpa using hwd x (hR₁ x hx) []⟩
  obtain ⟨g₁, f₁, -, ⟨m₁, -, p₁⟩, st₁⟩ := Record.FaceW.rotItems hK hdim PL ops hrot M hbl (fi := 0)
    (singleGroups ((r.sbRot₁ d).map r.itemWord)) _ s₀ _ hg₀ (by omega)
    (by rw [flatten_singleGroups]; exact fw₁) (hf₁.imp fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
  rw [flatten_singleGroups] at f₁
  set s₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) s₀
  have hl₁ : 2 ≤ s₁.faces.length := by rw [st₁.faces_length]; exact hl₀
  have fw₂' := Record.FaceW.frame (fi := 0) (fj := 1) hg₀ g₁ st₁ (by omega) (by omega) (by omega) fw₂
  -- step 2: the second content rotated
  have hf₂ : List.Forall₂ (fun (x : List Word) (it : Item) => (it.InProgram s₁.program ∧
      (∀ a, it = .wire a → a.1 ∈ letters)) ∧ it.word s₁.program = x.flatten)
      (singleGroups ((r.sbRot₂ d).map r.itemWord)) ((r.sbRot₂ d).map r.itemOf) :=
    forall₂_singleGroups _ fun x hx => ⟨⟨by rw [p₁]; exact (hpi _ (m₂i hx)).1.append _,
      fun a e => absurd e ((hpi _ (m₂i hx)).2 a)⟩,
      by rw [p₁, hp₀]; exact hwd x (hR₂ x hx) _⟩
  obtain ⟨g₂, f₂, -, ⟨m₂, -, p₂⟩, st₂⟩ := Record.FaceW.rotItems hK hdim PL ops hrot M hbl (fi := 1)
    (singleGroups ((r.sbRot₂ d).map r.itemWord)) _ s₁ _ g₁ (by omega)
    (by rw [flatten_singleGroups]; exact fw₂') (hf₂.imp fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
  rw [flatten_singleGroups] at f₂
  set s₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) s₁
  have hl₂ : 2 ≤ s₂.faces.length := by rw [st₂.faces_length]; exact hl₁
  have f₁' := Record.FaceW.frame (fi := 1) (fj := 0) g₁ g₂ st₂ (by omega) (by omega) (by omega) f₁
  have hp₂ : s₂.program = (r.sb d).program ++ (m₁ ++ m₂) := by simp [p₂, p₁, hp₀]
  -- step 3: the first content wrapped
  have hc_l : ∀ x ∈ r.sbLc d, x.1 < (r.sb d).program.length := fun x hx => (hlL x hx).1
  have hcI : ∀ x ∈ r.sbIc d, x.1 < (r.sb d).program.length := fun x hx => (hlI x hx).1
  obtain ⟨g₃, f₃, ⟨m₃, p₃⟩, st₃⟩ := Record.FaceW.sbWrapF hK hdim PL ops hrot M hbl (fi := 0) g₂ (by omega) f₁'
    (r.sbLeftPieces d) (r.sbLc d)
    (r.sbParts d).sLL.1 (fun p hp => by rw [hp₂]; have := Record.sb_pL_lt hI d p hp; simp; omega)
    (fun p hp => by
      rw [hp₂, WordProgram.word_append _ _ (Record.sb_pL_lt hI d p hp), hwL p hp, itemsString_grow _ _ _ hc_l])
    (Record.sb_pieceHyps hI d ⟨_, hp₂⟩).1
  set s₃ := Record.sbWrapF ops 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1 s₂
  have hl₃ : 2 ≤ s₃.faces.length := by rw [st₃.faces_length]; exact hl₂
  have f₂' := Record.FaceW.frame (fi := 0) (fj := 1) g₂ g₃ st₃ (by omega) (by omega) (by omega) f₂
  have hp₃ : s₃.program = (r.sb d).program ++ (m₁ ++ m₂ ++ m₃) := by rw [p₃, hp₂]; simp
  -- step 4: the second content wrapped
  obtain ⟨g₄, f₄, ⟨m₄, p₄⟩, st₄⟩ := Record.FaceW.sbWrapF hK hdim PL ops hrot M hbl (fi := 1) g₃ (by omega) f₂'
    (r.sbIPieces d) (r.sbIc d)
    (r.sbParts d).sI.1 (fun p hp => by rw [hp₃]; have := Record.sb_pI_lt hI d p hp; simp; omega)
    (fun p hp => by
      rw [hp₃, WordProgram.word_append _ _ (Record.sb_pI_lt hI d p hp), hwI p hp, itemsString_grow _ _ _ hcI])
    (Record.sb_pieceHyps hI d ⟨_, hp₃⟩).2
  set s₄ := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 s₃
  have hl₄ : 2 ≤ s₄.faces.length := by rw [st₄.faces_length]; exact hl₃
  have f₃' := Record.FaceW.frame (fi := 1) (fj := 0) g₃ g₄ st₄ (by omega) (by omega) (by omega) f₃
  have hp₄ : s₄.program = (r.sb d).program ++ (m₁ ++ m₂ ++ m₃ ++ m₄) := by rw [p₄, hp₃]; simp
  -- the words after the wraps, on the program of the move
  have eL : ∀ more, cupWordsO ((r.sb d).program ++ more) (r.sbParts d).sLL.1 (r.sbLc d) =
      cupWordsO (r.sb d).program (r.sbParts d).sLL.1 (r.sbLc d) := fun more => by
    unfold cupWordsO; split
    · exact cupWords_grow hc_l
    · rfl
  have eL' : ∀ more, dualCupWordsO ((r.sb d).program ++ more) (r.sbParts d).sLL.1 (r.sbLc d) =
      dualCupWordsO (r.sb d).program (r.sbParts d).sLL.1 (r.sbLc d) := fun more => by
    unfold dualCupWordsO; split
    · exact dualCupWords_grow hc_l
    · rfl
  have eI : ∀ more, cupWordsO ((r.sb d).program ++ more) (r.sbParts d).sI.1 (r.sbIc d) =
      cupWordsO (r.sb d).program (r.sbParts d).sI.1 (r.sbIc d) := fun more => by
    unfold cupWordsO; split
    · exact cupWords_grow hcI
    · rfl
  have eI' : ∀ more, dualCupWordsO ((r.sb d).program ++ more) (r.sbParts d).sI.1 (r.sbIc d) =
      dualCupWordsO (r.sb d).program (r.sbParts d).sI.1 (r.sbIc d) := fun more => by
    unfold dualCupWordsO; split
    · exact dualCupWords_grow hcI
    · rfl
  rw [hp₂, eL, eL'] at f₃'
  rw [hp₃, eI, eI'] at f₄
  -- step 5: the juxtaposition
  obtain ⟨g₅, f₅, -, ⟨m₅, p₅⟩, fa₅⟩ := Record.FaceW.juxt g₄ hdim ops M hbl hl₄ f₄ f₃'
  have hJ : s₄.sbJuxt ops 1 0 = s₄.mgJuxt ops 1 0 := rfl
  set s₅ := (s₄.sbJuxt ops 1 0).dropFace 0
  have hp₅ : s₅.program = (r.sb d).program ++ (m₁ ++ m₂ ++ m₃ ++ m₄ ++ m₅) := by
    show ((s₄.mgJuxt ops 1 0).dropFace 0).program = _; rw [p₅, hp₄]; simp
  have hl₅ : 0 < s₅.faces.length := by
    show 0 < ((s₄.mgJuxt ops 1 0).dropFace 0).faces.length
    rw [fa₅, List.eraseIdx_zero, List.length_tail, List.length_modify]; omega
  -- step 6: the rotation to the reading
  set its₆ := (match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++
    (r.sbRest₂ d).map r.itemOf
  set B₆ : List (List Word) := (match (r.sbParts d).sI.1 with
    | some _ => [dualCupWords (r.sb d).program (r.sbIc d)] | none => []) ++ singleGroups ((r.sbRest₂ d).map r.itemWord)
  have hB₆ : B₆.flatten = dualCupWordsO (r.sb d).program (r.sbParts d).sI.1 (r.sbIc d) ++ (r.sbRest₂ d).map r.itemWord := by
    simp only [B₆, List.flatten_append, flatten_singleGroups, dualCupWordsO]
    split <;> simp
  have hf₆ : List.Forall₂ (fun (x : List Word) (it : Item) => it.InProgram s₅.program ∧
      (∀ a, it = .wire a → a.1 ∈ letters) ∧ it.word s₅.program = x.flatten) B₆ its₆ := by
    have hrest : List.Forall₂ (fun (x : List Word) (it : Item) => it.InProgram s₅.program ∧
        (∀ a, it = .wire a → a.1 ∈ letters) ∧ it.word s₅.program = x.flatten)
        (singleGroups ((r.sbRest₂ d).map r.itemWord)) ((r.sbRest₂ d).map r.itemOf) :=
      (forall₂_singleGroups (P := fun it => it.InProgram s₅.program ∧ (∀ a, it = .wire a → a.1 ∈ letters)) _
        fun x hx => ⟨⟨by rw [hp₅]; exact (hpi _ (m₆i hx)).1.append _,
          fun a e => absurd e ((hpi _ (m₆i hx)).2 a)⟩,
          by rw [hp₅]; exact hwd x (hR₆ x hx) _⟩).imp fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩
    simp only [B₆, its₆]
    split
    · next p hp =>
      refine .cons ⟨?_, ?_, ?_⟩ hrest
      · rw [hp₅]; have := Record.sb_pI_lt hI d p hp; show p < _; simp; omega
      · intro a e; cases e
      show WordNode.dualWord (s₅.program.word p) = _
      rw [hp₅, WordProgram.word_append _ _ (Record.sb_pI_lt hI d p hp), hwI p hp, itemsString_eq_cupWords,
        dualWord_flatten]
      simp [dualCupWords, cupWords, List.map_map, Function.comp_def]
    · exact hrest
  have f₅' : s₅.FaceW K 0 (B₆.flatten ++ ((r.sbZ₂ d).map r.itemWord ++ (r.sbRot₂ d).map r.itemWord ++
      cupWordsO (r.sb d).program (r.sbParts d).sI.1 (r.sbIc d) ++ dualCupWordsO (r.sb d).program (r.sbParts d).sLL.1 (r.sbLc d) ++
      (r.sbY₁ d).map r.itemWord ++ (r.sbRot₁ d).map r.itemWord ++
      cupWordsO (r.sb d).program (r.sbParts d).sLL.1 (r.sbLc d))) := by
    rw [hB₆]
    have := f₅
    simp only [List.append_assoc] at this ⊢
    exact this
  obtain ⟨g₆, f₆, -, ⟨m₆, -, p₆⟩, st₆⟩ := Record.FaceW.rotItems hK hdim PL ops hrot M hbl (fi := 0) B₆ its₆ s₅ _ g₅ hl₅ f₅' hf₆
  refine ⟨g₆, ?_, ⟨m₁ ++ m₂ ++ m₃ ++ m₄ ++ m₅ ++ m₆, ?_⟩, by
    show 0 < (Record.rotItems ops 0 its₆ s₅).faces.length
    rw [st₆.faces_length]; exact hl₅⟩
  · have e : r.sbPipe₆ d ops = Record.rotItems ops 0 its₆ s₅ := rfl
    rw [e]
    rw [hB₆] at f₆
    unfold Record.sbPre
    simp only [List.append_assoc] at f₆ ⊢
    exact f₆
  · show (Record.rotItems ops 0 its₆ s₅).program = _
    rw [p₆, hp₅]; simp

/-- **The removed crossings fit the letters of the reading** when their sides stand next to each other in it. -/
theorem SbClosesItems.fit {ws : WordProgram} {V : RItem → Word} :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem), SbClosesItems ws V l its →
      (∀ x ∈ its, (V x).length = (ws.word x.node).length) → SbClosesFit ws l its (its.flatMap V)
  | [], _, _, _ => trivial
  | (key, p, inv) :: rest, its, ⟨N, a, b, C, hits, hN, ha, hb, hC, hVa, hVb, hrest⟩, hV => by
    subst hits
    refine ⟨N.flatMap V, C.flatMap V, ?_, ?_, ?_⟩
    · rw [takeWhile_split hN ha, sbItemsLen, List.length_flatMap]
      congr 1
      exact List.map_congr_left fun x hx => hV x (by simp [hx])
    · simp [List.flatMap_append, hVa, hVb]
    · rw [filter_split hN ha hb hC, ← List.flatMap_append]
      exact SbClosesItems.fit rest (N ++ C) hrest fun x hx => hV x (by simp at hx ⊢; tauto)

/-- **The merged content with its form, group by group** (proof of Lemma 14.23, `Boxes`): when the groups of the
pipeline before the closings, merged, read the strings `V` of the items of the merged reading, and the removed
crossings find their two sides next to each other in it, the pipeline keeps the invariants of the expressions and its
content reads the strings of the items of the merged reading without the removed crossings. -/
theorem sbPipe_words (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hFS : SBFaceShape r d)
    (V : RItem → Word) (hB : ∃ B : List (List Word), r.sbPre d = B.flatten ∧ (r.sbReading₀ d).map V = B.map List.flatten)
    (hV : ∀ x ∈ r.sbReading₀ d, (V x).length = ((r.sb d).program.word x.node).length)
    (hfit : SbClosesItems (r.sb d).program V (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)) :
    (r.sbPipe d ops).GState K Kt letters (kbank K) (kgen K) ∧
      (r.sbPipe d ops).FaceW K 0 ((stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)).map V) ∧
      (∃ more : WordProgram, (r.sbPipe d ops).program = (r.sb d).program ++ more) := by
  obtain ⟨g₆, f₆, p₆, hfi⟩ := sbPipe₆_words hK hdim PL ops hrot M hbl hI hfs hon hFS
  obtain ⟨B, h₁, h₂⟩ := hB
  rw [h₁] at f₆
  have f₆' := f₆.coarsen
  rw [← h₂] at f₆'
  obtain ⟨g, f, p, -⟩ := Record.FaceW.sbCloses hdim PL M (r.sb d).program V _ _ _ g₆ hfi p₆
    (Record.sb_stub_lt hI d) f₆' hV hfit
  rw [Record.sbPipe_eq]
  exact ⟨g, f, p⟩

end Chain

end SymPlGH.Paper.Section14Record
