module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChain

/-!
# The expansion of the merged content of the shaded bigon (Lemma 14.9(a), Lemma 14.23)

The merged content of the shaded bigon (`Record.sbPipe`) is written by steps on the content of one face: rotations
(`Record.rotFace`, a node `rotate`), placed cups (`Record.cupFace`, a node `placeCup`) and closings
(`Record.sbClose`, a node `close`), and one juxtaposition (`Record.sbJuxt`, a node `juxt`). On the expansions with
markers, in any well-typed record that extends the record after the step, each step of one face takes the expansion
of the old content with its target items to that of the new content by a rotation `rotE`, a cup `cupStepM` or a
closing `capStepM`, with the ports cut from the target items (`SbStep`), and leaves the contents of the other faces
(`Record.FaceStepE`). So the expansion of the merged content is obtained from the expansions of the contents of the
two faces across the bigon by such steps, a juxtaposition of the second after the first, and such steps again
(`Record.nodeTagged_sbPipe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The expansion of a node with its target items**, the node reading no source. -/
def Record.ExpAt (R : Record) (c : ℕ) (x : CExpr P.R.signature) (t : List Item) : Prop :=
  Record.plusAt Cat (Cat.legTag R.program) K R c = some x ∧ R.exprLegs K c = some ([], t)

/-- **One step of a content on the expansions**: a rotation by the first `k` letters of the target items, a cup of
the string of `p` placed at the letter `n`, or a closing at the letter `pos` against the string of `p`, each with the
ports cut from the target items. -/
inductive SbStep (ws : WordProgram) : CExpr P.R.signature × List Item → CExpr P.R.signature × List Item → Prop
  | rot {x : CExpr P.R.signature} {t cY cC : List Item} (k : ℕ) (h : splitItems ws k t = some (cY, cC)) :
      SbStep ws (x, t) (Cat.rotE ws x (Cat.ports ws cY) (Cat.ports ws cC), cC ++ cY)
  | cup {x : CExpr P.R.signature} {t c₁ c₂ : List Item} (p n : ℕ) (h : splitItems ws n t = some (c₁, c₂)) :
      SbStep ws (x, t) (.comp x (Cat.cupStepM ws (Cat.ports ws c₁) (Cat.flatAddr ws p, false) (Cat.ports ws c₂)),
        c₁ ++ [Item.node p false, Item.node p true] ++ c₂)
  | close {x : CExpr P.R.signature} {t c₁ c₂ d₁ d₂ : List Item} (pos p : ℕ) (hp : p < ws.length)
      (h₁ : splitItems ws pos t = some (c₁, c₂)) (h₂ : splitItems ws (2 * (ws.word p).length) c₂ = some (d₁, d₂))
      (hw : itemsWord ws d₁ = ws.word p ++ WordNode.dualWord (ws.word p)) :
      SbStep ws (x, t) (.comp x (Cat.capStepM ws (Cat.ports ws c₁) (Cat.flatAddr ws p, true) (Cat.ports ws d₂)),
        c₁ ++ d₂)

/-- Steps of a content on the expansions. -/
abbrev SbSteps (ws : WordProgram) : CExpr P.R.signature × List Item → CExpr P.R.signature × List Item → Prop :=
  Relation.ReflTransGen (SbStep Cat ws)

/-- **A step of the content of the face `fi`** from `s` to `s'`: `s'` extends `s`, has as many faces, keeps the
contents of the other faces and the nodes of its forms below its expressions, and in every well-typed record that
extends `s'` the expansion of the new content comes from that of the old one by steps. -/
structure Record.FaceStepE (s s' : Record) (fi : ℕ) : Prop where
  ext : s.Extends s'
  faces : s'.faces.length = s.faces.length
  other : ∀ j, j ≠ fi → s'.contentOf j = s.contentOf j
  nodes : ∀ h ∈ s'.forms, h.node < s'.exprs.length
  exp : ∀ R : Record, s'.Extends R → R.WellTyped K → ∀ x t, Record.ExpAt Cat K R (s.contentOf fi) x t →
    ∃ x' t', SbSteps Cat R.program (x, t) (x', t') ∧ Record.ExpAt Cat K R (s'.contentOf fi) x' t'

variable {Cat K}

namespace Record.FaceStepE

theorem idle {s : Record} (fi : ℕ) (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) : Record.FaceStepE Cat K s s fi :=
  ⟨Record.extends_refl_mg s, rfl, fun _ _ => rfl, hn, fun _ _ _ x t h => ⟨x, t, Relation.ReflTransGen.refl, h⟩⟩

theorem andThen {s s' s'' : Record} {fi : ℕ} (h₁ : Record.FaceStepE Cat K s s' fi)
    (h₂ : Record.FaceStepE Cat K s' s'' fi) : Record.FaceStepE Cat K s s'' fi := by
  refine ⟨h₁.ext.trans_mg h₂.ext, h₂.faces.trans h₁.faces, fun j hj => (h₂.other j hj).trans (h₁.other j hj),
    h₂.nodes, fun R hR hT x t hx => ?_⟩
  obtain ⟨x₁, t₁, s₁, h₁'⟩ := h₁.exp R (h₂.ext.trans_mg hR) hT x t hx
  obtain ⟨x₂, t₂, s₂, h₂'⟩ := h₂.exp R hR hT x₁ t₁ h₁'
  exact ⟨x₂, t₂, s₁.trans s₂, h₂'⟩

/-- A step that leaves the expressions, the contents and the program. -/
theorem unchanged {s s' : Record} (fi : ℕ) (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (hp : s'.program = s.program)
    (he : s'.exprs = s.exprs) (hf : s'.forms = s.forms) (hfl : s'.faces.length = s.faces.length)
    (hc : ∀ j, s'.contentOf j = s.contentOf j) : Record.FaceStepE Cat K s s' fi := by
  refine ⟨⟨⟨[], by rw [hp, List.append_nil]⟩, ⟨[], by rw [he, List.append_nil]⟩⟩, hfl, fun j _ => hc j,
    fun h hh => by rw [he]; rw [hf] at hh; exact hn h hh, fun R _ _ x t hx => ⟨x, t, Relation.ReflTransGen.refl, ?_⟩⟩
  rw [hc]; exact hx

end Record.FaceStepE

/-! ## Faces -/

theorem Record.setContent_contentOf (s : Record) (fi c j : ℕ) :
    (s.setContent fi c).contentOf j = if j = fi ∧ fi < s.faces.length then c else s.contentOf j := by
  simp only [Record.setContent, Record.contentOf, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hj : j = fi
  · subst hj
    by_cases hl : j < s.faces.length
    · simp [hl]
    · simp [hl]
  · have hj' : fi ≠ j := fun h => hj h.symm
    simp [hj, hj']

theorem Record.setContent_faces_length (s : Record) (fi c : ℕ) : (s.setContent fi c).faces.length = s.faces.length := by
  simp [Record.setContent]

theorem Record.find?_node_eq {s : Record} {c : ℕ} {fm : BVForm} (h : s.formOfNode c = some fm) : fm.node = c := by
  have := List.find?_some h; simpa using this

/-- A node of the expressions at a given place of the pushed nodes. -/
theorem pushExprs_getElem? (s : Record) (es : List ENode) (i : ℕ) (e : ENode) (h : es[i]? = some e) :
    (s.pushExprs es).exprs[s.exprs.length + i]? = some e := by
  rw [Record.pushExprs_exprs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h

/-- **The expansion of a placed cup** with its items. -/
theorem plusAt_placeCup {R : Record} (hT : R.WellTyped K) {j p a n : ℕ} (he : R.exprs[j]? = some (.placeCup p a n))
    (ha : a < j) {x : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R a = some x)
    {ta : List Item} (hla : R.exprLegs K a = some ([], ta)) :
    ∃ c₁ c₂, splitItems R.program n ta = some (c₁, c₂) ∧
      R.exprLegs K j = some ([], c₁ ++ [Item.node p false, Item.node p true] ++ c₂) ∧
      Record.plusAt Cat (Cat.legTag R.program) K R j = some (.comp x
        (Cat.cupStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program p, false) (Cat.ports R.program c₂))) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  obtain ⟨src, tgt, hlg, -⟩ := hT j hj
  have hlg' := hlg
  rw [exprLegs_eq K R j hj, hej] at hlg'
  simp only [ENode.legs, ha, ite_true, hla, Option.bind_some] at hlg'
  obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp hlg'
  simp only [Prod.mk.injEq] at hce
  refine ⟨c.1, c.2, hc, by rw [hlg, ← hce.1, ← hce.2], ?_⟩
  unfold Record.plusAt
  rw [PlusCatalogue.plusFrom_placeCup (Cat := Cat) (ws := R.program) (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej ha]
  unfold Record.plusAt at hx
  rw [hx]; simp [hla, hc]

/-! ## The steps -/

section Steps

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation of a content**: the node `rotate` of the content. -/
theorem Record.FaceStepE.rotFace {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi p k : ℕ) :
    Record.FaceStepE Cat K s (s.rotFace ops fi p k) fi := by
  unfold Record.rotFace
  split
  · exact Record.FaceStepE.idle fi hn
  · next fm hfm =>
    have hnode := Record.find?_node_eq hfm
    have hfmn : fm.node < s.exprs.length := hn fm (List.mem_of_find?_eq_some hfm)
    set N := rotateNodes ops s fm p k
    set n := s.exprs.length
    have hlen : (s.pushExprs N).exprs.length = n + 5 := by
      rw [Record.pushExprs_length]; rfl
    have hfl : (s.pushExprs N).faces = s.faces := pushExprs_faces s N
    refine ⟨⟨⟨[], ?_⟩, ⟨N, Record.pushExprs_exprs s N⟩⟩, ?_, fun j hj => ?_, fun h hh => ?_, ?_⟩
    · show (s.pushExprs N).program = _; rw [Record.pushExprs_program, List.append_nil]
    · show ((s.pushExprs N).setContent fi (n + 4)).faces.length = _
      rw [Record.setContent_faces_length, hfl]
    · show ((s.pushExprs N).setContent fi (n + 4)).contentOf j = _
      rw [Record.setContent_contentOf, if_neg (fun h => hj h.1)]
      unfold Record.contentOf; rw [hfl]
    · show h.node < (s.pushExprs N).exprs.length
      rw [hlen]
      simp only [Record.setForm, List.mem_map] at hh
      obtain ⟨g, hg, rfl⟩ := hh
      split
      · show n + 4 < n + 5; omega
      · rw [show ((s.pushExprs N).setContent fi (n + 4)).forms = s.forms from pushExprs_forms s N] at hg
        have := hn g hg; omega
    · intro R hR hT x t hx
      show ∃ x' t', _ ∧ Record.ExpAt Cat K R (((s.pushExprs N).setContent fi (n + 4)).contentOf fi) x' t'
      rw [Record.setContent_contentOf]
      split
      · have he : (s.pushExprs N).exprs[n + 4]? = some (.rotate fm.node k) := pushExprs_getElem? s N 4 _ rfl
        rw [← hnode] at hx
        obtain ⟨cY, cC, hs, hl, hp⟩ := plusAt_rotate Cat K hT (hR.getElem?_mg he) (by omega) hx.1 hx.2
        exact ⟨_, _, Relation.ReflTransGen.single (SbStep.rot k hs), hp, hl⟩
      · refine ⟨x, t, Relation.ReflTransGen.refl, ?_⟩
        unfold Record.contentOf; rw [hfl]; exact hx

/-- A node pushed to the program keeps the contents. -/
theorem Record.FaceStepE.pushWord {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi : ℕ)
    (w : WordNode ℕ ℕ) : Record.FaceStepE Cat K s (s.pushWord w) fi := by
  refine ⟨⟨⟨[w], rfl⟩, ⟨[], by simp [Record.pushWord]⟩⟩, rfl, fun _ _ => rfl, hn,
    fun R _ _ x t hx => ⟨x, t, Relation.ReflTransGen.refl, hx⟩⟩

/-- **A rotation of a content past an item.** -/
theorem Record.FaceStepE.rotItemFace {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi : ℕ)
    (it : Item) : Record.FaceStepE Cat K s (s.rotItemFace ops fi it) fi := by
  rcases it with ⟨p, b⟩ | a
  · cases b
    · exact (Record.FaceStepE.pushWord hn fi _).andThen
        (Record.FaceStepE.rotFace ops (s := s.pushWord (.dual p)) hn fi _ _)
    · exact Record.FaceStepE.rotFace ops hn fi _ _
  · exact (Record.FaceStepE.pushWord hn fi _).andThen
      (Record.FaceStepE.rotFace ops (s := s.pushWord (.letter a.1 (!a.2))) hn fi _ _)

/-- **Rotations of a content past items.** -/
theorem Record.FaceStepE.rotItems (fi : ℕ) : ∀ (its : List Item) {s : Record},
    (∀ h ∈ s.forms, h.node < s.exprs.length) → Record.FaceStepE Cat K s (Record.rotItems ops fi its s) fi
  | [], _, hn => Record.FaceStepE.idle fi hn
  | it :: its, s, hn => by
    have h₁ := Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops hn fi it
    exact h₁.andThen (Record.FaceStepE.rotItems fi its h₁.nodes)

/-- **A cup placed in a content**: the node `placeCup` of the content. -/
theorem Record.FaceStepE.cupFace {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (P fi pos : ℕ) :
    Record.FaceStepE Cat K s (s.cupFace P fi pos) fi := by
  unfold Record.cupFace
  split
  · exact Record.FaceStepE.idle fi hn
  · next fm hfm =>
    have hnode := Record.find?_node_eq hfm
    have hfmn : fm.node < s.exprs.length := hn fm (List.mem_of_find?_eq_some hfm)
    set N : List ENode := [.placeCup P fm.map pos, .placeCup P fm.node pos]
    set n := s.exprs.length
    have hlen : (s.pushExprs N).exprs.length = n + 2 := by rw [Record.pushExprs_length]; rfl
    have hfl : (s.pushExprs N).faces = s.faces := pushExprs_faces s N
    refine ⟨⟨⟨[], ?_⟩, ⟨N, Record.pushExprs_exprs s N⟩⟩, ?_, fun j hj => ?_, fun h hh => ?_, ?_⟩
    · show (s.pushExprs N).program = _; rw [Record.pushExprs_program, List.append_nil]
    · show ((s.pushExprs N).setContent fi (n + 1)).faces.length = _
      rw [Record.setContent_faces_length, hfl]
    · show ((s.pushExprs N).setContent fi (n + 1)).contentOf j = _
      rw [Record.setContent_contentOf, if_neg (fun h => hj h.1)]
      unfold Record.contentOf; rw [hfl]
    · show h.node < (s.pushExprs N).exprs.length
      rw [hlen]
      simp only [Record.setForm, List.mem_map] at hh
      obtain ⟨g, hg, rfl⟩ := hh
      split
      · show n + 1 < n + 2; omega
      · rw [show ((s.pushExprs N).setContent fi (n + 1)).forms = s.forms from pushExprs_forms s N] at hg
        have := hn g hg; omega
    · intro R hR hT x t hx
      show ∃ x' t', _ ∧ Record.ExpAt Cat K R (((s.pushExprs N).setContent fi (n + 1)).contentOf fi) x' t'
      rw [Record.setContent_contentOf]
      split
      · have he : (s.pushExprs N).exprs[n + 1]? = some (.placeCup P fm.node pos) := pushExprs_getElem? s N 1 _ rfl
        rw [← hnode] at hx
        obtain ⟨c₁, c₂, hs, hl, hp⟩ := plusAt_placeCup (Cat := Cat) (K := K) hT (hR.getElem?_mg he) (by omega) hx.1 hx.2
        exact ⟨_, _, Relation.ReflTransGen.single (SbStep.cup P pos hs), hp, hl⟩
      · refine ⟨x, t, Relation.ReflTransGen.refl, ?_⟩
        unfold Record.contentOf; rw [hfl]; exact hx

/-- **The nested cups of a contour.** -/
theorem Record.FaceStepE.sbCupsP (fi : ℕ) (ws : WordProgram) : ∀ (l : List ℕ) (pos : ℕ) {s : Record},
    (∀ h ∈ s.forms, h.node < s.exprs.length) → Record.FaceStepE Cat K s (Record.sbCupsP fi ws l pos s) fi
  | [], _, _, hn => Record.FaceStepE.idle fi hn
  | x :: l, pos, s, hn => by
    have h₁ := Record.FaceStepE.cupFace (Cat := Cat) (K := K) hn x fi pos
    exact h₁.andThen (Record.FaceStepE.sbCupsP fi ws l _ h₁.nodes)

/-- **A cup of a string placed and rotated past the string.** -/
theorem Record.FaceStepE.sbWrapF {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi : ℕ)
    (l : List ℕ) (o : Option ℕ) : Record.FaceStepE Cat K s (Record.sbWrapF ops fi l o s) fi := by
  cases o with
  | none => exact Record.FaceStepE.idle fi hn
  | some p =>
    have h₁ := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) fi s.program l 0 hn
    exact h₁.andThen (Record.FaceStepE.rotItems ops fi [.node p false] h₁.nodes)

/-- **A closing of a content**: the node `close` of the content. -/
theorem Record.FaceStepE.sbClose {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi pos p : ℕ)
    (hp : p < s.program.length) (dual : Bool) : Record.FaceStepE Cat K s (s.sbClose fi pos p dual) fi := by
  set r₀ : Record := if dual then { s with program := s.program ++ [.dual p] } else s with hr₀
  set p₀ := if dual then s.program.length else p with hp₀
  have h₀ : Record.FaceStepE Cat K s r₀ fi := by
    cases dual
    · exact Record.FaceStepE.idle fi hn
    · exact Record.FaceStepE.pushWord hn fi (.dual p)
  have hn₀ := h₀.nodes
  have hp₀' : p₀ < r₀.program.length := by
    cases dual
    · exact hp
    · simp [hr₀, hp₀]
  have e : s.sbClose fi pos p dual = match r₀.formOfNode (r₀.contentOf fi) with
      | some fm =>
        ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (r₀.exprs.length + 1)).setForm
          fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
      | none => r₀ := rfl
  rw [e]
  refine h₀.andThen ?_
  split
  · next fm hfm =>
    have hnode := Record.find?_node_eq hfm
    have hfmn : fm.node < r₀.exprs.length := hn₀ fm (List.mem_of_find?_eq_some hfm)
    set N : List ENode := [.close fm.map pos p₀, .close fm.node pos p₀]
    set n := r₀.exprs.length
    have hlen : (r₀.pushExprs N).exprs.length = n + 2 := by rw [Record.pushExprs_length]; rfl
    have hfl : (r₀.pushExprs N).faces = r₀.faces := pushExprs_faces r₀ N
    refine ⟨⟨⟨[], ?_⟩, ⟨N, Record.pushExprs_exprs r₀ N⟩⟩, ?_, fun j hj => ?_, fun h hh => ?_, ?_⟩
    · show (r₀.pushExprs N).program = _; rw [Record.pushExprs_program, List.append_nil]
    · show ((r₀.pushExprs N).setContent fi (n + 1)).faces.length = _
      rw [Record.setContent_faces_length, hfl]
    · show ((r₀.pushExprs N).setContent fi (n + 1)).contentOf j = _
      rw [Record.setContent_contentOf, if_neg (fun h => hj h.1)]
      unfold Record.contentOf; rw [hfl]
    · show h.node < (r₀.pushExprs N).exprs.length
      rw [hlen]
      simp only [Record.setForm, List.mem_map] at hh
      obtain ⟨g, hg, rfl⟩ := hh
      split
      · show n + 1 < n + 2; omega
      · rw [show ((r₀.pushExprs N).setContent fi (n + 1)).forms = r₀.forms from pushExprs_forms r₀ N] at hg
        have := hn₀ g hg; omega
    · intro R hR hT x t hx
      show ∃ x' t', _ ∧ Record.ExpAt Cat K R (((r₀.pushExprs N).setContent fi (n + 1)).contentOf fi) x' t'
      rw [Record.setContent_contentOf]
      split
      · have he : (r₀.pushExprs N).exprs[n + 1]? = some (.close fm.node pos p₀) := pushExprs_getElem? r₀ N 1 _ rfl
        rw [← hnode] at hx
        obtain ⟨c₁, c₂, d₁, d₂, hs, hd, hw, hl, hpl⟩ :=
          plusAt_close Cat K hT (hR.getElem?_mg he) (by omega) hx.1 hx.2
        have hpR : p₀ < R.program.length := lt_of_lt_of_le hp₀' hR.programLength_le
        exact ⟨_, _, Relation.ReflTransGen.single (SbStep.close pos p₀ hpR hs hd hw), hpl, hl⟩
      · refine ⟨x, t, Relation.ReflTransGen.refl, ?_⟩
        unfold Record.contentOf; rw [hfl]; exact hx
  · exact Record.FaceStepE.idle fi hn₀

/-- **The closings of the removed crossings**, their nodes on the program. -/
theorem Record.FaceStepE.sbCloses (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) {s : Record}, (∀ h ∈ s.forms, h.node < s.exprs.length) →
      (∀ x ∈ l, x.2.1 < s.program.length) → Record.FaceStepE Cat K s (Record.sbCloses ws fi l its s) fi
  | [], _, _, hn, _ => Record.FaceStepE.idle fi hn
  | (key, p, inv) :: rest, its, s, hn, hl => by
    have h₁ := Record.FaceStepE.sbClose (Cat := Cat) (K := K) hn fi
      (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))) p (hl _ List.mem_cons_self) (!inv)
    refine h₁.andThen (Record.FaceStepE.sbCloses ws fi rest _ h₁.nodes ?_)
    intro x hx
    have := hl x (List.mem_cons_of_mem _ hx)
    exact lt_of_lt_of_le this h₁.ext.programLength_le

end Steps

/-! ## The forms of the contents are found -/

/-- The content of the face `j` has a stored form. -/
def Record.Found (s : Record) (j : ℕ) : Prop := (s.formOfNode (s.contentOf j)).isSome

theorem Record.found_iff (s : Record) (j : ℕ) : s.Found j ↔ ∃ h ∈ s.forms, h.node = s.contentOf j := by
  unfold Record.Found Record.formOfNode
  rw [List.find?_isSome]; simp

theorem Record.found_lt {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) {j : ℕ} (h : s.Found j) :
    s.contentOf j < s.exprs.length := by
  obtain ⟨g, hg, e⟩ := (s.found_iff j).mp h
  rw [← e]; exact hn g hg

/-- **A step of one face keeps the forms found**: the new content is the old one or a new node, its form is found,
and so is the form of every other content. -/
structure Record.FaceKeep (s s' : Record) (fi : ℕ) : Prop where
  fresh : s'.contentOf fi = s.contentOf fi ∨ s.exprs.length ≤ s'.contentOf fi
  found : s.Found fi → s'.Found fi
  foundOther : ∀ j, j ≠ fi → s.contentOf j ≠ s.contentOf fi → s.Found j → s'.Found j

namespace Record.FaceKeep

theorem idle (s : Record) (fi : ℕ) : Record.FaceKeep s s fi := ⟨.inl rfl, id, fun _ _ _ h => h⟩

theorem andThen {s s' s'' : Record} {fi : ℕ} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length)
    (h₁ : Record.FaceStepE Cat K s s' fi) (k₁ : Record.FaceKeep s s' fi) (k₂ : Record.FaceKeep s' s'' fi) :
    Record.FaceKeep s s'' fi := by
  refine ⟨?_, fun h => k₂.found (k₁.found h), fun j hj hne hf => ?_⟩
  · rcases k₂.fresh with e | e
    · rw [e]; exact k₁.fresh
    · exact .inr (le_trans h₁.ext.length_le e)
  · refine k₂.foundOther j hj ?_ (k₁.foundOther j hj hne hf)
    rw [h₁.other j hj]
    rcases k₁.fresh with e | e
    · rw [e]; exact hne
    · have := Record.found_lt hn hf; omega

end Record.FaceKeep

theorem found_setForm_new {s : Record} {c m : ℕ} {g : BVForm} (hg : g.node = m) (hc : ∃ h ∈ s.forms, h.node = c) :
    ((s.setForm c g).formOfNode m).isSome := by
  unfold Record.formOfNode Record.setForm
  rw [List.find?_isSome]
  obtain ⟨h, hh, e⟩ := hc
  exact ⟨g, List.mem_map.mpr ⟨h, hh, by simp [e]⟩, by simp [hg]⟩

theorem found_setForm_old {s : Record} {c c' : ℕ} {g : BVForm} (hne : c' ≠ c) (hc : ∃ h ∈ s.forms, h.node = c') :
    ((s.setForm c g).formOfNode c').isSome := by
  unfold Record.formOfNode Record.setForm
  rw [List.find?_isSome]
  obtain ⟨h, hh, e⟩ := hc
  exact ⟨h, List.mem_map.mpr ⟨h, hh, by simp [e, hne]⟩, by simp [e]⟩

/-- **The pattern of the steps**: nodes pushed, the content of the face set to a new node and the form of the old
content replaced by a form of the new one. -/
theorem faceKeep_pattern {s s₀ : Record} (hc : ∀ j, s₀.contentOf j = s.contentOf j) (hf : s₀.forms = s.forms)
    (he : s₀.exprs = s.exprs) (hfl₀ : s₀.faces.length = s.faces.length) (N : List ENode) {fi m : ℕ}
    (hfi : fi < s.faces.length) (hm : s.exprs.length ≤ m)
    {fm g : BVForm} (hfm : fm ∈ s.forms) (hfn : fm.node = s.contentOf fi) (hg : g.node = m) :
    Record.FaceKeep s (((s₀.pushExprs N).setContent fi m).setForm fm.node g) fi := by
  have hfl : (s₀.pushExprs N).faces = s₀.faces := Record.pushExprs_faces s₀ N
  have hfo : ((s₀.pushExprs N).setContent fi m).forms = s.forms := (Record.pushExprs_forms s₀ N).trans hf
  have hco : ∀ j, (((s₀.pushExprs N).setContent fi m).setForm fm.node g).contentOf j =
      if j = fi then m else s.contentOf j := by
    intro j
    show ((s₀.pushExprs N).setContent fi m).contentOf j = _
    rw [Record.setContent_contentOf, hfl, hfl₀]
    by_cases hj : j = fi
    · simp [hj, hfi]
    · simp only [hj, false_and, ite_false, if_false]
      unfold Record.contentOf; rw [hfl]; exact hc j
  refine ⟨?_, fun _ => ?_, fun j hj hne hf' => ?_⟩
  · rw [hco, if_pos rfl]; exact .inr hm
  · unfold Record.Found
    rw [hco, if_pos rfl]
    exact found_setForm_new hg ⟨fm, by rw [hfo]; exact hfm, rfl⟩
  · unfold Record.Found
    rw [hco, if_neg hj]
    refine found_setForm_old (by rw [hfn]; exact hne) ?_
    rw [hfo]
    exact (s.found_iff j).mp hf'

/-- Two faces with distinct contents keep them distinct after a step of one of them. -/
theorem Record.FaceKeep.distinct {s s' : Record} {fi : ℕ} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length)
    (h₁ : Record.FaceStepE Cat K s s' fi) (k₁ : Record.FaceKeep s s' fi) {j : ℕ} (hj : j ≠ fi)
    (hne : s.contentOf j ≠ s.contentOf fi) (hf : s.Found j) : s'.contentOf j ≠ s'.contentOf fi := by
  rw [h₁.other j hj]
  rcases k₁.fresh with e | e
  · rw [e]; exact hne
  · have := Record.found_lt hn hf; omega

section Keep

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem Record.FaceKeep.pushWord (s : Record) (fi : ℕ) (w : WordNode ℕ ℕ) : Record.FaceKeep s (s.pushWord w) fi :=
  ⟨.inl rfl, id, fun _ _ _ h => h⟩

theorem Record.FaceKeep.rotFace {s : Record} {fi : ℕ} (hfi : fi < s.faces.length) (p k : ℕ) :
    Record.FaceKeep s (s.rotFace ops fi p k) fi := by
  unfold Record.rotFace
  split
  · exact Record.FaceKeep.idle s fi
  · next fm hfm =>
    exact faceKeep_pattern (s₀ := s) (fun _ => rfl) rfl rfl rfl _ hfi (by omega) (List.mem_of_find?_eq_some hfm)
      (Record.find?_node_eq hfm) rfl

include Cat K in
theorem Record.FaceKeep.rotItemFace {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) {fi : ℕ}
    (hfi : fi < s.faces.length) (it : Item) : Record.FaceKeep s (s.rotItemFace ops fi it) fi := by
  rcases it with ⟨p, b⟩ | a
  · cases b
    · exact Record.FaceKeep.andThen (Cat := Cat) (K := K) hn (Record.FaceStepE.pushWord hn fi (.dual p))
        (Record.FaceKeep.pushWord s fi _) (Record.FaceKeep.rotFace ops (s := s.pushWord (.dual p)) hfi _ _)
    · exact Record.FaceKeep.rotFace ops hfi _ _
  · exact Record.FaceKeep.andThen (Cat := Cat) (K := K) hn (Record.FaceStepE.pushWord hn fi (.letter a.1 (!a.2)))
      (Record.FaceKeep.pushWord s fi _) (Record.FaceKeep.rotFace ops (s := s.pushWord (.letter a.1 (!a.2))) hfi _ _)

include Cat K in
theorem Record.FaceKeep.rotItems (fi : ℕ) : ∀ (its : List Item) {s : Record},
    (∀ h ∈ s.forms, h.node < s.exprs.length) → fi < s.faces.length →
      Record.FaceKeep s (Record.rotItems ops fi its s) fi
  | [], s, _, _ => Record.FaceKeep.idle s fi
  | it :: its, s, hn, hfi => by
    have h₁ := Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops hn fi it
    exact Record.FaceKeep.andThen hn h₁ (Record.FaceKeep.rotItemFace (Cat := Cat) (K := K) ops hn hfi it)
      (Record.FaceKeep.rotItems fi its h₁.nodes (by rw [h₁.faces]; exact hfi))

theorem Record.FaceKeep.cupFace {s : Record} {fi : ℕ} (hfi : fi < s.faces.length) (P pos : ℕ) :
    Record.FaceKeep s (s.cupFace P fi pos) fi := by
  unfold Record.cupFace
  split
  · exact Record.FaceKeep.idle s fi
  · next fm hfm =>
    exact faceKeep_pattern (s₀ := s) (fun _ => rfl) rfl rfl rfl _ hfi (by omega) (List.mem_of_find?_eq_some hfm)
      (Record.find?_node_eq hfm) rfl

include Cat K in
theorem Record.FaceKeep.sbCupsP (fi : ℕ) (ws : WordProgram) : ∀ (l : List ℕ) (pos : ℕ) {s : Record},
    (∀ h ∈ s.forms, h.node < s.exprs.length) → fi < s.faces.length →
      Record.FaceKeep s (Record.sbCupsP fi ws l pos s) fi
  | [], _, s, _, _ => Record.FaceKeep.idle s fi
  | x :: l, pos, s, hn, hfi => by
    have h₁ := Record.FaceStepE.cupFace (Cat := Cat) (K := K) hn x fi pos
    exact Record.FaceKeep.andThen hn h₁ (Record.FaceKeep.cupFace hfi _ pos)
      (Record.FaceKeep.sbCupsP fi ws l _ h₁.nodes (by rw [h₁.faces]; exact hfi))

include Cat K in
theorem Record.FaceKeep.sbWrapF {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) {fi : ℕ}
    (hfi : fi < s.faces.length) (l : List ℕ) (o : Option ℕ) :
    Record.FaceKeep s (Record.sbWrapF ops fi l o s) fi := by
  cases o with
  | none => exact Record.FaceKeep.idle s fi
  | some p =>
    have h₁ := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) fi s.program l 0 hn
    exact Record.FaceKeep.andThen hn h₁ (Record.FaceKeep.sbCupsP (Cat := Cat) (K := K) fi s.program l 0 hn hfi)
      (Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops fi [.node p false] h₁.nodes (by rw [h₁.faces]; exact hfi))

/-- **The juxtaposition of the contents of the faces `1` and `0`**: the new content of the face `1` has as expansion
the tensor product of the two old ones, with their target items one after the other. -/
theorem Record.sbJuxt_exp {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (h1 : 1 < s.faces.length)
    (hf₁ : s.Found 1) (hf₀ : s.Found 0) :
    s.Extends (s.sbJuxt ops 1 0) ∧ (s.sbJuxt ops 1 0).faces.length = s.faces.length ∧
      (∀ h ∈ (s.sbJuxt ops 1 0).forms, h.node < (s.sbJuxt ops 1 0).exprs.length) ∧
      ∀ R : Record, (s.sbJuxt ops 1 0).Extends R → R.WellTyped K → ∀ x t y u,
        Record.ExpAt Cat K R (s.contentOf 1) x t → Record.ExpAt Cat K R (s.contentOf 0) y u →
        Record.ExpAt Cat K R ((s.sbJuxt ops 1 0).contentOf 1) (.tensor x y) (t ++ u) := by
  obtain ⟨f₁, e₁⟩ := Option.isSome_iff_exists.mp hf₁
  obtain ⟨f₂, e₂⟩ := Option.isSome_iff_exists.mp hf₀
  have n₁ := Record.find?_node_eq e₁
  have n₂ := Record.find?_node_eq e₂
  have l₁ : f₁.node < s.exprs.length := hn f₁ (List.mem_of_find?_eq_some e₁)
  have l₂ : f₂.node < s.exprs.length := hn f₂ (List.mem_of_find?_eq_some e₂)
  set gR := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set gL := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set W := Record.sbWireNodes K (Record.sbOptWires gR gL ++
    (Record.sbOptWires f₁.right f₁.left ++ Record.sbOptWires f₂.right f₂.left))
  set g := s.exprs.length
  set r₁ : Record := { s with program := s.program ++ W }
  set N : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range (Record.sbOptWires gR gL).length).map (s.program.length + ·))
      ((List.range (Record.sbOptWires f₁.right f₁.left ++ Record.sbOptWires f₂.right f₂.left).length).map
        (s.program.length + (Record.sbOptWires gR gL).length + ·))] ++
    juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)
  set r₂ := r₁.pushExprs N
  have hj : s.sbJuxt ops 1 0 = { r₂ with
      faces := r₂.faces.modify 1 fun f => (f.1, f.2.1, g + 4)
      forms := (r₂.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then ⟨g + 4, gR, gL, g + 3⟩ else h } := by
    unfold Record.sbJuxt
    rw [e₁, e₂]
  rw [hj]
  have hlen : r₂.exprs.length = g + 5 := by rw [Record.pushExprs_length]; rfl
  have hfl : r₂.faces = s.faces := pushExprs_faces r₁ N
  refine ⟨⟨⟨W, Record.pushExprs_program r₁ N⟩, ⟨N, Record.pushExprs_exprs r₁ N⟩⟩, ?_, fun h hh => ?_, ?_⟩
  · show (r₂.faces.modify 1 _).length = _; rw [List.length_modify, hfl]
  · show h.node < r₂.exprs.length
    rw [hlen]
    simp only [List.mem_map, List.mem_filter] at hh
    obtain ⟨h₀, ⟨hh₀, -⟩, rfl⟩ := hh
    split
    · show g + 4 < g + 5; omega
    · rw [show r₂.forms = s.forms from pushExprs_forms r₁ N] at hh₀
      have := hn h₀ hh₀; omega
  · intro R hR hT x t y u hx hy
    have hc : ({ r₂ with
        faces := r₂.faces.modify 1 fun f => (f.1, f.2.1, g + 4)
        forms := (r₂.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
          if h.node = f₁.node then (⟨g + 4, gR, gL, g + 3⟩ : BVForm) else h } : Record).contentOf 1 = g + 4 := by
      unfold Record.contentOf
      simp only [List.getD_eq_getElem?_getD, List.getElem?_modify, hfl]
      rw [List.getElem?_eq_getElem h1]; simp
    rw [hc]
    have he : r₂.exprs[g + 4]? = some (.juxt f₁.node f₂.node) := pushExprs_getElem? r₁ N 4 _ rfl
    rw [← n₁] at hx
    rw [← n₂] at hy
    obtain ⟨hl, hp⟩ := plusAt_juxt Cat K (hR.getElem?_mg he) (by omega) (by omega) hx.1 hy.1 hx.2 hy.2
    exact ⟨hp, hl⟩

theorem Record.dropFace_contentOf_zero (s : Record) : (s.dropFace 0).contentOf 0 = s.contentOf 1 := by
  unfold Record.dropFace Record.contentOf
  rcases h : s.faces with _ | ⟨a, l⟩
  · simp
  · simp

end Keep

/-! ## The merged content -/

section Pipe

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem extends_of_program {s s' : Record} (hp : ∃ more, s'.program = s.program ++ more) (he : s'.exprs = s.exprs) :
    s.Extends s' := ⟨hp, ⟨[], by rw [he, List.append_nil]⟩⟩

/-- **The expansion of the merged content of the shaded bigon** in a well-typed record `R` that extends the record
after the pipeline: the expansions of the contents of the two faces across the bigon, each taken by steps (the
rotations and the cups of its face), the second juxtaposed after the first, and steps again (the rotation to the
reading and the closings). -/
theorem Record.nodeTagged_sbPipe (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r : Record} {d : ℕ}
    (hI : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (hcov : r.Covered Cat K) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) {R : Record} (hR : (r.sbPipe d ops).Extends R) (hT : R.WellTyped K) :
    ∃ (x₁ x₂ y₁ y₂ z : CExpr P.R.signature) (t₁ t₂ u₁ u₂ v : List Item),
      Record.ExpAt Cat K R (r.sbF₁ d).2.2 x₁ t₁ ∧ Record.ExpAt Cat K R (r.sbF₂ d).2.2 x₂ t₂ ∧
      SbSteps Cat R.program (x₁, t₁) (y₁, u₁) ∧ SbSteps Cat R.program (x₂, t₂) (y₂, u₂) ∧
      SbSteps Cat R.program (.tensor y₂ y₁, u₂ ++ u₁) (z, v) ∧
      Record.ExpAt Cat K R ((r.sbPipe d ops).contentOf 0) z v := by
  have hS : StageInv K letters r := hI.stageInv hon
  have hm₁ := sbF₁_mem hFS
  have hm₂ := sbF₂_mem hFS
  -- the scratch record
  set r₀ := r.sbScratch d with hr₀
  have hn₀ : ∀ h ∈ r₀.forms, h.node < r₀.exprs.length := fun h hh => (hfs.1 h hh).1
  have hfl₀ : 2 ≤ r₀.faces.length := by show 2 ≤ (r.sbF₁ d :: r.sbF₂ d :: r.sbRestFaces d).length; simp
  have hc₀ : r₀.contentOf 0 = (r.sbF₁ d).2.2 := rfl
  have hc₁ : r₀.contentOf 1 = (r.sbF₂ d).2.2 := rfl
  have hF₀ : r₀.Found 0 := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₁
    exact (r₀.found_iff 0).mpr ⟨g, hg, hgn.trans hc₀.symm⟩
  have hF₁ : r₀.Found 1 := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₂
    exact (r₀.found_iff 1).mpr ⟨g, hg, hgn.trans hc₁.symm⟩
  have hne₀ : r₀.contentOf 1 ≠ r₀.contentOf 0 := by
    rw [hc₀, hc₁]
    intro h
    apply hFS.ne
    have hnd := hI.contentsFree.1
    have e₁ : r.sbF₁ d = r.faces[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbQ d)]'hFS.i₁_lt := by
      show r.faces.getD _ _ = _; rw [List.getD_eq_getElem _ _ hFS.i₁_lt]
    have e₂ : r.sbF₂ d = r.faces[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d)]'hFS.i₂_lt := by
      show r.faces.getD _ _ = _; rw [List.getD_eq_getElem _ _ hFS.i₂_lt]
    rw [e₁, e₂] at h
    have h' : (r.faces.map fun f => f.2.2)[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d)]'(by simpa using hFS.i₂_lt) =
        (r.faces.map fun f => f.2.2)[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbQ d)]'(by simpa using hFS.i₁_lt) := by simpa using h
    exact ((List.Nodup.getElem_inj_iff hnd).mp h').symm
  -- the two rotations
  set r₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) r₀ with hr₁
  have A₁ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀
  have K₁ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀ (by omega)
  have hF₁₀ : r₁.Found 0 := K₁.found hF₀
  have hF₁₁ : r₁.Found 1 := K₁.foundOther 1 (by decide) hne₀ hF₁
  have hne₁ : r₁.contentOf 1 ≠ r₁.contentOf 0 := Record.FaceKeep.distinct hn₀ A₁ K₁ (by decide) hne₀ hF₁
  set r₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁ with hr₂
  have A₂ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) A₁.nodes
  have K₂ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) A₁.nodes
    (by rw [A₁.faces]; omega)
  have hF₂₁ : r₂.Found 1 := K₂.found hF₁₁
  have hF₂₀ : r₂.Found 0 := K₂.foundOther 0 (by decide) hne₁.symm hF₁₀
  have hne₂ : r₂.contentOf 0 ≠ r₂.contentOf 1 := Record.FaceKeep.distinct A₁.nodes A₂ K₂ (by decide) hne₁.symm hF₁₀
  -- the two cups
  set r₃ := Record.sbWrapF ops 0 (r.sbLeftPieces d)
    (r.sbParts d).sLL.1 r₂ with hr₃
  have A₃ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₂.nodes 0
    (r.sbLeftPieces d) (r.sbParts d).sLL.1
  have K₃ := Record.FaceKeep.sbWrapF (Cat := Cat) (K := K) ops A₂.nodes (fi := 0) (by rw [A₂.faces, A₁.faces]; omega)
    (r.sbLeftPieces d) (r.sbParts d).sLL.1
  have hF₃₀ : r₃.Found 0 := K₃.found hF₂₀
  have hF₃₁ : r₃.Found 1 := K₃.foundOther 1 (by decide) hne₂.symm hF₂₁
  have hne₃ : r₃.contentOf 1 ≠ r₃.contentOf 0 := Record.FaceKeep.distinct A₂.nodes A₃ K₃ (by decide) hne₂.symm hF₂₁
  set r₄ := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃ with hr₄
  have A₄ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₃.nodes 1 (r.sbIPieces d)
    (r.sbParts d).sI.1
  have K₄ := Record.FaceKeep.sbWrapF (Cat := Cat) (K := K) ops A₃.nodes (fi := 1)
    (by rw [A₃.faces, A₂.faces, A₁.faces]; omega) (r.sbIPieces d) (r.sbParts d).sI.1
  have hF₄₁ : r₄.Found 1 := K₄.found hF₃₁
  have hF₄₀ : r₄.Found 0 := K₄.foundOther 0 (by decide) hne₃.symm hF₃₀
  have hfl₄ : 1 < r₄.faces.length := by rw [A₄.faces, A₃.faces, A₂.faces, A₁.faces]; omega
  -- the juxtaposition
  obtain ⟨J₁, J₂, J₃, J₄⟩ := Record.sbJuxt_exp (Cat := Cat) (K := K) ops A₄.nodes hfl₄ hF₄₁ hF₄₀
  set r₅ := (r₄.sbJuxt ops 1 0).dropFace 0 with hr₅
  have hn₅ : ∀ h ∈ r₅.forms, h.node < r₅.exprs.length := J₃
  -- the rotation to the reading and the closings
  set r₆ := Record.rotItems ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf) r₅
    with hr₆
  have A₆ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf) hn₅
  have E₀₆ : r₀.Extends r₆ :=
    A₁.ext.trans_mg (A₂.ext.trans_mg (A₃.ext.trans_mg (A₄.ext.trans_mg (J₁.trans_mg
      ((extends_of_program (s := r₄.sbJuxt ops 1 0) (s' := r₅) ⟨[], (List.append_nil _).symm⟩ rfl).trans_mg A₆.ext)))))
  have A₇ := Record.FaceStepE.sbCloses (Cat := Cat) (K := K) (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) A₆.nodes (fun x hx => lt_of_lt_of_le (Record.sb_stub_lt hI d x hx) E₀₆.programLength_le)
  have hpipe : r.sbPipe d ops = Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d) r₆ := rfl
  rw [hpipe] at hR ⊢
  -- in `R`
  have E₆ : r₆.Extends R := A₇.ext.trans_mg hR
  have E₅ : r₅.Extends R := A₆.ext.trans_mg E₆
  have E₄' : (r₄.sbJuxt ops 1 0).Extends R := (extends_of_program (s := r₄.sbJuxt ops 1 0) (s' := r₅) ⟨[], (List.append_nil _).symm⟩ rfl).trans_mg E₅
  have E₄ : r₄.Extends R := J₁.trans_mg E₄'
  have E₃ : r₃.Extends R := A₄.ext.trans_mg E₄
  have E₂ : r₂.Extends R := A₃.ext.trans_mg E₃
  have E₁ : r₁.Extends R := A₂.ext.trans_mg E₂
  have E₀ : r₀.Extends R := A₁.ext.trans_mg E₁
  have Er : r.Extends R := (extends_of_program (s := r) (s' := r₀) (Record.sb_extends hI d).program rfl).trans_mg E₀
  -- the two old contents
  obtain ⟨its₁, hits₁, -⟩ := hS.contentItems _ hm₁
  obtain ⟨its₂, hits₂, -⟩ := hS.contentItems _ hm₂
  have lt₁ : (r.sbF₁ d).2.2 < r.exprs.length := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₁; rw [← hgn]; exact (hfs.1 g hg).1
  have lt₂ : (r.sbF₂ d).2.2 < r.exprs.length := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₂; rw [← hgn]; exact (hfs.1 g hg).1
  obtain ⟨⟨x₁, hx₁⟩, hl₁⟩ := plusAt_old Cat K hCat hK hS hcov hl hold Er lt₁
  obtain ⟨⟨x₂, hx₂⟩, hl₂⟩ := plusAt_old Cat K hCat hK hS hcov hl hold Er lt₂
  have X₁ : Record.ExpAt Cat K R (r.sbF₁ d).2.2 x₁ its₁.flatten := ⟨hx₁, by rw [hl₁]; exact hits₁⟩
  have X₂ : Record.ExpAt Cat K R (r.sbF₂ d).2.2 x₂ its₂.flatten := ⟨hx₂, by rw [hl₂]; exact hits₂⟩
  -- the face of the first content
  obtain ⟨a₁, b₁, sa₁, ha₁⟩ := A₁.exp R E₁ hT x₁ its₁.flatten (by rw [hc₀]; exact X₁)
  have ha₁' : Record.ExpAt Cat K R (r₂.contentOf 0) a₁ b₁ := by rw [A₂.other 0 (by decide)]; exact ha₁
  obtain ⟨y₁, u₁, sy₁, hy₁⟩ := A₃.exp R E₃ hT a₁ b₁ ha₁'
  have hy₁' : Record.ExpAt Cat K R (r₄.contentOf 0) y₁ u₁ := by rw [A₄.other 0 (by decide)]; exact hy₁
  -- the face of the second content
  have X₂' : Record.ExpAt Cat K R (r₁.contentOf 1) x₂ its₂.flatten := by
    rw [A₁.other 1 (by decide), hc₁]; exact X₂
  obtain ⟨a₂, b₂, sa₂, ha₂⟩ := A₂.exp R E₂ hT x₂ its₂.flatten X₂'
  have ha₂' : Record.ExpAt Cat K R (r₃.contentOf 1) a₂ b₂ := by rw [A₃.other 1 (by decide)]; exact ha₂
  obtain ⟨y₂, u₂, sy₂, hy₂⟩ := A₄.exp R E₄ hT a₂ b₂ ha₂'
  -- the juxtaposition and the last steps
  have hJ := J₄ R E₄' hT y₂ u₂ y₁ u₁ hy₂ hy₁'
  have hJ' : Record.ExpAt Cat K R (r₅.contentOf 0) (.tensor y₂ y₁) (u₂ ++ u₁) := by
    rw [hr₅, Record.dropFace_contentOf_zero]; exact hJ
  obtain ⟨z₁, v₁, sz₁, hz₁⟩ := A₆.exp R E₆ hT _ _ hJ'
  obtain ⟨z, v, sz, hz⟩ := A₇.exp R hR hT _ _ hz₁
  exact ⟨x₁, x₂, y₁, y₂, z, its₁.flatten, its₂.flatten, u₁, u₂, v, X₁, X₂, sa₁.trans sy₁, sa₂.trans sy₂,
    sz₁.trans sz, hz⟩

end Pipe

end SymPlGH.Paper.Section14Record
