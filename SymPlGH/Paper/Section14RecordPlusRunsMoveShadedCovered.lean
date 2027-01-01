module

public import SymPlGH.Paper.Section14RecordMoveShadedCupsPieces
public import SymPlGH.Paper.Section14RecordMoveShadedFormsClose
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Covered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBCovered
public import SymPlGH.Paper.Section14RecordMoveM2Bounds
public import SymPlGH.Paper.Section14RecordContentCloseStep
public import SymPlGH.Paper.Section14RecordMoveShadedInvFacesShape

/-!
# The shaded bigon keeps the record covered (Lemma 14.9(a), Lemma 14.23)

The merged content of the shaded bigon (`Record.sbPipe`) is written by rotations of the contents of the two faces
past items (transports of the bank wires across the strings of the items, `rotateNodes`), placed cups, the
juxtaposition with the gathering map of the kit (`Record.sbJuxt`) and closings (`Record.sbClose`). Along these steps
the record keeps `Record.CoverState`: its program refers backwards and writes words of the listed letters, its
expressions refer to the program, its forms have bank wires, and every node is covered by the catalogue. The
transports are covered when the catalogue covers the transports of the rotations (`PlusCatalogue.RotCovered`), the
gathering map when it covers the gathering maps (`PlusCatalogue.GatherCovered`). So the record after the shaded
bigon is covered (`sbF_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The catalogue covers the gathering maps of the kit**: the fixed map of the gathering of the base vectors of two
forms with bank wires, at the letters of the gathered wires and of the four wires. -/
def PlusCatalogue.GatherCovered (Cat : PlusCatalogue Pd) (K : RecordKit) (ops : KitFormOps K Kt letters bank Gen) :
    Prop :=
  ∀ R₁ L₁ R₂ L₂ : Option ℕ, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
    OptBank bank false L₂ →
    (Cat.fixed (ops.gatherTag R₁ L₁ R₂ L₂) (K.baseWordOf (ops.gatherR R₁ L₁ R₂ L₂) (ops.gatherL R₁ L₁ R₂ L₂))
      (K.baseWordOf R₁ L₁ ++ K.baseWordOf R₂ L₂)).isSome

/-- **A record on which the merged content is written, covered**: the program refers backwards and writes words of
the listed letters, the expressions refer to the program, the forms have bank wires, and every node is covered. -/
structure Record.CoverState (Cat : PlusCatalogue Pd) (K : RecordKit) (letters : List ℕ) (bank : Bool → ℕ → Prop)
    (s : Record) : Prop where
  backward : Backward s.program
  below : ∀ e ∈ s.exprs, e.NodesBelow s.program.length
  on : ∀ p < s.program.length, MagicBlocks.OnWord letters (s.program.word p)
  banks : ∀ fm ∈ s.forms, OptBank bank true fm.right ∧ OptBank bank false fm.left
  covered : Record.Covered Cat K s

namespace Record.CoverState

/-- **A step that appends to the program and to the expressions** keeps the state when the program still refers
backwards and writes words of the listed letters, the new nodes refer to the new program and are covered over it,
and the forms have bank wires. -/
theorem grow_append (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {s s' : Record}
    (h : Record.CoverState Cat K letters bank s) {more : WordProgram} {new : List ENode}
    (hp : s'.program = s.program ++ more) (he : s'.exprs = s.exprs ++ new) (hB : Backward s'.program)
    (hon : ∀ p < s'.program.length, MagicBlocks.OnWord letters (s'.program.word p))
    (hnew : ∀ e ∈ new, e.NodesBelow s'.program.length ∧ Cat.NodeCovered s'.program K e)
    (hf : ∀ fm ∈ s'.forms, OptBank bank true fm.right ∧ OptBank bank false fm.left) :
    Record.CoverState Cat K letters bank s' := by
  have hle : s.program.length ≤ s'.program.length := by rw [hp]; simp
  have hP : Cat.ProgExt s.program s'.program := by rw [hp]; exact ⟨hCat s.program more h.backward, ⟨more, rfl⟩, h.backward⟩
  refine ⟨hB, fun e he' => ?_, hon, hf, fun e he' => ?_⟩
  · rw [he, List.mem_append] at he'
    rcases he' with he' | he'
    · exact ENode.nodesBelow_mono hle e (h.below e he')
    · exact (hnew e he').1
  · rw [he, List.mem_append] at he'
    rcases he' with he' | he'
    · exact PlusCatalogue.nodeCovered_ext Cat hP K hK e (h.below e he') (h.covered e he')
    · exact (hnew e he').2

/-- A step that changes only the faces keeps the state. -/
theorem of_same {s s' : Record} (h : Record.CoverState Cat K letters bank s) (hp : s'.program = s.program)
    (he : s'.exprs = s.exprs) (hf : s'.forms = s.forms) : Record.CoverState Cat K letters bank s' := by
  refine ⟨hp ▸ h.backward, fun e he' => ?_, fun p hp' => ?_, fun fm hfm => h.banks fm (hf ▸ hfm), fun e he' => ?_⟩
  · rw [he] at he'; rw [hp]; exact h.below e he'
  · rw [hp] at hp' ⊢; exact h.on p hp'
  · rw [he] at he'; show Cat.NodeCovered s'.program K e; rw [hp]; exact h.covered e he'

end Record.CoverState

/-! ## Rotations -/

section Rot

variable (ops : KitFormOps K Kt letters bank Gen)

theorem banks_setForm {s : Record} {c : ℕ} {g : BVForm}
    (hb : ∀ fm ∈ s.forms, OptBank bank true fm.right ∧ OptBank bank false fm.left)
    (hg : OptBank bank true g.right ∧ OptBank bank false g.left) :
    ∀ fm ∈ (s.setForm c g).forms, OptBank bank true fm.right ∧ OptBank bank false fm.left := by
  intro fm hfm
  simp only [Record.setForm, List.mem_map] at hfm
  obtain ⟨h, hh, rfl⟩ := hfm
  split
  · exact hg
  · exact hb h hh

/-- **A rotation of a content across a node of the program keeps the state.** -/
theorem Record.CoverState.rotFace (hrc : Cat.RotCovered K ops) {s : Record}
    (h : Record.CoverState Cat K letters bank s) (fi : ℕ) {p : ℕ} (k : ℕ) (hp : p < s.program.length) :
    Record.CoverState Cat K letters bank (s.rotFace ops fi p k) := by
  have hcov := rotFace_covered (Cat := Cat) ops hrc h.covered fi p k hp (h.on p hp)
    (fun fm hfm => h.banks fm (List.mem_of_find?_eq_some hfm))
  unfold Record.rotFace at hcov ⊢
  split
  · exact h
  · next fm hfm =>
    rw [hfm] at hcov
    have hfm' := h.banks fm (List.mem_of_find?_eq_some hfm)
    refine ⟨?_, fun e he => ?_, fun q hq => ?_, ?_, hcov⟩
    · show Backward (s.pushExprs _).program
      rw [Record.pushExprs_program]; exact h.backward
    · simp only [setForm_exprs, setContent_exprs, Record.pushExprs_exprs, List.mem_append] at he
      show e.NodesBelow (s.pushExprs _).program.length
      rw [Record.pushExprs_program]
      rcases he with he | he
      · exact h.below e he
      · exact rotateNodes_below ops s fm hp e he
    · change q < (s.pushExprs _).program.length at hq
      show MagicBlocks.OnWord letters ((s.pushExprs _).program.word q)
      rw [Record.pushExprs_program] at hq ⊢
      exact h.on q hq
    · refine banks_setForm (fun g hg => h.banks g ?_) ⟨optBank_rotWire ops (h.on p hp) hfm'.1,
        optBank_rotWire ops (h.on p hp) hfm'.2⟩
      have e : (((s.pushExprs (rotateNodes ops s fm p k)).setContent fi (s.exprs.length + 4))).forms = s.forms :=
        pushExprs_forms s _
      exact e ▸ hg

/-- **A rotation of a content past an item keeps the state.** -/
theorem Record.CoverState.rotItemFace (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops)
    {s : Record} (h : Record.CoverState Cat K letters bank s) (fi : ℕ) {it : Item} (hin : it.InProgram s.program)
    (hw : ∀ a, it = .wire a → a.1 ∈ letters) :
    Record.CoverState Cat K letters bank (s.rotItemFace ops fi it) := by
  obtain ⟨pB, -, pO, -, -⟩ := Record.rotItemFace_prog ops h.backward h.below h.on fi hin hw
  rcases it with ⟨p, b⟩ | a
  · have hp : p < s.program.length := hin
    cases b with
    | true => exact h.rotFace ops hrc fi _ hp
    | false =>
      have e : s.rotItemFace ops fi (.node p false) =
          (s.pushWord (.dual p)).rotFace ops fi s.program.length (s.program.word p).length := rfl
      rw [e] at pB pO ⊢
      rw [rotFace_program] at pB pO
      have h₀ : Record.CoverState Cat K letters bank (s.pushWord (.dual p)) :=
        h.grow_append hCat hK (more := [.dual p]) (new := []) rfl (by simp [Record.pushWord]) pB pO (by simp)
          (fun fm hfm => h.banks fm hfm)
      exact h₀.rotFace ops hrc fi _ (by simp [Record.pushWord])
  · have e : s.rotItemFace ops fi (.wire a) =
        (s.pushWord (.letter a.1 (!a.2))).rotFace ops fi s.program.length 1 := rfl
    rw [e] at pB pO ⊢
    rw [rotFace_program] at pB pO
    have h₀ : Record.CoverState Cat K letters bank (s.pushWord (.letter a.1 (!a.2))) :=
      h.grow_append hCat hK (more := [.letter a.1 (!a.2)]) (new := []) rfl (by simp [Record.pushWord]) pB pO (by simp)
        (fun fm hfm => h.banks fm hfm)
    exact h₀.rotFace ops hrc fi _ (by simp [Record.pushWord])

/-- **Rotations of a content past items keep the state.** -/
theorem Record.CoverState.rotItems (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops)
    (fi : ℕ) : ∀ (its : List Item) {s : Record}, Record.CoverState Cat K letters bank s →
      (∀ it ∈ its, it.InProgram s.program) → (∀ it ∈ its, ∀ a, it = .wire a → a.1 ∈ letters) →
      Record.CoverState Cat K letters bank (Record.rotItems ops fi its s)
  | [], _, h, _, _ => h
  | it :: its, s, h, hin, hw => by
    have hin₀ := hin it List.mem_cons_self
    obtain ⟨-, -, -, ⟨more, -, hmore⟩, -⟩ :=
      Record.rotItemFace_prog ops h.backward h.below h.on fi hin₀ (hw it List.mem_cons_self)
    exact Record.CoverState.rotItems hCat hK hrc fi its
      (h.rotItemFace ops hCat hK hrc fi hin₀ (hw it List.mem_cons_self))
      (fun it' h' => by rw [hmore]; exact item_inProgram_append more (hin it' (List.mem_cons_of_mem _ h')))
      (fun it' h' => hw it' (List.mem_cons_of_mem _ h'))

end Rot

/-! ## Cups, the juxtaposition and the closings -/

section Steps

theorem Record.cupFace_program (s : Record) (P fi pos : ℕ) : (s.cupFace P fi pos).program = s.program := by
  unfold Record.cupFace
  split
  · rfl
  · exact Record.pushExprs_program s _

/-- **A cup placed in a content keeps the state**, its node on the program. -/
theorem Record.CoverState.cupFace (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {s : Record}
    (h : Record.CoverState Cat K letters bank s) {P : ℕ} (hP : P < s.program.length) (fi pos : ℕ) :
    Record.CoverState Cat K letters bank (s.cupFace P fi pos) := by
  unfold Record.cupFace
  split
  · exact h
  · next fm hfm =>
    have hfm' := h.banks fm (List.mem_of_find?_eq_some hfm)
    have hp : (((s.pushExprs [.placeCup P fm.map pos, .placeCup P fm.node pos]).setContent fi
        (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩).program =
        s.program := Record.pushExprs_program s _
    refine h.grow_append hCat hK (more := []) (new := [.placeCup P fm.map pos, .placeCup P fm.node pos])
      (by rw [hp, List.append_nil]) (Record.pushExprs_exprs s _) (by rw [hp]; exact h.backward)
      (by rw [hp]; exact h.on) ?_ ?_
    · intro e he
      rw [hp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨hP, hP⟩
    · refine banks_setForm (fun g hg => h.banks g ?_) hfm'
      have e : (((s.pushExprs [.placeCup P fm.map pos, .placeCup P fm.node pos]).setContent fi
        (s.exprs.length + 1))).forms = s.forms := pushExprs_forms s _
      exact e ▸ hg

/-- The node of an item of a contour lies on the program when the dual of its node is written for an item read
backwards. -/
theorem Record.sbCupsP_program (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (s : Record), (Record.sbCupsP fi ws l pos s).program = s.program
  | [], _, _ => rfl
  | x :: l, pos, s => by
    show (Record.sbCupsP fi ws l _ (s.cupFace x fi pos)).program = s.program
    rw [Record.sbCupsP_program fi ws l, Record.cupFace_program]

/-- **The nested cups of a contour keep the state.** -/
theorem Record.CoverState.sbCupsP (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) {s : Record}, Record.CoverState Cat K letters bank s →
      (∀ x ∈ l, x < s.program.length) →
      Record.CoverState Cat K letters bank (Record.sbCupsP fi ws l pos s)
  | [], _, _, h, _ => h
  | x :: l, pos, s, h, hl => by
    show Record.CoverState Cat K letters bank (Record.sbCupsP fi ws l _ (s.cupFace x fi pos))
    refine Record.CoverState.sbCupsP hCat hK fi ws l _ (h.cupFace hCat hK (hl x List.mem_cons_self) fi pos) ?_
    intro y hy
    rw [Record.cupFace_program]
    exact hl y (List.mem_cons_of_mem _ hy)

variable (ops : KitFormOps K Kt letters bank Gen)

/-- **A cup of a string placed at the head of a content and rotated past the string keeps the state.** -/
theorem Record.CoverState.sbWrapF (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops)
    (fi : ℕ) (l : List ℕ) (o : Option ℕ) {s : Record} (h : Record.CoverState Cat K letters bank s)
    (hl : ∀ x ∈ l, x < s.program.length)
    (ho : ∀ p, o = some p → p < s.program.length) :
    Record.CoverState Cat K letters bank (Record.sbWrapF ops fi l o s) := by
  cases o with
  | none => exact h
  | some p =>
    show Record.CoverState Cat K letters bank (Record.rotItems ops fi [.node p false] (Record.sbCupsP fi s.program l 0 s))
    have h₁ := h.sbCupsP hCat hK fi s.program l 0 hl
    refine h₁.rotItems ops hCat hK hrc fi [.node p false] ?_ ?_
    · intro it hit
      simp only [List.mem_singleton] at hit
      subst hit
      show p < _
      rw [Record.sbCupsP_program]; exact ho p rfl
    · intro it hit a e
      simp only [List.mem_singleton] at hit
      subst hit; cases e

theorem word_sbWireNodes_mem (K : RecordKit) (ws : WordProgram) (bs : List ℕ) {q : ℕ}
    (hq : ws.length ≤ q) (hq' : q < (ws ++ Record.sbWireNodes K bs).length) :
    ∃ b ∈ bs, (ws ++ Record.sbWireNodes K bs).word q = [K.wire b] := by
  have hl : (Record.sbWireNodes K bs).length = bs.length := by simp [Record.sbWireNodes]
  rw [List.length_append, hl] at hq'
  obtain ⟨i, rfl⟩ : ∃ i, q = ws.length + i := ⟨q - ws.length, by omega⟩
  exact ⟨bs[i], List.getElem_mem _, word_sbWireNodes K bs ws i (by omega)⟩

/-- **The juxtaposition of two contents with the gathering map keeps the state**, when the catalogue covers the
gathering maps and the bank wires have listed letters. -/
theorem Record.CoverState.sbJuxt (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hgc : Cat.GatherCovered K ops)
    (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters) {s : Record} (h : Record.CoverState Cat K letters bank s)
    (fB fD : ℕ) : Record.CoverState Cat K letters bank (s.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
  split
  · next f₁ f₂ h₁ h₂ =>
    have b₁ := h.banks f₁ (List.mem_of_find?_eq_some h₁)
    have b₂ := h.banks f₂ (List.mem_of_find?_eq_some h₂)
    have bR := ops.gather_bankR _ _ _ _ b₁.1 b₁.2 b₂.1 b₂.2
    have bL := ops.gather_bankL _ _ _ _ b₁.1 b₁.2 b₂.1 b₂.2
    set gR := ops.gatherR f₁.right f₁.left f₂.right f₂.left
    set gL := ops.gatherL f₁.right f₁.left f₂.right f₂.left
    set src := Record.sbOptWires gR gL with hsrc
    set tgt := Record.sbOptWires f₁.right f₁.left ++ Record.sbOptWires f₂.right f₂.left with htgt
    set W := Record.sbWireNodes K (src ++ tgt) with hW
    have hlenW : W.length = src.length + tgt.length := by simp [W, Record.sbWireNodes]
    set n₀ := s.program.length
    set ws' := s.program ++ W with hws'
    have hbank : ∀ b ∈ src ++ tgt, ∃ σ, bank σ b := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact optBank_mem bR bL b hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact optBank_mem b₁.1 b₁.2 b hb
        · exact optBank_mem b₂.1 b₂.2 b hb
    set e₀ : ENode := .fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·)) with he₀
    refine h.grow_append hCat hK (more := W) (new := e₀ :: juxtNodes (s.exprs.length + 1) f₁ f₂ s.exprs.length
      (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Record.pushExprs_program _ _
    · rw [Record.pushExprs_exprs]; rfl
    · show Backward (({ s with program := ws' } : Record).pushExprs _).program
      rw [Record.pushExprs_program]
      exact backward_append_letters_sb h.backward W (sbWireNodes_letters K _)
    · show ∀ p < (({ s with program := ws' } : Record).pushExprs _).program.length,
        MagicBlocks.OnWord letters ((({ s with program := ws' } : Record).pushExprs _).program.word p)
      rw [Record.pushExprs_program]
      intro q hq
      change q < ws'.length at hq
      show MagicBlocks.OnWord letters (ws'.word q)
      by_cases hq₀ : q < n₀
      · rw [hws', WordProgram.word_append _ _ hq₀]; exact h.on q hq₀
      · obtain ⟨b, hb, e⟩ := word_sbWireNodes_mem K s.program (src ++ tgt) (by omega) hq
        rw [hws', e]
        obtain ⟨σ, hσ⟩ := hbank b hb
        intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact hbl σ b hσ
    · intro e he
      change e.NodesBelow ws'.length ∧ Cat.NodeCovered ws' K e
      have hlen' : ws'.length = n₀ + (src.length + tgt.length) := by rw [hws', List.length_append, hlenW]
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, ?_⟩
        · simp only [List.mem_map, List.mem_range] at hp
          obtain ⟨j, hj, rfl⟩ := hp; omega
        · simp only [List.mem_map, List.mem_range] at hp
          obtain ⟨j, hj, rfl⟩ := hp; omega
        · have l₁ := legWord_sbWireNodes K (src ++ tgt) s.program 0 src.length (by simp)
          have l₂ := legWord_sbWireNodes K (src ++ tgt) s.program src.length tgt.length (by simp)
          simp only [Nat.add_zero, List.drop_zero, List.take_left', List.drop_left'] at l₁ l₂
          rw [List.take_of_length_le (le_refl _)] at l₂
          show (Cat.fixed _ (legWord ws' _) (legWord ws' _)).isSome
          rw [← hW] at l₁ l₂
          rw [hws', l₁, l₂]
          simp only [src, tgt, List.map_append, sbOptWires_map]
          exact hgc _ _ _ _ b₁.1 b₁.2 b₂.1 b₂.2
      · simp only [juxtNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact ⟨trivial, trivial⟩
    · intro fm hfm
      simp only [List.mem_map, List.mem_filter] at hfm
      obtain ⟨g, ⟨hg, -⟩, rfl⟩ := hfm
      split
      · exact ⟨bR, bL⟩
      · rw [pushExprs_forms] at hg
        exact h.banks g hg
  · exact h

/-- A face taken out keeps the state. -/
theorem Record.CoverState.dropFace {s : Record} (h : Record.CoverState Cat K letters bank s) (fi : ℕ) :
    Record.CoverState Cat K letters bank (s.dropFace fi) :=
  h.of_same rfl rfl rfl

theorem sbClose_match_program (r₀ : Record) (fi pos p₀ : ℕ) :
    (match r₀.formOfNode (r₀.contentOf fi) with
      | some fm =>
        ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (r₀.exprs.length + 1)).setForm
          fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
      | none => r₀).program = r₀.program := by
  split
  · exact Record.pushExprs_program _ _
  · rfl

theorem Record.sbClose_program (s : Record) (fi pos p : ℕ) (dual : Bool) :
    ∃ more, (s.sbClose fi pos p dual).program = s.program ++ more := by
  cases dual
  · exact ⟨[], (sbClose_match_program s fi pos p).trans (List.append_nil _).symm⟩
  · exact ⟨[.dual p], sbClose_match_program ({ s with program := s.program ++ [.dual p] } : Record) fi pos _⟩

/-- **A closing of a content against the string of a node, or of its dual, keeps the state.** -/
theorem Record.CoverState.sbClose (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {s : Record}
    (h : Record.CoverState Cat K letters bank s) (fi pos : ℕ) {p : ℕ} (hp : p < s.program.length) (dual : Bool) :
    Record.CoverState Cat K letters bank (s.sbClose fi pos p dual) := by
  set r₀ : Record := if dual then { s with program := s.program ++ [.dual p] } else s with hr₀
  set p₀ := if dual then s.program.length else p with hp₀
  have h₀ : Record.CoverState Cat K letters bank r₀ := by
    cases dual
    · exact h
    · refine h.grow_append hCat hK (more := [.dual p]) (new := []) rfl (by simp [hr₀]) ?_ ?_ (by simp)
        (fun fm hfm => h.banks fm hfm)
      · exact backward_snoc_dual h.backward hp
      · intro q hq
        simp only [hr₀, ite_true, List.length_append, List.length_singleton] at hq ⊢
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
        · rw [WordProgram.word_append _ _ hq]; exact h.on q hq
        · rw [word_snoc]; exact MapClosure.onWord_dual (h.on p hp)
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
  split
  · next fm hfm =>
    have hfm' := h₀.banks fm (List.mem_of_find?_eq_some hfm)
    have hpr : (((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
        (r₀.exprs.length + 1)).setForm fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩).program =
        r₀.program := Record.pushExprs_program r₀ _
    refine h₀.grow_append hCat hK (more := []) (new := [.close fm.map pos p₀, .close fm.node pos p₀])
      (by rw [hpr, List.append_nil]) (Record.pushExprs_exprs r₀ _) (by rw [hpr]; exact h₀.backward)
      (by rw [hpr]; exact h₀.on) ?_ ?_
    · intro e he
      rw [hpr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨hp₀', hp₀'⟩
    · refine banks_setForm (fun g hg => h₀.banks g ?_) hfm'
      have e : (((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
        (r₀.exprs.length + 1))).forms = r₀.forms := pushExprs_forms r₀ _
      exact e ▸ hg
  · exact h₀

/-- **The closings of the removed crossings keep the state**, their nodes on the program. -/
theorem Record.CoverState.sbCloses (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) {s : Record}, Record.CoverState Cat K letters bank s →
      (∀ x ∈ l, x.2.1 < s.program.length) → Record.CoverState Cat K letters bank (Record.sbCloses ws fi l its s)
  | [], _, _, h, _ => h
  | (key, p, inv) :: rest, its, s, h, hl => by
    show Record.CoverState Cat K letters bank (Record.sbCloses ws fi rest _ (s.sbClose fi _ p (!inv)))
    obtain ⟨more, hmore⟩ := Record.sbClose_program s fi (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key)))
      p (!inv)
    refine Record.CoverState.sbCloses hCat hK ws fi rest _ (h.sbClose hCat hK fi _ (hl _ List.mem_cons_self) _) ?_
    intro x hx
    rw [hmore, List.length_append]
    have := hl x (List.mem_cons_of_mem _ hx)
    omega

end Steps

/-! ## The merged content -/

section Pipe

variable (ops : KitFormOps K Kt letters bank Gen)

theorem Record.rotItemFace_grows (s : Record) (fi : ℕ) (it : Item) :
    ∃ more, (s.rotItemFace ops fi it).program = s.program ++ more := by
  rcases it with ⟨p, b⟩ | a
  · cases b
    · exact ⟨[.dual p], rotFace_program ops _ _ _ _⟩
    · exact ⟨[], (rotFace_program ops _ _ _ _).trans (List.append_nil _).symm⟩
  · exact ⟨[.letter a.1 (!a.2)], rotFace_program ops _ _ _ _⟩

theorem Record.rotItems_grows (fi : ℕ) :
    ∀ (its : List Item) (s : Record), ∃ more, (Record.rotItems ops fi its s).program = s.program ++ more
  | [], s => ⟨[], (List.append_nil _).symm⟩
  | it :: its, s => by
    obtain ⟨m₁, e₁⟩ := Record.rotItemFace_grows ops s fi it
    obtain ⟨m₂, e₂⟩ := Record.rotItems_grows fi its (s.rotItemFace ops fi it)
    exact ⟨m₁ ++ m₂, by show (Record.rotItems ops fi its _).program = _; rw [e₂, e₁, List.append_assoc]⟩

theorem Record.sbWrapF_grows (fi : ℕ) (l : List ℕ) (o : Option ℕ) (s : Record) :
    ∃ more, (Record.sbWrapF ops fi l o s).program = s.program ++ more := by
  cases o with
  | none => exact ⟨[], (List.append_nil _).symm⟩
  | some p =>
    obtain ⟨m, e⟩ := Record.rotItems_grows ops fi [.node p false] (Record.sbCupsP fi s.program l 0 s)
    exact ⟨m, by show (Record.rotItems ops fi _ _).program = _; rw [e, Record.sbCupsP_program]⟩

theorem Record.sbJuxt_grows (s : Record) (fB fD : ℕ) : ∃ more, (s.sbJuxt ops fB fD).program = s.program ++ more := by
  unfold Record.sbJuxt
  split
  · exact ⟨_, Record.pushExprs_program _ _⟩
  · exact ⟨[], (List.append_nil _).symm⟩

theorem inProgram_of_grows {ws ws' : WordProgram} (h : ∃ more, ws' = ws ++ more) {it : Item} (hit : it.InProgram ws) :
    it.InProgram ws' := by
  obtain ⟨more, rfl⟩ := h
  exact item_inProgram_append more hit

theorem contour_of_grows {ws ws' : WordProgram} (h : ∃ more, ws' = ws ++ more) {x : ℕ × Bool}
    (hx : x.1 < ws.length ∧ (x.2 = true → WordNode.dual x.1 ∈ ws)) :
    x.1 < ws'.length ∧ (x.2 = true → WordNode.dual x.1 ∈ ws') := by
  obtain ⟨more, rfl⟩ := h
  exact ⟨by simp; omega, fun h' => List.mem_append_left _ (hx.2 h')⟩

theorem lt_of_grows {ws ws' : WordProgram} (h : ∃ more, ws' = ws ++ more) {p : ℕ} (hp : p < ws.length) :
    p < ws'.length := by
  obtain ⟨more, rfl⟩ := h
  simp; omega

theorem grows_trans {ws₁ ws₂ ws₃ : WordProgram} (h₁ : ∃ more, ws₂ = ws₁ ++ more) (h₂ : ∃ more, ws₃ = ws₂ ++ more) :
    ∃ more, ws₃ = ws₁ ++ more := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨a ++ b, by simp⟩

variable {r : Record} {d : ℕ}

/-- **The merged content of the shaded bigon is written on a covered record**: the record after the pipeline of
the merged content keeps the state, from a record of the run that is covered, with words of the listed letters and
forms with bank wires. -/
theorem Record.sbPipe_coverState (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops)
    (hgc : Cat.GatherCovered K ops) (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters) (hI : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hbank : ∀ fm ∈ r.forms, OptBank bank true fm.right ∧ OptBank bank false fm.left)
    (hcov : Record.Covered Cat K r) (hFS : SBFaceShape r d) :
    Record.CoverState Cat K letters bank (r.sbPipe d ops) := by
  have h₀' : Record.CoverState Cat K letters bank r := ⟨hI.backward, hI.exprsBelow, hon, hbank, hcov⟩
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  -- the scratch record
  have h₀ : Record.CoverState Cat K letters bank (r.sbScratch d) :=
    h₀'.grow_append hCat hK (more := more) (new := []) hmore (List.append_nil _).symm (Record.sb_backward hI d)
      (Record.sb_progOn hI d (wordClosed_onWord letters) hon) (by simp) hbank
  have hpi := Record.sb_pipeItems hI d (sbF₁_mem hFS) (sbF₂_mem hFS)
  obtain ⟨-, hlL, -, hlI⟩ := Record.sb_pieceWords hI d
  set ws := (r.sb d).program with hws
  set r₀ := r.sbScratch d
  have g₀ : ∃ m, r₀.program = ws ++ m := ⟨[], (List.append_nil _).symm⟩
  -- the two rotations
  set r₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) r₀
  have h₁ : Record.CoverState Cat K letters bank r₁ :=
    h₀.rotItems ops hCat hK hrc 0 _ (fun it hit => (hpi it (by simp [hit])).1)
      (fun it hit a e => ((hpi it (by simp [hit])).2 a e).elim)
  have g₁ : ∃ m, r₁.program = ws ++ m := grows_trans g₀ (Record.rotItems_grows ops 0 _ r₀)
  set r₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁
  have h₂ : Record.CoverState Cat K letters bank r₂ :=
    h₁.rotItems ops hCat hK hrc 1 _ (fun it hit => inProgram_of_grows g₁ (hpi it (by simp [hit])).1)
      (fun it hit a e => ((hpi it (by simp [hit])).2 a e).elim)
  have g₂ : ∃ m, r₂.program = ws ++ m := grows_trans g₁ (Record.rotItems_grows ops 1 _ r₁)
  -- the two cups
  set r₃ := Record.sbWrapF ops 0 (r.sbLeftPieces d)
    (r.sbParts d).sLL.1 r₂
  have h₃ : Record.CoverState Cat K letters bank r₃ :=
    h₂.sbWrapF ops hCat hK hrc 0 _ _ (fun x hx => lt_of_grows g₂ (hlL x hx))
      (fun p hp => lt_of_grows g₂ (Record.sb_pL_lt hI d p hp))
  have g₃ : ∃ m, r₃.program = ws ++ m := grows_trans g₂ (Record.sbWrapF_grows ops 0 _ _ r₂)
  set r₄ := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃
  have h₄ : Record.CoverState Cat K letters bank r₄ :=
    h₃.sbWrapF ops hCat hK hrc 1 _ _ (fun x hx => lt_of_grows g₃ (hlI x hx))
      (fun p hp => lt_of_grows g₃ (Record.sb_pI_lt hI d p hp))
  have g₄ : ∃ m, r₄.program = ws ++ m := grows_trans g₃ (Record.sbWrapF_grows ops 1 _ _ r₃)
  -- the juxtaposition
  set r₅ := (r₄.sbJuxt ops 1 0).dropFace 0
  have h₅ : Record.CoverState Cat K letters bank r₅ := (h₄.sbJuxt ops hCat hK hgc hbl 1 0).dropFace 0
  have g₅ : ∃ m, r₅.program = ws ++ m := grows_trans g₄ (Record.sbJuxt_grows ops r₄ 1 0)
  -- the rotation to the reading
  set r₆ := Record.rotItems ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf) r₅
  have h₆ : Record.CoverState Cat K letters bank r₆ :=
    h₅.rotItems ops hCat hK hrc 0 _ (fun it hit => inProgram_of_grows g₅ (hpi it (by
        simp only [List.mem_append]; exact .inr hit)).1)
      (fun it hit a e => ((hpi it (by simp only [List.mem_append]; exact .inr hit)).2 a e).elim)
  have g₆ : ∃ m, r₆.program = ws ++ m := grows_trans g₅ (Record.rotItems_grows ops 0 _ r₅)
  -- the closings
  exact h₆.sbCloses hCat hK _ 0 _ _ (fun x hx => lt_of_grows g₆ (Record.sb_stub_lt hI d x hx))

/-- **The shaded bigon keeps the record covered** (Lemma 14.9(a), Lemma 14.23): the record after the move has the
program, the expressions and the forms of the merged content. -/
theorem Record.sbF_covered (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops)
    (hgc : Cat.GatherCovered K ops) (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters) (hI : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hbank : ∀ fm ∈ r.forms, OptBank bank true fm.right ∧ OptBank bank false fm.left)
    (hcov : Record.Covered Cat K r) (hFS : SBFaceShape r d) : Record.Covered Cat K (r.sbF d ops) :=
  (Record.sbPipe_coverState ops hCat hK hrc hgc hbl hI hon hbank hcov hFS).covered

end Pipe

end SymPlGH.Paper.Section14Record
