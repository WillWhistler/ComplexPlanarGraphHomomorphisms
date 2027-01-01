module

public import SymPlGH.Paper.Section14CompositeDiscsWBVac
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOp
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose
public import SymPlGH.Paper.Section14CompositeDiscsMoveShaded
public import SymPlGH.Paper.Section14CompositeSourcesWBStageMerge
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsRot
public import SymPlGH.Paper.Section14RecordMoveShadedString
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageSteps

/-!
# The discs at the term of the unshaded bigon (Theorem 14.10, `The diagram`; Section 14.10, Lemma 14.43)

The host visit (`Record.visitRec`) rotates the contents of the faces by items of the readings, places cups and
rotates back across the dual of the string of `Q`; the merge (`Record.mergeCloseRoot`) rotates the two contents by the
letters of items across nodes written for the dual of their strings (`Record.rotBy`), juxtaposes them as the shaded
bigon does, closes, and keeps the contents when the faces merge. A rotation finds the disc of its map when the sides
of the rotations are read, its items name nodes of the program and the words of the program are on the listed
letters. So the term grows the record (`dGrow_wbTerm`), with the vacuum step (`dGrow_vacFull`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

/-! ## Programs that grow -/

theorem Record.WordsOn.of_prefix {letters : List ℕ} {s s' : Record} (h : ∃ more, s'.program = s.program ++ more)
    (h' : Record.WordsOn letters s') : Record.WordsOn letters s := by
  obtain ⟨more, hm⟩ := h
  intro p hp
  have := h' p (by rw [hm, List.length_append]; omega)
  rwa [hm, WordProgram.word_append _ _ hp] at this

theorem backward_prefix_wb {ws more : WordProgram} (h : Backward (ws ++ more)) : Backward ws := by
  intro i hi
  have := h i (by rw [List.length_append]; omega)
  simpa only [List.getElem_append_left hi] using this

theorem backward_of_prefix_wb {s s' : Record} (h : ∃ more, s'.program = s.program ++ more)
    (h' : Backward s'.program) : Backward s.program := by
  obtain ⟨more, hm⟩ := h
  rw [hm] at h'
  exact backward_prefix_wb h'

theorem prefix_trans_wb {a b c : Record} (h : ∃ more, b.program = a.program ++ more)
    (h' : ∃ more, c.program = b.program ++ more) : ∃ more, c.program = a.program ++ more := by
  obtain ⟨m₁, h₁⟩ := h
  obtain ⟨m₂, h₂⟩ := h'
  exact ⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩

/-- The items of an entry of a face are items of the record. -/
theorem allItems_of_faceEntry_wb (r : Record) (x : ℕ) {l : List RItem} {it : RItem}
    (hl : l ∈ (r.faces.getD x ([], [], 0)).2.1) (hit : it ∈ l) : it ∈ r.allItems := by
  by_cases hx : x < r.faces.length
  · rw [List.getD_eq_getElem _ _ hx] at hl
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hx, List.mem_flatten.mpr ⟨l, hl, hit⟩⟩
  · rw [List.getD_eq_default _ _ (by omega)] at hl
    simp at hl

theorem mem_of_getD_entry {E : List (List RItem)} {j : ℕ} {it : RItem} (h : it ∈ E.getD j []) :
    ∃ l ∈ E, it ∈ l := by
  by_cases hj : j < E.length
  · rw [List.getD_eq_getElem _ _ hj] at h; exact ⟨_, List.getElem_mem hj, h⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h; simp at h

theorem allItems_of_faceReading_wb (r : Record) (x : ℕ) {it : RItem}
    (h : it ∈ Record.faceReading (r.faces.getD x ([], [], 0))) : it ∈ r.allItems := by
  unfold Record.faceReading at h
  obtain ⟨l, hl, hit⟩ := List.mem_flatten.mp h
  exact allItems_of_faceEntry_wb r x (List.mem_reverse.mp hl) hit

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {bank : Bool → ℕ → Prop}

section Ops

variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-! ## The host visit -/

theorem cupFace_program' (s : Record) (P' fi pos : ℕ) : (s.cupFace P' fi pos).program = s.program := by
  unfold Record.cupFace
  split
  · rfl
  · simp [Record.setForm, Record.setContent, Record.pushExprs_program]

theorem cupsAt_program' (P' fi : ℕ) : ∀ (ps : List ℕ) (s : Record), (Record.cupsAt P' fi ps s).program = s.program
  | [], _ => rfl
  | pos :: ps, s => by
    show (Record.cupsAt P' fi ps (s.cupFace P' fi pos)).program = _
    rw [cupsAt_program' P' fi ps, cupFace_program']

theorem contentStep_program_ext (r : Record) (V : WBVisitKeys) (fi : ℕ) (s : Record) :
    ∃ more, (V.contentStep (K := K) r ops fi s).program = s.program ++ more := by
  unfold WBVisitKeys.contentStep
  dsimp only
  split
  · exact prefix_trans_wb (prefix_trans_wb (rotItems_program_ext ops fi _ s)
      ⟨[], (cupsAt_program' _ _ _ _).trans (List.append_nil _).symm⟩) (rotItemFace_program_ext (ops := ops) _ fi _)
  · exact prefix_trans_wb (rotItems_program_ext ops fi _ s)
      ⟨[], (cupsAt_program' _ _ _ _).trans (List.append_nil _).symm⟩

theorem itemOf_inProgram (r : Record) (ws : WordProgram) (it : RItem) (h : it.node < ws.length) :
    (r.itemOf it).InProgram ws := by
  unfold Record.itemOf
  split <;> exact h

theorem itemOf_not_wire (r : Record) (it : RItem) (a : Letter) : r.itemOf it ≠ .wire a := by
  unfold Record.itemOf
  split <;> simp

/-- **The content of one face after the visit grows the record**, when the items of the record before the visit and
the node of `Q` are nodes of the program, the words of the program after it are on the listed letters, and the
sides of the rotations are read. -/
theorem dGrow_contentStep (hRW : RotReadSpecW Cat dimE wk m leg ops) (r : Record) (V : WBVisitKeys) (fi : ℕ)
    (s : Record) (hI : ∀ it ∈ r.allItems, it.node < s.program.length) (hQ : V.PQ < s.program.length)
    (hon : Record.WordsOn letters (V.contentStep (K := K) r ops fi s)) :
    Record.DGrow Cat dimE K wk m leg bank s (V.contentStep (K := K) r ops fi s) := by
  have hR := rotReadSpec_of_W hRW
  unfold WBVisitKeys.contentStep at hon ⊢
  dsimp only at hon ⊢
  set its := ((Record.faceReading (r.faces.getD fi ([], [], 0))).take
      (V.shift r (V.faceCups r (r.faces.getD fi ([], [], 0))) (Record.faceReading (r.faces.getD fi ([], [], 0)))
        (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))))).map r.itemOf with hits
  have hin : ∀ it ∈ its, it.InProgram s.program := by
    intro it hit
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
    exact itemOf_inProgram r _ x (hI x (allItems_of_faceReading_wb r fi (List.mem_of_mem_take hx)))
  have hwire : ∀ it ∈ its, ∀ a, it = .wire a → a.1 ∈ letters := by
    intro it hit a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hit
    exact absurd ha (itemOf_not_wire r x a)
  set ps := WBVisitKeys.cupPositions r (V.faceCups r (r.faces.getD fi ([], [], 0)))
    (WBVisitKeys.startReading (V.faceCups r (r.faces.getD fi ([], [], 0)))
      (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))))
  obtain ⟨m₁, h₁⟩ := rotItems_program_ext ops fi its s
  have hc₂ : (Record.cupsAt V.PQ fi ps (Record.rotItems ops fi its s)).program =
      (Record.rotItems ops fi its s).program := cupsAt_program' _ _ _ _
  split
  · next hw =>
    rw [if_pos hw] at hon
    have hon₂ : Record.WordsOn letters (Record.cupsAt V.PQ fi ps (Record.rotItems ops fi its s)) :=
      hon.of_prefix (rotItemFace_program_ext (ops := ops) _ fi _)
    have hon₁ : Record.WordsOn letters (Record.rotItems ops fi its s) := hon₂.of_prefix ⟨[], by rw [hc₂]; simp⟩
    have hQ' : (Item.node V.PQ false).InProgram (Record.cupsAt V.PQ fi ps (Record.rotItems ops fi its s)).program := by
      show V.PQ < _
      rw [hc₂, h₁, List.length_append]; omega
    exact ((dGrow_rotItems hR fi its s hin hwire hon₁).trans (dGrow_cupsAt _ fi _ _)).trans
      (dGrow_rotItemFace hR _ fi _ hQ' (fun a ha => by cases ha) hon)
  · next hw =>
    rw [if_neg hw] at hon
    have hon₁ : Record.WordsOn letters (Record.rotItems ops fi its s) := hon.of_prefix ⟨[], by rw [hc₂]; simp⟩
    exact (dGrow_rotItems hR fi its s hin hwire hon₁).trans (dGrow_cupsAt _ fi _ _)

theorem dGrow_contentSteps (hRW : RotReadSpecW Cat dimE wk m leg ops) (r : Record) (V : WBVisitKeys)
    (hI : ∀ it ∈ r.allItems, it.node < r.program.length) (hQ : V.PQ < r.program.length) :
    ∀ (l : List ℕ) (s : Record), r.program.length ≤ s.program.length →
      Record.WordsOn letters (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s) →
      Record.DGrow Cat dimE K wk m leg bank s (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s)
  | [], s, _, _ => Record.DGrow.refl s
  | fi :: l, s, hl, hon => by
    obtain ⟨more, hm⟩ := contentStep_program_ext ops r V fi s
    have hl' : r.program.length ≤ (V.contentStep (K := K) r ops fi s).program.length := by
      rw [hm, List.length_append]; omega
    have ih := dGrow_contentSteps hRW r V hI hQ l (V.contentStep (K := K) r ops fi s) hl' hon
    refine (dGrow_contentStep ops hRW r V fi s (fun it hit => by have := hI it hit; omega) (by omega)
      (hon.of_extends ih.ext)).trans ih

/-- **The record after the visit grows the record.** -/
theorem dGrow_visitRecord (hRW : RotReadSpecW Cat dimE wk m leg ops) (r : Record) (V : WBVisitKeys)
    (hI : ∀ it ∈ r.allItems, it.node < r.program.length) (hQ : V.PQ < r.program.length)
    (hon : Record.WordsOn letters (V.visitRecord r ops)) :
    Record.DGrow Cat dimE K wk m leg bank r (V.visitRecord r ops) := by
  unfold WBVisitKeys.visitRecord at hon ⊢
  refine Record.DGrow.trans ?_ (dGrow_contentSteps ops hRW r V hI hQ _ _ le_rfl hon)
  refine dGrow_of_contents ⟨[], by simp⟩ rfl rfl fun f hf => ?_
  simp only [List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨g, hg, rfl⟩

/-! ## The merge -/

theorem rotBy_program_ext (s : Record) (fi : ℕ) (l : List (ℕ × Bool)) :
    ∃ more, (s.rotBy ops fi l).program = s.program ++ more := by
  unfold Record.rotBy
  split
  · next p ws hpa =>
    obtain ⟨more, hm⟩ := pushAll_programGrow s.program (Record.dualPairs l)
    rw [hpa] at hm
    exact ⟨more, by rw [rotFace_program]; exact hm⟩
  · exact ⟨[], by simp⟩

/-- **A rotation of a content by the letters of items grows the record**, on a program that refers backwards, when
the items are nodes of the program, the words of the program after it are on the listed letters, and the sides of
the rotations are read. -/
theorem dGrow_rotBy (hRW : RotReadSpecW Cat dimE wk m leg ops) (s : Record) (fi : ℕ) (l : List (ℕ × Bool))
    (hB : Backward s.program) (hl : ∀ x ∈ l, x.1 < s.program.length) (hon : Record.WordsOn letters (s.rotBy ops fi l)) :
    Record.DGrow Cat dimE K wk m leg bank s (s.rotBy ops fi l) := by
  unfold Record.rotBy at hon ⊢
  split
  · next p ws hpa =>
    rw [hpa] at hon
    dsimp only at hon
    have hl' : ∀ x ∈ Record.dualPairs l, x.1 < s.program.length := by
      intro x hx
      simp only [Record.dualPairs, List.mem_map, List.mem_reverse] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hl y hy
    obtain ⟨⟨more, hm⟩, -, hplt, hacc, -⟩ := pushAll_spec hB (Record.dualPairs l) hl'
    rw [hpa] at hm hplt hacc
    dsimp only at hm hplt hacc
    have hp : p < ({ s with program := ws } : Record).program.length := hplt p rfl
    have hk : (itemsString s.program l).length = (({ s with program := ws } : Record).program.word p).length := by
      show _ = (ws.word p).length
      have e : accWordS ws (some p) = ws.word p := rfl
      rw [← e, hacc, itemsString_dualPairs_mg, dualWord_length_wb]
    have hon' : MagicBlocks.OnWord letters (({ s with program := ws } : Record).program.word p) := by
      have := hon p (by rw [rotFace_program]; exact hp)
      rwa [rotFace_program] at this
    exact (dGrow_of_same (s := s) (s' := ({ s with program := ws } : Record)) ⟨more, hm⟩ rfl rfl
      (fun _ h => h)).trans
      (dGrow_rotFace (rotReadSpec_of_W hRW) _ fi p _ hp hk hon')
  · exact Record.DGrow.refl s

theorem item_mem_merge_U (r : Record) (i : ℕ) {it : RItem} (h : it ∈ r.mgU i) : it ∈ r.allItems := by
  unfold Record.mgU at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨l, hl, hit⟩ := List.mem_flatten.mp h
    exact allItems_of_faceEntry_wb r _ (List.mem_of_mem_drop (List.mem_reverse.mp hl)) hit
  · obtain ⟨l, hl, hit⟩ := mem_of_getD_entry (List.mem_of_mem_take h)
    exact allItems_of_faceEntry_wb r _ hl hit

theorem item_mem_merge_S (r : Record) (i : ℕ) (vis : Bool) {it : RItem} (h : it ∈ r.mgS i vis) :
    it ∈ r.allItems := by
  unfold Record.mgS at h
  obtain ⟨l, hl, hit⟩ := mem_of_getD_entry (List.mem_of_mem_drop (List.mem_of_mem_take h))
  exact allItems_of_faceEntry_wb r _ hl hit

theorem item_mem_merge_V (r : Record) (i : ℕ) (vis : Bool) {it : RItem} (h : it ∈ r.mgV i vis) :
    it ∈ r.allItems := by
  unfold Record.mgV at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨l, hl, hit⟩ := mem_of_getD_entry (List.mem_of_mem_drop (List.mem_of_mem_drop h))
    exact allItems_of_faceEntry_wb r _ hl hit
  · obtain ⟨l, hl, hit⟩ := List.mem_flatten.mp h
    exact allItems_of_faceEntry_wb r _ (List.mem_of_mem_take (List.mem_reverse.mp hl)) hit

theorem item_mem_merge_pre (r : Record) (i : ℕ) (vis : Bool) {it : RItem} (h : it ∈ r.mgDiskPre i vis) :
    it ∈ r.allItems := by
  unfold Record.mgDiskPre at h
  split at h
  · exact allItems_of_faceReading_wb r _ ((List.takeWhile_sublist _).subset h)
  · simp at h

/-- **The steps of the content of the merged face grow the record**: two rotations, the juxtaposition, a step that
grows the record, and a rotation, on a program that refers backwards with words on the listed letters after them,
when the items of the rotations are nodes of the program. -/
theorem dGrow_mgSteps (hRW : RotReadSpecW Cat dimE wk m leg ops) (r : Record) (fB fD : ℕ)
    (l₁ l₂ l₃ : List (ℕ × Bool)) (f : Record → Record) (gf : ∀ s, Record.DGrow Cat dimE K wk m leg bank s (f s))
    (hl₁ : ∀ x ∈ l₁, x.1 < r.program.length) (hl₂ : ∀ x ∈ l₂, x.1 < r.program.length)
    (hl₃ : ∀ x ∈ l₃, x.1 < r.program.length)
    (hB : Backward ((f (((r.rotBy ops fB l₁).rotBy ops fD l₂).mgJuxt ops fB fD)).rotBy ops fB l₃).program)
    (hon : Record.WordsOn letters ((f (((r.rotBy ops fB l₁).rotBy ops fD l₂).mgJuxt ops fB fD)).rotBy ops fB l₃)) :
    Record.DGrow Cat dimE K wk m leg bank r
      ((f (((r.rotBy ops fB l₁).rotBy ops fD l₂).mgJuxt ops fB fD)).rotBy ops fB l₃) := by
  set r₁ := r.rotBy ops fB l₁
  set r₂ := r₁.rotBy ops fD l₂
  set r₃ := r₂.mgJuxt ops fB fD
  set r₄ := f r₃
  have g₃ : Record.DGrow Cat dimE K wk m leg bank r₂ r₃ := dGrow_sbJuxt ops r₂ fB fD
  have g₄ : Record.DGrow Cat dimE K wk m leg bank r₃ r₄ := gf r₃
  have e₁ := rotBy_program_ext ops r fB l₁
  have e₂ := rotBy_program_ext ops r₁ fD l₂
  have e₅ := rotBy_program_ext ops r₄ fB l₃
  have e₃₄ : ∃ more, r₄.program = r₂.program ++ more := prefix_trans_wb g₃.ext.program g₄.ext.program
  have hl₁' : r.program.length ≤ r₁.program.length := by obtain ⟨mo, h⟩ := e₁; rw [h]; simp
  have hl₂' : r₁.program.length ≤ r₂.program.length := by obtain ⟨mo, h⟩ := e₂; rw [h]; simp
  have hl₄' : r₂.program.length ≤ r₄.program.length := by obtain ⟨mo, h⟩ := e₃₄; rw [h]; simp
  have hon₄ : Record.WordsOn letters r₄ := hon.of_prefix e₅
  have hon₂ : Record.WordsOn letters r₂ := hon₄.of_prefix e₃₄
  have hon₁ : Record.WordsOn letters r₁ := hon₂.of_prefix e₂
  have hB₄ : Backward r₄.program := backward_of_prefix_wb e₅ hB
  have hB₂ : Backward r₂.program := backward_of_prefix_wb e₃₄ hB₄
  have hB₁ : Backward r₁.program := backward_of_prefix_wb e₂ hB₂
  have hB₀ : Backward r.program := backward_of_prefix_wb e₁ hB₁
  have h₁ := dGrow_rotBy (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg) ops hRW r fB l₁ hB₀
    hl₁ hon₁
  have h₂ := dGrow_rotBy (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg) ops hRW r₁ fD l₂ hB₁
    (fun x hx => lt_of_lt_of_le (hl₂ x hx) hl₁') hon₂
  have h₅ := dGrow_rotBy (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg) ops hRW r₄ fB l₃ hB₄
    (fun x hx => by have := hl₃ x hx; omega) hon
  exact (((h₁.trans h₂).trans g₃).trans g₄).trans h₅

theorem pairs_lt_of_items (r : Record) (hI : ∀ it ∈ r.allItems, it.node < r.program.length) (L : List RItem)
    (hL : ∀ it ∈ L, it ∈ r.allItems) : ∀ x ∈ L.map r.itemPair, x.1 < r.program.length := by
  intro x hx
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  exact hI it (hL it hit)

/-- **The content of the merged face grows the record**, from a record whose items are nodes of the program, on a
program that refers backwards with words on the listed letters after it, when the sides of the rotations are
read. -/
theorem dGrow_mgContent (hRW : RotReadSpecW Cat dimE wk m leg ops) (r : Record) (i : ℕ) (vis : Bool)
    (hI : ∀ it ∈ r.allItems, it.node < r.program.length) (hB : Backward (r.mgContent i vis ops).program)
    (hon : Record.WordsOn letters (r.mgContent i vis ops)) :
    Record.DGrow Cat dimE K wk m leg bank r (r.mgContent i vis ops) := by
  have hl₁ := pairs_lt_of_items r hI (r.mgU i ++ r.mgS i vis)
    fun it hit => (List.mem_append.mp hit).elim (item_mem_merge_U r i) (item_mem_merge_S r i vis)
  have hl₂ := pairs_lt_of_items r hI (r.mgDiskPre i vis) fun it hit => item_mem_merge_pre r i vis hit
  have hl₃ := pairs_lt_of_items r hI (r.mgV i vis) fun it hit => item_mem_merge_V r i vis hit
  unfold Record.mgContent at hB hon ⊢
  dsimp only at hB hon ⊢
  rcases hS : r.mgS i vis with _ | ⟨it, _ | ⟨it', rest⟩⟩
  · simp only [hS] at hB hon hl₁ ⊢
    exact dGrow_mgSteps ops hRW r _ _ _ _ _ id (fun s => Record.DGrow.refl s) hl₁ hl₂ hl₃ hB hon
  · simp only [hS] at hB hon hl₁ ⊢
    exact dGrow_mgSteps ops hRW r _ _ _ _ _
      (fun s => s.mgClose (r.faceIdx (r.graph.mgKz i))
        (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length it.node (r.itemInv it))
      (fun s => by rw [Record.mgClose_eq_sbClose]; exact dGrow_sbClose s _ _ _ _) hl₁ hl₂ hl₃ hB hon
  · simp only [hS] at hB hon hl₁ ⊢
    exact dGrow_mgSteps ops hRW r _ _ _ _ _ id (fun s => Record.DGrow.refl s) hl₁ hl₂ hl₃ hB hon

theorem dGrow_mgBase (r : Record) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool)) :
    Record.DGrow Cat dimE K wk m leg bank r (r.mgBase i ρ) := by
  refine dGrow_of_contents ⟨[], by simp [Record.mgBase]⟩ rfl rfl fun f hf => ?_
  simp only [Record.mgBase, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  have hg' := List.mem_of_mem_eraseIdx hg
  rcases mem_modify_or _ r.faces _ g hg' with h | ⟨y, hy, rfl⟩
  · exact ⟨g, h, rfl⟩
  · exact ⟨y, hy, rfl⟩

theorem dGrow_mergeOp (hRW : RotReadSpecW Cat dimE wk m leg ops) (r : Record) (i : ℕ) (vis : Bool)
    (hI : ∀ it ∈ r.allItems, it.node < r.program.length) (hB : Backward (r.mergeOp i vis ops).program)
    (hon : Record.WordsOn letters (r.mergeOp i vis ops)) :
    Record.DGrow Cat dimE K wk m leg bank r (r.mergeOp i vis ops) := by
  unfold Record.mergeOp at hB hon ⊢
  exact (dGrow_mgContent ops hRW r i vis hI hB hon).trans (dGrow_mgBase _ _ _)

theorem dGrow_rootCloseOp (s : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) :
    Record.DGrow Cat dimE K wk m leg bank s (s.rootCloseOp fi pos v ρ) := by
  have g := dGrow_sbClose (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg) (bank := bank) s fi pos
    ρ.2.1 (!ρ.2.2)
  rw [← Record.mgClose_eq_sbClose] at g
  refine g.trans (dGrow_of_contents ⟨[], by simp [Record.rootCloseOp]⟩ (by simp [Record.rootCloseOp])
    (by simp [Record.rootCloseOp]) fun f hf => ?_)
  simp only [Record.rootCloseOp, List.mem_map] at hf
  obtain ⟨g', hg, rfl⟩ := hf
  exact ⟨g', hg, rfl⟩

/-- **The merge with the dead root closed grows the record**, from a record whose items are nodes of the program, on a
program that refers backwards with words on the listed letters after it, when the sides of the rotations are
read. -/
theorem dGrow_mergeCloseRoot (hRW : RotReadSpecW Cat dimE wk m leg ops) (r : Record) (i : ℕ) (vis : Bool)
    (hI : ∀ it ∈ r.allItems, it.node < r.program.length) (hB : Backward (r.mergeCloseRoot ops i vis).program)
    (hon : Record.WordsOn letters (r.mergeCloseRoot ops i vis)) :
    Record.DGrow Cat dimE K wk m leg bank r (r.mergeCloseRoot ops i vis) := by
  unfold Record.mergeCloseRoot at hB hon ⊢
  rcases hρ : r.mgRoot i vis with _ | ρ
  · simp only [hρ] at hB hon ⊢
    exact dGrow_mergeOp ops hRW r i vis hI hB hon
  · simp only [hρ] at hB hon ⊢
    by_cases hd : ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
    · rw [if_pos hd] at hB hon ⊢
      have gc := dGrow_rootCloseOp (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg)
        (bank := bank) (r.mergeOp i vis ops) (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then
          r.faceIdx (r.graph.mgKz i) - 1 else r.faceIdx (r.graph.mgKz i))
        (itemsString r.program ((r.mgU i).map r.itemPair)).length (rankBelow (ubKeep r.graph i) (r.graph.mgKz i))
        (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩)
      exact (dGrow_mergeOp ops hRW r i vis hI (backward_of_prefix_wb gc.ext.program hB)
        (hon.of_prefix gc.ext.program)).trans gc
    · rw [if_neg hd] at hB hon ⊢
      exact dGrow_mergeOp ops hRW r i vis hI hB hon

end Ops

/-! ## The term -/

section Term

variable {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The host visit grows the record**, when the items of the record and the node of `Q` are nodes of the program
and the words of the program after it are on the listed letters. -/
theorem dGrow_visitRec (hRW : RotReadSpecW Cat dimE wk m leg ops) (r : Record) (i : ℕ)
    (hI : ∀ it ∈ r.allItems, it.node < r.program.length) (hQ : r.hasQ i → (r.wbVisitKeys i).PQ < r.program.length)
    (hon : Record.WordsOn letters (Record.visitRec ops r i)) :
    Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r (Record.visitRec ops r i) := by
  unfold Record.visitRec at hon ⊢
  split
  · next h => rw [if_pos h] at hon; exact dGrow_visitRecord ops hRW r _ hI (hQ h) hon
  · exact Record.DGrow.refl r

/-- **The term of the unshaded bigon grows the record**: the vacuum step, the host visit and the merge with the dead
root closed, from a record whose stored forms are banked, when the items of the face beyond, of the record after the
vacuum step and of the record after the visit, and the node of `Q`, are nodes of the program, the program after the
term refers backwards with words on the listed letters, and the sides of the rotations are read. -/
theorem dGrow_wbTerm (hRW : RotReadSpecW Cat dimE wk m leg ops) (r : Record) (i : ℕ)
    (hBr : Banked (fun s b => K.bank s (K.wire b)) r)
    (hY : ∀ fm N, r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm → fm.left = some N →
      ∀ it ∈ (r.vacSplit i (K.wire N)).1 ++ (r.vacSplit i (K.wire N)).2, it.node < r.program.length)
    (hI₁ : ∀ it ∈ (Record.vacRec ops r i).allItems, it.node < (Record.vacRec ops r i).program.length)
    (hQ : (Record.vacRec ops r i).hasQ i →
      ((Record.vacRec ops r i).wbVisitKeys i).PQ < (Record.vacRec ops r i).program.length)
    (hI₂ : ∀ it ∈ (Record.visitRec ops (Record.vacRec ops r i) i).allItems,
      it.node < (Record.visitRec ops (Record.vacRec ops r i) i).program.length)
    (hB : Backward ((Record.visitRec ops (Record.vacRec ops r i) i).mergeCloseRoot ops i
      ((Record.vacRec ops r i).hasQ i)).program)
    (hon : Record.WordsOn letters ((Record.visitRec ops (Record.vacRec ops r i) i).mergeCloseRoot ops i
      ((Record.vacRec ops r i).hasQ i))) :
    Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r
      (let v := Record.vacRec ops r i;
        (Record.visitRec ops v i).mergeCloseRoot ops i (v.hasQ i)) := by
  dsimp only
  have gM := dGrow_mergeCloseRoot (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg) ops hRW
    (Record.visitRec ops (Record.vacRec ops r i) i) i ((Record.vacRec ops r i).hasQ i) hI₂ hB hon
  have gW := dGrow_visitRec (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hRW
    (Record.vacRec ops r i) i hI₁ hQ (hon.of_extends gM.ext)
  have gV := dGrow_vacFull (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hRW i hBr hY
    ((hon.of_extends gM.ext).of_extends gW.ext)
  exact gV.trans (gW.trans gM)

end Term

end SymPlGH.Paper.Section14Composite
