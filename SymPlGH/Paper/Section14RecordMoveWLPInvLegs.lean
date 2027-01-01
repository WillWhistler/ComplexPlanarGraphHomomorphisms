module

public import SymPlGH.Paper.Section14RecordMoveWLPInvReading
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvNodes

/-!
# The items of the content of the face beyond after the move (proof of Lemma 14.23)

The content of the face beyond is written by four steps (`wlpContent`): a rotation, a juxtaposition after the emitted
vector, a closing along `U` and a rotation. Read on any record that extends the steps, a rotation by the letters of
leading items moves them to the end (`legs_rotStep`), a juxtaposition puts the items side by side (`legs_juxtStep`),
and a closing removes items that spell the closed string and its dual (`legs_closeStep`). So a content with the items
`A F C` (`F` the far side of `U`) and an emitted vector with the items `N UI` (`UI` the near side of `U`) give the new
content the items `A N C` (`legs_wlpContent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop}

theorem WlpExt.getElem' {s R : Record} (h : WlpExt s R) (i : ℕ) (hi : i < s.exprs.length) :
    ∃ hi' : i < R.exprs.length, R.exprs[i]'hi' = s.exprs[i] := by
  obtain ⟨-, me, hme⟩ := h
  have : i < R.exprs.length := by rw [hme, List.length_append]; omega
  exact ⟨this, by simp only [hme, List.getElem_append_left hi]⟩

theorem WlpExt.word {s R : Record} (h : WlpExt s R) {p : ℕ} (hp : p < s.program.length) :
    R.program.word p = s.program.word p := by
  obtain ⟨⟨mp, hmp⟩, -⟩ := h
  rw [hmp]; exact WordProgram.word_append _ _ hp

theorem items_nil_of_length {ws : WordProgram} {A : List Item} (h : (itemsWord ws A).length = 0)
    (hne : ∀ it ∈ A, it.word ws ≠ []) : A = [] := by
  cases A with
  | nil => rfl
  | cons a A =>
    exfalso
    simp only [itemsWord, List.flatMap_cons, List.length_append] at h
    exact hne a List.mem_cons_self (List.length_eq_zero_iff.mp (by omega))

section Steps

variable (ops : KitFormOps K Kt letters bank Gen)

theorem wlpRotStep_node (s : Record) (fm : BVForm) (y : ℕ × Bool) (l : List (ℕ × Bool)) :
    (wlpRotStep ops s fm (y :: l)).2.node = s.exprs.length + 4 ∧
      ∃ h : s.exprs.length + 4 < (wlpRotStep ops s fm (y :: l)).1.exprs.length,
        (wlpRotStep ops s fm (y :: l)).1.exprs[s.exprs.length + 4]'h =
          .rotate fm.node (itemsString s.program (y :: l)).length := by
  refine ⟨rfl, ?_⟩
  have e : (wlpRotStep ops s fm (y :: l)).1.exprs = s.exprs ++ rotateNodes ops
      { s with program := (wlpDualNode s.program (y :: l)).2 } fm (wlpDualNode s.program (y :: l)).1
      (itemsString s.program (y :: l)).length := Record.pushExprs_exprs _ _
  refine ⟨by rw [e]; simp [rotateNodes], ?_⟩
  simp only [e, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rfl

/-- **The items of a rotation step**: leading items whose letters are those rotated go to the end. -/
theorem legs_rotStep {s R : Record} (fm : BVForm) (l : List (ℕ × Bool)) (hx : WlpExt (wlpRotStep ops s fm l).1 R)
    (hn : fm.node < s.exprs.length) {A B : List Item} (hl : R.LegsAt K fm.node [] (A ++ B))
    (hA : (itemsWord R.program A).length = (itemsString s.program l).length)
    (hne : ∀ it ∈ A, it.word R.program ≠ []) : R.LegsAt K (wlpRotStep ops s fm l).2.node [] (B ++ A) := by
  cases l with
  | nil =>
    rw [items_nil_of_length (by rw [hA]; rfl) hne] at hl ⊢
    simpa [wlpRotStep] using hl
  | cons y l =>
    obtain ⟨hnode, hlt, he⟩ := wlpRotStep_node ops s fm y l
    obtain ⟨hlt', he'⟩ := hx.getElem' _ hlt
    rw [hnode]
    have hs : splitItems R.program (itemsString s.program (y :: l)).length (A ++ B) = some (A, B) := by
      rw [← hA]; exact splitItems_of_append _ _ _ hne
    exact legsAt_rotate hlt' (he'.trans he) (by omega) hl hs

theorem juxtStep_node (s : Record) (f₁ f₂ : BVForm) :
    (wlpJuxtStep ops s f₁ f₂).2.node = s.exprs.length + 4 ∧
      ∃ h : s.exprs.length + 4 < (wlpJuxtStep ops s f₁ f₂).1.exprs.length,
        (wlpJuxtStep ops s f₁ f₂).1.exprs[s.exprs.length + 4]'h = .juxt f₁.node f₂.node := by
  refine ⟨rfl, ?_⟩
  have e : (wlpJuxtStep ops s f₁ f₂).1.exprs = s.exprs ++
      ([.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
          ((List.range (wlpOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
            (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (s.program.length + ·))
          ((List.range (wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left).length).map
            (s.program.length + (wlpOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
              (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length + ·))] ++
        juxtNodes (s.exprs.length + 1) f₁ f₂ s.exprs.length
          (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)) := Record.pushExprs_exprs _ _
  refine ⟨by rw [e]; simp [juxtNodes], ?_⟩
  simp only [e, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rfl

/-- **The items of a juxtaposition step.** -/
theorem legs_juxtStep {s R : Record} (f₁ f₂ : BVForm) (hx : WlpExt (wlpJuxtStep ops s f₁ f₂).1 R)
    (h₁ : f₁.node < s.exprs.length) (h₂ : f₂.node < s.exprs.length) {t₁ t₂ : List Item}
    (l₁ : R.LegsAt K f₁.node [] t₁) (l₂ : R.LegsAt K f₂.node [] t₂) :
    R.LegsAt K (wlpJuxtStep ops s f₁ f₂).2.node [] (t₁ ++ t₂) := by
  obtain ⟨hnode, hlt, he⟩ := juxtStep_node ops s f₁ f₂
  obtain ⟨hlt', he'⟩ := hx.getElem' _ hlt
  rw [hnode]
  simpa using legsAt_juxt hlt' (he'.trans he) (by omega) (by omega) l₁ l₂

end Steps

/-- The closed string of a closing step along `U = (k, p, inv)`: the string of `p`, or its dual. -/
def wlpCloseWord (ws : WordProgram) (p : ℕ) (inv : Bool) : Word :=
  if inv then ws.word p else WordNode.dualWord (ws.word p)

/-- **The items of a closing step along `U`**: items spelling the closed string and its dual are removed. -/
theorem legs_closeStep {s R : Record} (fm : BVForm) (pos k p : ℕ) (inv : Bool)
    (hx : WlpExt (wlpCloseStep s fm pos (some (k, p, inv))).1 R) (hn : fm.node < s.exprs.length)
    (hp : p < s.program.length) {N UI F C : List Item} (hl : R.LegsAt K fm.node [] (N ++ (UI ++ F) ++ C))
    (hN : (itemsWord R.program N).length = pos) (hUI : itemsWord R.program UI = wlpCloseWord s.program p inv)
    (hF : itemsWord R.program F = WordNode.dualWord (wlpCloseWord s.program p inv))
    (hne : ∀ it ∈ N ++ UI ++ F, it.word R.program ≠ []) :
    R.LegsAt K (wlpCloseStep s fm pos (some (k, p, inv))).2.node [] (N ++ C) := by
  have ne : ∀ l : List Item, (∀ it ∈ l, it ∈ N ++ UI ++ F) → ∀ it ∈ l, it.word R.program ≠ [] :=
    fun l hl it hit => hne it (hl it hit)
  -- the closing node and its string
  obtain ⟨p₀, hw₀, hlt, he, hnode⟩ : ∃ p₀, R.program.word p₀ = wlpCloseWord s.program p inv ∧
      ∃ h : s.exprs.length + 1 < (wlpCloseStep s fm pos (some (k, p, inv))).1.exprs.length,
        (wlpCloseStep s fm pos (some (k, p, inv))).1.exprs[s.exprs.length + 1]'h = .close fm.node pos p₀ ∧
        (wlpCloseStep s fm pos (some (k, p, inv))).2.node = s.exprs.length + 1 := by
    cases inv
    · refine ⟨s.program.length, ?_, ?_⟩
      · have hx' := hx.word (s := (wlpCloseStep s fm pos (some (k, p, false))).1)
          (p := s.program.length) (by
            show s.program.length < (Record.pushExprs _ _).program.length
            rw [Record.pushExprs_program']; simp)
        rw [hx']
        show (Record.pushExprs _ _).program.word _ = _
        rw [Record.pushExprs_program']
        show (s.program ++ [WordNode.dual p]).word s.program.length = _
        rw [word_snoc_wlpi]; rfl
      · have e : (wlpCloseStep s fm pos (some (k, p, false))).1.exprs =
            s.exprs ++ [.close fm.map pos s.program.length, .close fm.node pos s.program.length] :=
          Record.pushExprs_exprs _ _
        exact ⟨by rw [e]; simp, by simp only [e, List.getElem_append_right (Nat.le_add_right _ _)]; simp, rfl⟩
    · refine ⟨p, ?_, ?_⟩
      · rw [hx.word (by
          show p < (Record.pushExprs _ _).program.length
          rw [Record.pushExprs_program']; exact hp)]
        show (Record.pushExprs _ _).program.word p = _
        rw [Record.pushExprs_program']; rfl
      · have e : (wlpCloseStep s fm pos (some (k, p, true))).1.exprs =
            s.exprs ++ [.close fm.map pos p, .close fm.node pos p] := Record.pushExprs_exprs _ _
        exact ⟨by rw [e]; simp, by simp only [e, List.getElem_append_right (Nat.le_add_right _ _)]; simp, rfl⟩
  obtain ⟨hlt', he'⟩ := hx.getElem' _ hlt
  rw [hnode]
  have s₁ : splitItems R.program pos (N ++ ((UI ++ F) ++ C)) = some (N, (UI ++ F) ++ C) := by
    rw [← hN]; exact splitItems_of_append _ _ _ (ne N (fun it h => by simp [h]))
  have hlenU : 2 * (R.program.word p₀).length = (itemsWord R.program (UI ++ F)).length := by
    rw [length_itemsWord_append, hUI, hF, hw₀]; simp [WordNode.dualWord]; omega
  have s₂ : splitItems R.program (2 * (R.program.word p₀).length) ((UI ++ F) ++ C) = some (UI ++ F, C) := by
    rw [hlenU]
    exact splitItems_of_append _ _ _ (ne (UI ++ F) (fun it h => by simp at h ⊢; tauto))
  rw [List.append_assoc] at hl
  exact legsAt_close hlt' (he'.trans he) (by omega) hl s₁ s₂ (by rw [itemsWord_append', hUI, hF, hw₀])

theorem itemsString_progExt_pairs (r : Record) (ws m : WordProgram) (l : List RItem) (hl : ∀ it ∈ l, it.node < ws.length) :
    itemsString (ws ++ m) (l.map r.wlpItemPair) = itemsString ws (l.map r.wlpItemPair) := by
  unfold itemsString
  refine List.flatMap_congr fun x hx => ?_
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  simp only [crossWord]
  rw [show (r.wlpItemPair it).1 = it.node from rfl, WordProgram.word_append _ _ (hl it hit)]

theorem mem_AFCNU_of_NUF {α : Type} {A F C N UI : List α} {x : α} (h : x ∈ N ++ UI ++ F) :
    x ∈ A ++ F ++ C ++ N ++ UI := by
  simp only [List.mem_append] at h ⊢; tauto

theorem mem_AFCNU_of_NC {α : Type} {A F C N UI : List α} {x : α} (h : x ∈ N ++ C) :
    x ∈ A ++ F ++ C ++ N ++ UI := by
  simp only [List.mem_append] at h ⊢; tauto

section Content

variable (ops : KitFormOps K Kt letters bank Gen)

theorem rotStep_node_lt (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) (hn : fm.node < s.exprs.length) :
    (wlpRotStep ops s fm l).2.node < (wlpRotStep ops s fm l).1.exprs.length := by
  cases l with
  | nil => exact hn
  | cons y l => obtain ⟨e, h, -⟩ := wlpRotStep_node ops s fm y l; rw [e]; exact h

theorem juxtStep_node_lt (s : Record) (f₁ f₂ : BVForm) :
    (wlpJuxtStep ops s f₁ f₂).2.node < (wlpJuxtStep ops s f₁ f₂).1.exprs.length := by
  obtain ⟨e, h, -⟩ := juxtStep_node ops s f₁ f₂; rw [e]; exact h

theorem closeStep_node_lt (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool))
    (hn : fm.node < s.exprs.length) :
    (wlpCloseStep s fm pos U).2.node < (wlpCloseStep s fm pos U).1.exprs.length := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact hn
  · cases inv
    · show _ < (Record.pushExprs _ _).exprs.length
      rw [Record.pushExprs_length]; simp [wlpCloseStep]
    · show _ < (Record.pushExprs _ _).exprs.length
      rw [Record.pushExprs_length]; simp [wlpCloseStep]

theorem wlpExt_le {s s' : Record} (h : WlpExt s s') : s.exprs.length ≤ s'.exprs.length := by
  obtain ⟨-, me, hme⟩ := h; rw [hme, List.length_append]; omega

/-- **The items of the new content of the face beyond**: from a content with the items `A F C` and an emitted
vector with the items `N UI`, where `A` has the letters of the items before the far side of `U`, `N` those of the new
items, `N C` those of the new items and the items after `U`, and `UI`, `F` spell the closed string and its dual, the
new content has the items `A N C`. -/
theorem legs_wlpContent {R : Record} (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool))
    (new : List RItem) (hR : WlpExt (wlpContent ops lk r d U new).1 R)
    (hρ : (r.wlpFρ d).node < r.exprs.length) (hE : (r.wlpFE lk d).node < (r.wlpS₀ lk d).exprs.length)
    {A F C N UI : List Item} (lρ : R.LegsAt K (r.wlpFρ d).node [] (A ++ F ++ C))
    (lE : R.LegsAt K (r.wlpFE lk d).node [] (N ++ UI))
    (hk₁ : (itemsWord R.program A).length =
      (itemsString (r.wlpS₀ lk d).program ((r.wlpPre d).map r.wlpItemPair)).length)
    (hpos : (itemsWord R.program N).length = itemsLetters (r.wlpS₀ lk d).program new)
    (hk₃ : (itemsWord R.program (N ++ C)).length =
      (itemsString (r.wlpS₀ lk d).program ((new ++ r.wlpSuf d U).map r.wlpItemPair)).length)
    (hsufn : ∀ it ∈ new ++ r.wlpSuf d U, it.node < (r.wlpS₀ lk d).program.length)
    (hUn : U = none → UI = [] ∧ F = [])
    (hUs : ∀ k p inv, U = some (k, p, inv) → p < r.program.length ∧
      itemsWord R.program UI = wlpCloseWord r.program p inv ∧
      itemsWord R.program F = WordNode.dualWord (wlpCloseWord r.program p inv))
    (hne : ∀ it ∈ A ++ F ++ C ++ N ++ UI, it.word R.program ≠ []) :
    R.LegsAt K (wlpContent ops lk r d U new).2.node [] (A ++ N ++ C) := by
  have ne : ∀ l : List Item, (∀ it ∈ l, it ∈ A ++ F ++ C ++ N ++ UI) → ∀ it ∈ l, it.word R.program ≠ [] :=
    fun l hl it hit => hne it (hl it hit)
  set s₀ := r.wlpS₀ lk d
  set x₁ := wlpRotStep ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  set x₂ := wlpJuxtStep ops x₁.1 (r.wlpFE lk d) x₁.2
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have e₁ : WlpExt s₀ x₁.1 := wlpRotStep_ext ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  have e₂ : WlpExt x₁.1 x₂.1 := wlpJuxtStep_ext ops x₁.1 (r.wlpFE lk d) x₁.2
  have e₃ : WlpExt x₂.1 x₃.1 := wlpCloseStep_ext x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have e₄ := wlpRotStep_ext ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)
  have h₄R : WlpExt x₃.1 R := e₄.trans hR
  have h₃R : WlpExt x₂.1 R := e₃.trans h₄R
  have h₂R : WlpExt x₁.1 R := e₂.trans h₃R
  have hs₀ : r.exprs.length ≤ s₀.exprs.length := by simp [s₀]
  -- step 1
  have l₁ := legs_rotStep ops (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair) h₂R (by omega) (A := A) (B := F ++ C)
    (by rw [← List.append_assoc]; exact lρ) hk₁ (ne A (fun it h => by simp [h]))
  have n₁ := rotStep_node_lt ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair) (by omega)
  -- step 2
  have l₂ := legs_juxtStep ops (r.wlpFE lk d) x₁.2 h₃R (by have := wlpExt_le e₁; omega) n₁ lE l₁
  have n₂ := juxtStep_node_lt ops x₁.1 (r.wlpFE lk d) x₁.2
  -- step 3
  have hp₂ : ∃ m, x₂.1.program = r.program ++ m := by
    obtain ⟨⟨a, ha⟩, -⟩ := e₁.trans e₂
    exact ⟨lk.prog r d ++ a, by rw [ha]; simp [s₀, List.append_assoc]⟩
  obtain ⟨m₂, hm₂⟩ := hp₂
  have l₃ : R.LegsAt K x₃.2.node [] (N ++ (C ++ A)) := by
    rcases hU : U with _ | ⟨k, p, inv⟩
    · obtain ⟨rfl, rfl⟩ := hUn hU
      have : x₃ = (x₂.1, x₂.2) := by simp only [x₃, hU]; rfl
      have eq : (N ++ []) ++ (([] ++ C) ++ A) = N ++ (C ++ A) := by
        simp only [List.append_nil, List.nil_append]
      rw [eq] at l₂
      rw [this]; exact l₂
    · obtain ⟨hp, hUI, hF⟩ := hUs k p inv hU
      have hcw : wlpCloseWord x₂.1.program p inv = wlpCloseWord r.program p inv := by
        simp only [wlpCloseWord, hm₂, WordProgram.word_append _ _ hp]
      have hx : WlpExt (wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) (some (k, p, inv))).1 R := by
        rw [← hU]; exact h₄R
      have hneC : ∀ it ∈ N ++ UI ++ F, it.word R.program ≠ [] :=
        ne _ (fun it h => mem_AFCNU_of_NUF h)
      have := legs_closeStep x₂.2 (itemsLetters s₀.program new) k p inv hx n₂
        (by rw [hm₂, List.length_append]; omega) (N := N) (UI := UI) (F := F) (C := C ++ A)
        (by
          have eq : (N ++ UI) ++ ((F ++ C) ++ A) = N ++ (UI ++ F) ++ (C ++ A) := by
            simp only [List.append_assoc]
          rw [eq] at l₂; exact l₂) hpos (by rw [hcw]; exact hUI) (by rw [hcw]; exact hF) hneC
      simp only [x₃, hU]; exact this
  -- step 4
  have hp₃ : ∃ m, x₃.1.program = s₀.program ++ m := by
    obtain ⟨⟨a, ha⟩, -⟩ := (e₁.trans e₂).trans e₃
    exact ⟨a, ha⟩
  obtain ⟨m₃, hm₃⟩ := hp₃
  have hk₃' : (itemsWord R.program (N ++ C)).length =
      (itemsString x₃.1.program ((new ++ r.wlpSuf d U).map r.wlpItemPair)).length := by
    rw [hm₃, itemsString_progExt_pairs r _ _ _ hsufn]; exact hk₃
  have l₄ := legs_rotStep ops x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair) hR
    (closeStep_node_lt x₂.1 x₂.2 _ U n₂)
    (A := N ++ C) (B := A) (by rw [List.append_assoc]; exact l₃) hk₃'
    (ne _ (fun it h => mem_AFCNU_of_NC h))
  rw [← List.append_assoc] at l₄
  exact l₄

end Content

end SymPlGH.Paper.Section14Record
