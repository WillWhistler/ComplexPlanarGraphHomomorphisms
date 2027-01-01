module

public import SymPlGH.Paper.Section14RecordMoveSizeUbPass
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapCount
public import SymPlGH.Paper.Section14RecordMoveWBClearRec

/-!
# The numbers written by the relisting, the wrapped pass and the flip (proof of Lemma 14.23)

A step appends to the program and to the expressions with new nodes within the bounds of Lemma 14.23
(`Record.AppendsOK`, as `Grows` without the count of the forms). The listing of a face from another dart
(`relistPlain`) writes the rotation of its content by the letters of the items read first; the form set aside and
rotated (`wrapFix`) writes four nodes of a rotation; so the fixed relisting (`relistAuto`), the pass of a corner
(`passRec`), the wrapped pass (`wrapPassRec`) and the two passes of the clearing (`wbPassFirst`, `wbPassLast`) append
within the bounds when the items read first, the items of the records and the pieces of the moved stretch, times
`2^L`, are at most `X`. The flip of the crossing on a stem (`flipStem`) writes a dual into the program and renames the
node of one crossing. These steps keep the trees but for the pass (`passRec_trees`) and the flip (`flipStem_trees`),
keep the number of faces, the wires of the forms, and write at most one more form, none when the content they replace
has its form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The step from `s` to `s'` appends within the bounds**: to the program, and to the expressions with nodes of
free numbers at most `X` and no detached tree, once the program of `s'` has at most `L` nodes. -/
def Record.AppendsOK (L X : ℕ) (s s' : Record) : Prop :=
  (∃ m, s'.program = s.program ++ m) ∧ ∃ l, s'.exprs = s.exprs ++ l ∧ (s'.program.length ≤ L → ∀ e ∈ l, e.SizeOK X 0)

namespace Record.AppendsOK

variable {L X : ℕ} {s₁ s₂ s₃ : Record}

theorem refl (L X : ℕ) (s : Record) : s.AppendsOK L X s := ⟨⟨[], by simp⟩, [], by simp, by simp⟩

theorem of_grows (g : Grows L (ENode.SizeOK X 0) s₁ s₂) : s₁.AppendsOK L X s₂ := ⟨g.1, g.2.2⟩

theorem trans (h₁ : s₁.AppendsOK L X s₂) (h₂ : s₂.AppendsOK L X s₃) : s₁.AppendsOK L X s₃ := by
  obtain ⟨⟨m₁, p₁⟩, l₁, e₁, q₁⟩ := h₁
  obtain ⟨⟨m₂, p₂⟩, l₂, e₂, q₂⟩ := h₂
  refine ⟨⟨m₁ ++ m₂, by rw [p₂, p₁, List.append_assoc]⟩, l₁ ++ l₂, by rw [e₂, e₁, List.append_assoc], fun hL e he => ?_⟩
  have hL₂ : s₂.program.length ≤ L := by
    have := congrArg List.length p₂; simp only [List.length_append] at this; omega
  rcases List.mem_append.1 he with he | he
  · exact q₁ hL₂ e he
  · exact q₂ hL e he

theorem program_length_le (h : s₁.AppendsOK L X s₂) : s₁.program.length ≤ s₂.program.length := by
  obtain ⟨⟨m, p⟩, -⟩ := h; rw [p, List.length_append]; omega

theorem of_eq (hp : s₂.program = s₁.program) (he : s₂.exprs = s₁.exprs) : s₁.AppendsOK L X s₂ :=
  ⟨⟨[], by simp [hp]⟩, [], by simp [he], by simp⟩

end Record.AppendsOK

/-! ## Letters of the items -/

theorem itemWord_length_le (r : Record) (it : RItem) : (r.itemWord it).length ≤ 2 ^ r.program.length := by
  unfold Record.itemWord
  split
  · rw [SymPlGH.Record.Direct.length_dualWord]; exact crossWord_length_le_pow _ _ _
  · exact crossWord_length_le_pow _ _ _
  · exact word_length_le_pow _ _

theorem flatMap_itemWord_length_le (r : Record) : ∀ l : List RItem,
    (l.flatMap r.itemWord).length ≤ l.length * 2 ^ r.program.length
  | [] => by simp
  | it :: l => by
    have h₁ := flatMap_itemWord_length_le r l
    have h₂ := itemWord_length_le r it
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at h₁ ⊢
    rw [Nat.succ_mul]; omega

theorem relistFront_length_le' (r : Record) (fi j : ℕ) : (r.relistFront fi j).length ≤ r.items := by
  by_cases hfi : fi < r.faces.length
  · exact relistFront_length_le_items hfi j
  · have : r.faceGet fi = ([], [], 0) := by unfold Record.faceGet; rw [List.getD_eq_default _ _ (by omega)]
    simp [Record.relistFront, this]

/-! ## The relisting -/

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) {X L Z : ℕ}

theorem relistPlain_appends (r : Record) (fi j : ℕ) (hX : r.items * 2 ^ L ≤ X) :
    r.AppendsOK L X (r.relistPlain fi j) := by
  refine ⟨⟨[], by simp⟩, [r.relistNode fi j], rfl, fun hL e he => ?_⟩
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨?_, fun t w h => by simp [Record.relistNode] at h⟩
  simp only [Record.relistNode, ENode.FreeLe, Record.relistLetters]
  have hL' : r.program.length ≤ L := by simpa using hL
  exact (flatMap_itemWord_length_le r _).trans ((Nat.mul_le_mul (relistFront_length_le' r fi j)
    (pow_le_pow_of_le' hL')).trans hX)

theorem wrapFix_appends (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (s : Record) (fm : BVForm) (n p : ℕ) : s.AppendsOK L X (s.wrapFix ops fm n p) := by
  refine ⟨⟨[], by simp [Record.wrapFix]⟩, wrapNodes ops s fm p, rfl, fun hL e he => ?_⟩
  have hL' : s.program.length ≤ L := by simpa [Record.wrapFix] using hL
  exact rotateNodes_sizeOK ops hW hR s fm p _ ((word_length_le_pow _ _).trans ((pow_le_pow_of_le' hL').trans h2)) e
    (List.mem_of_mem_take he)

theorem pushWords_appends (s : Record) (more : WordProgram) : s.AppendsOK L X (s.pushWords more) :=
  ⟨⟨more, rfl⟩, [], by simp [Record.pushWords], by simp⟩

theorem relistFix_appends (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (r : Record) (fi j : ℕ) (hX : r.items * 2 ^ L ≤ X) :
    r.AppendsOK L X (Record.relistFix ops r fi j) :=
  ((relistPlain_appends r fi j hX).trans (pushWords_appends _ _)).trans (wrapFix_appends ops hW hR h2 _ _ _ _)

theorem relistAuto_appends (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (r : Record) (fi j : ℕ) (hX : r.items * 2 ^ L ≤ X) :
    r.AppendsOK L X (Record.relistAuto ops r fi j) := by
  unfold Record.relistAuto
  split
  · exact Record.AppendsOK.of_eq rfl rfl
  · exact relistFix_appends ops hW hR h2 r fi j hX

/-! ## The pass, without the count of the forms -/

theorem passRec_appends (r : Record) (k : ℕ)
    (hX : ((r.passRec k).items + r.items + (intervalPieces (r.passFz k)).length) * 2 ^ L ≤ X) :
    r.AppendsOK L X (r.passRec k) := by
  by_cases hne : r.passFz k = []
  · rw [passRec_of_eq r k hne]; exact Record.AppendsOK.refl L X r
  obtain ⟨m, hm⟩ := passWs_ext r k
  refine ⟨⟨m, by rw [passRec_program hne, hm]⟩, _, by rw [passRec_exprs hne, List.append_assoc], fun hL e he => ?_⟩
  have hL' : (r.passWs k).length ≤ L := by rw [← passRec_program hne]; exact hL
  have hpos := passPos_le hne
  have hpos' : r.passPos k + (r.passPn k).length * 2 ^ L ≤ X := by
    have e : (r.passPn k).length = (intervalPieces (r.passFz k)).length := length_pieceNodes _ _
    have h2 := pow_le_pow_of_le' hL'
    have := Nat.mul_le_mul_left ((r.passRec k).items + r.items) h2
    rw [e]; nlinarith
  rcases List.mem_append.1 he with he | he
  · exact cupChain_sizeOK _ hL' _ _ _ _ hpos' e he
  · exact cupChain_sizeOK _ hL' _ _ _ _ hpos' e he

/-! ## The wrapped pass and the two passes of the clearing -/

theorem sum_set_eq {α : Type} (g : α → ℕ) (l : List α) (i : ℕ) (a : α) (h : ∀ hi : i < l.length, g a = g l[i]) :
    ((l.set i a).map g).sum = (l.map g).sum := by
  by_cases hi : i < l.length
  · have := sum_map_set g l i a hi
    rw [h hi] at this; omega
  · rw [List.set_eq_of_length_le (by omega)]

theorem relistPlain_items (r : Record) (fi j : ℕ) : (r.relistPlain fi j).items = r.items := by
  unfold Record.items Record.relistPlain
  dsimp only
  refine sum_set_eq _ _ _ _ fun hi => ?_
  simp only [Record.relistFace, Record.faceGet, List.getD_eq_getElem _ _ hi, List.length_flatten,
    List.map_rotate]
  exact (List.rotate_perm _ _).sum_eq

theorem wrapPassRec_items (r : Record) (k fi : ℕ) :
    (r.wrapPassRec k fi ops).items = (r.wrapMid k fi).items := rfl

theorem wrapPassRec_appends (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (r : Record) (k fi : ℕ)
    (hX : ((r.wrapPassRec k fi ops).items + r.items + (intervalPieces (r.passFz k)).length) * 2 ^ L ≤ X) :
    r.AppendsOK L X (r.wrapPassRec k fi ops) := by
  have h₁ := relistPlain_appends (L := L) (X := X) r fi (r.wrapJ fi)
    ((Nat.mul_le_mul_right _ (by omega)).trans hX)
  have h₂ := passRec_appends (L := L) (X := X) (r.relistPlain fi (r.wrapJ fi)) k (by
    rw [relistPlain_items]
    have e : (r.relistPlain fi (r.wrapJ fi)).passFz k = r.passFz k := rfl
    rw [e]
    exact hX)
  exact ((h₁.trans h₂).trans (pushWords_appends _ _)).trans (wrapFix_appends ops hW hR h2 _ _ _ _)

theorem passAuto_appends (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (r : Record) (k i : ℕ)
    (hX : ((r.passAuto ops k i).items + r.items + (intervalPieces (r.passFz k)).length) * 2 ^ L ≤ X) :
    r.AppendsOK L X (r.passAuto ops k i) := by
  unfold Record.passAuto at hX ⊢
  by_cases h : (r.faceGet (r.diskIdx i)).1.head? = some (r.passA k)
  · rw [if_pos h] at hX ⊢; exact passRec_appends r k hX
  · rw [if_neg h] at hX ⊢; exact wrapPassRec_appends ops hW hR h2 r k _ hX

theorem wbPassFirst_appends (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (r : Record) (k i : ℕ)
    (hX : ((r.wbPassFirst ops k i).items + r.items + (intervalPieces (r.passFz k)).length) * 2 ^ L ≤ X) :
    r.AppendsOK L X (r.wbPassFirst ops k i) := by
  unfold Record.wbPassFirst at hX ⊢
  by_cases h : r.passFz k = []
  · rw [if_pos h]; exact Record.AppendsOK.refl L X r
  · rw [if_neg h] at hX ⊢; exact passAuto_appends ops hW hR h2 r k i hX

theorem wbPassLast_appends (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (r : Record) (k i : ℕ)
    (hX : ((r.wbPassLast ops k i).items + r.items + (intervalPieces (r.passFz k)).length) * 2 ^ L ≤ X) :
    r.AppendsOK L X (r.wbPassLast ops k i) := by
  unfold Record.wbPassLast at hX ⊢
  by_cases h : r.passFz k = []
  · rw [if_pos h] at hX ⊢
    by_cases h' : (r.faceGet (r.diskIdx i)).1.head? = some (r.passA k)
    · rw [if_pos h']; exact Record.AppendsOK.refl L X r
    · rw [if_neg h'] at hX ⊢
      exact relistAuto_appends ops hW hR h2 r _ _ ((Nat.mul_le_mul_right _ (by omega)).trans hX)
  · rw [if_neg h] at hX ⊢; exact passAuto_appends ops hW hR h2 r k i hX

theorem flipStem_appends (r : Record) (j : ℕ) : r.AppendsOK L X (r.flipStem j) := by
  unfold Record.flipStem
  split
  · exact ⟨⟨_, rfl⟩, [], by simp [Record.flipCrossing, Record.renameKey], by simp⟩
  · exact Record.AppendsOK.refl L X r

/-! ## The forms -/

theorem relistPlain_forms_length (r : Record) (fi j : ℕ) (h : ∃ g ∈ r.forms, g.node = (r.faceGet fi).2.2) :
    (r.relistPlain fi j).forms.length + 1 ≤ r.forms.length := by
  obtain ⟨g, hg, hgn⟩ := h
  have := (List.length_filter_lt_length_iff_exists
    (p := fun fm : BVForm => decide (fm.node ≠ (r.faceGet fi).2.2)) (l := r.forms)).2 ⟨g, hg, by simp [hgn]⟩
  show (r.forms.filter fun fm => fm.node ≠ (r.faceGet fi).2.2).length + 1 ≤ _
  omega

theorem relistPlain_forms_le (r : Record) (fi j : ℕ) : (r.relistPlain fi j).forms.length ≤ r.forms.length :=
  List.length_filter_le _ _

theorem passRec_forms_le (r : Record) (k : ℕ) : (r.passRec k).forms.length ≤ r.forms.length + 1 := by
  by_cases hne : r.passFz k = []
  · rw [passRec_of_eq r k hne]; omega
  · rw [passRec_forms hne, List.length_append, List.length_singleton]
    have := List.length_filter_le (fun fm : BVForm => decide (fm.node ≠ (r.passCupFace k).2.2)) r.forms
    omega

theorem wrapPassRec_forms_le (r : Record) (k fi : ℕ) (h : ∃ g ∈ r.forms, g.node = (r.faceGet fi).2.2) :
    (r.wrapPassRec k fi ops).forms.length ≤ r.forms.length + 1 := by
  have h₁ := relistPlain_forms_length r fi (r.wrapJ fi) h
  have h₂ := passRec_forms_le (r.relistPlain fi (r.wrapJ fi)) k
  show ((r.wrapMid k fi).forms ++ [_]).length ≤ _
  simp only [List.length_append, List.length_singleton]
  show ((r.relistPlain fi (r.wrapJ fi)).passRec k).forms.length + 1 ≤ _
  omega

theorem passAuto_forms_le (r : Record) (k i : ℕ) (h : ∃ g ∈ r.forms, g.node = (r.faceGet (r.diskIdx i)).2.2) :
    (r.passAuto ops k i).forms.length ≤ r.forms.length + 1 := by
  unfold Record.passAuto
  split
  · exact passRec_forms_le r k
  · exact wrapPassRec_forms_le ops r k _ h

theorem relistAuto_forms_le (r : Record) (fi j : ℕ) (h : ∃ g ∈ r.forms, g.node = (r.faceGet fi).2.2) :
    (Record.relistAuto ops r fi j).forms.length ≤ r.forms.length := by
  unfold Record.relistAuto
  split
  · exact le_rfl
  · have h₁ := relistPlain_forms_length r fi j h
    show ((r.relistPlain fi j).forms ++ [_]).length ≤ _
    simp only [List.length_append, List.length_singleton]
    exact h₁

theorem wbPassFirst_forms_le (r : Record) (k i : ℕ) (h : ∃ g ∈ r.forms, g.node = (r.faceGet (r.diskIdx i)).2.2) :
    (r.wbPassFirst ops k i).forms.length ≤ r.forms.length + 1 := by
  unfold Record.wbPassFirst
  split
  · omega
  · exact passAuto_forms_le ops r k i h

theorem wbPassLast_forms_le (r : Record) (k i : ℕ) (h : ∃ g ∈ r.forms, g.node = (r.faceGet (r.diskIdx i)).2.2) :
    (r.wbPassLast ops k i).forms.length ≤ r.forms.length + 1 := by
  unfold Record.wbPassLast
  split
  · split
    · omega
    · have := relistAuto_forms_le ops r _ (r.wrapJ (r.diskIdx i)) h; omega
  · exact passAuto_forms_le ops r k i h

theorem flipStem_forms (r : Record) (j : ℕ) : (r.flipStem j).forms = r.forms := by
  unfold Record.flipStem
  split
  · rfl
  · rfl

/-! ## The wires of the forms -/

theorem relistPlain_formsWiresLe (r : Record) (fi j : ℕ) (h : r.FormsWiresLe Z) :
    (r.relistPlain fi j).FormsWiresLe Z := fun g hg => h g (List.mem_filter.1 hg).1

theorem wrapFix_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (s : Record) (fm : BVForm) (n p : ℕ)
    (h : s.FormsWiresLe Z) : (s.wrapFix ops fm n p).FormsWiresLe Z := by
  intro g hg
  simp only [Record.wrapFix, List.mem_append, List.mem_singleton] at hg
  rcases hg with hg | rfl
  · exact h g hg
  · have := rotateForm_wiresLe ops hWZ s fm p
    exact ⟨this.1, this.2⟩

theorem pushWords_formsWiresLe (s : Record) (more : WordProgram) (h : s.FormsWiresLe Z) :
    (s.pushWords more).FormsWiresLe Z := h

theorem relistAuto_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (r : Record) (fi j : ℕ)
    (h : r.FormsWiresLe Z) : (Record.relistAuto ops r fi j).FormsWiresLe Z := by
  unfold Record.relistAuto
  split
  · exact h
  · exact wrapFix_formsWiresLe ops hWZ _ _ _ _ (relistPlain_formsWiresLe r fi j h)

theorem wrapPassRec_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (r : Record) (k fi : ℕ)
    (h : r.FormsWiresLe Z) : (r.wrapPassRec k fi ops).FormsWiresLe Z :=
  wrapFix_formsWiresLe ops hWZ _ _ _ _ (passRec_formsWiresLe _ k (relistPlain_formsWiresLe r fi _ h))

theorem passAuto_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (r : Record) (k i : ℕ)
    (h : r.FormsWiresLe Z) : (r.passAuto ops k i).FormsWiresLe Z := by
  unfold Record.passAuto
  split
  · exact passRec_formsWiresLe r k h
  · exact wrapPassRec_formsWiresLe ops hWZ r k _ h

theorem wbPassFirst_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (r : Record) (k i : ℕ)
    (h : r.FormsWiresLe Z) : (r.wbPassFirst ops k i).FormsWiresLe Z := by
  unfold Record.wbPassFirst
  split
  · exact h
  · exact passAuto_formsWiresLe ops hWZ r k i h

theorem wbPassLast_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (r : Record) (k i : ℕ)
    (h : r.FormsWiresLe Z) : (r.wbPassLast ops k i).FormsWiresLe Z := by
  unfold Record.wbPassLast
  split
  · split
    · exact h
    · exact relistAuto_formsWiresLe ops hWZ r _ _ h
  · exact passAuto_formsWiresLe ops hWZ r k i h

/-! ## The faces -/

theorem relistPlain_faces_length (r : Record) (fi j : ℕ) : (r.relistPlain fi j).faces.length = r.faces.length := by
  simp [Record.relistPlain]

theorem passAuto_faces_length (r : Record) (k i : ℕ) : (r.passAuto ops k i).faces.length = r.faces.length := by
  unfold Record.passAuto
  split
  · exact passRec_faces_length r k
  · show ((r.relistPlain _ _).passRec k).faces.length = _
    rw [passRec_faces_length, relistPlain_faces_length]

theorem wbPassFirst_faces_length (r : Record) (k i : ℕ) :
    (r.wbPassFirst ops k i).faces.length = r.faces.length := by
  unfold Record.wbPassFirst; split
  · rfl
  · exact passAuto_faces_length ops r k i

theorem wbPassLast_faces_length (r : Record) (k i : ℕ) :
    (r.wbPassLast ops k i).faces.length = r.faces.length := by
  unfold Record.wbPassLast; split
  · split
    · rfl
    · unfold Record.relistAuto; split
      · simp [Record.relistKeep]
      · show (r.relistPlain _ _).faces.length = _
        exact relistPlain_faces_length r _ _
  · exact passAuto_faces_length ops r k i

theorem flipStem_faces_length (r : Record) (j : ℕ) : (r.flipStem j).faces.length = r.faces.length := by
  unfold Record.flipStem; split
  · simp [Record.flipCrossing, Record.renameKey]
  · rfl

/-! ## The trees -/

theorem keyBound_eq_freshKey (r : Record) : r.keyBound = r.freshKey := rfl

theorem relistPlain_allItems (r : Record) (fi j : ℕ) : ∀ it ∈ (r.relistPlain fi j).allItems, it ∈ r.allItems := by
  intro it hit
  obtain ⟨f, hf, hl⟩ := List.mem_flatMap.1 hit
  simp only [Record.relistPlain] at hf
  rcases List.mem_or_eq_of_mem_set hf with hf | rfl
  · exact List.mem_flatMap.2 ⟨f, hf, hl⟩
  · by_cases hfi : fi < r.faces.length
    · refine List.mem_flatMap.2 ⟨r.faceGet fi, faceGet_mem hfi, ?_⟩
      simp only [Record.relistFace] at hl
      obtain ⟨l, hl', hit'⟩ := List.mem_flatten.1 hl
      exact List.mem_flatten.2 ⟨l, (List.mem_rotate).1 hl', hit'⟩
    · have : r.faceGet fi = ([], [], 0) := by unfold Record.faceGet; rw [List.getD_eq_default _ _ (by omega)]
      simp [Record.relistFace, this] at hl

theorem passRec_trees' {P : ℕ} (r : Record) (k : ℕ) (hP : ∀ t ∈ r.rtrees, t.Payload P)
    (hn : ∀ i, r.graph.cornerNames.getD i 0 ≤ P) (hk : ∀ it ∈ r.allItems, it.key ≤ P) :
    ∀ t ∈ (r.passRec k).rtrees, t.Payload (2 * P + 1 + (r.passRec k).program.length) := by
  have hb : r.keyBound ≤ P + 1 := by rw [keyBound_eq_freshKey]; exact freshKey_le hP hk
  intro t ht
  exact (passRec_trees r k hP hn t ht).mono (by omega)

theorem passAuto_trees {P : ℕ} (r : Record) (k i : ℕ) (hP : ∀ t ∈ r.rtrees, t.Payload P)
    (hn : ∀ i, r.graph.cornerNames.getD i 0 ≤ P) (hk : ∀ it ∈ r.allItems, it.key ≤ P) :
    ∀ t ∈ (r.passAuto ops k i).rtrees, t.Payload (2 * P + 1 + (r.passAuto ops k i).program.length) := by
  unfold Record.passAuto
  split
  · exact passRec_trees' r k hP hn hk
  · intro t ht
    have ht' : t ∈ ((r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).passRec k).rtrees := ht
    have := passRec_trees' (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))) k hP hn
      (fun it h => hk it (relistPlain_allItems r _ _ it h)) t ht'
    refine this.mono ?_
    have e : (r.wrapPassRec k (r.diskIdx i) ops).program = (r.wrapMid k (r.diskIdx i)).program ++
        ((r.wrapFd k (r.diskIdx i)).1.drop (r.wrapMid k (r.diskIdx i)).program.length) := rfl
    have : (r.wrapMid k (r.diskIdx i)).program.length ≤ (r.wrapPassRec k (r.diskIdx i) ops).program.length := by
      rw [e, List.length_append]; omega
    unfold Record.wrapMid at this
    omega

theorem passAuto_treesCode (r : Record) (k i : ℕ) (hnd : (r.stretches.map Prod.fst).Nodup) :
    treesCode (r.passAuto ops k i).trees ≤ 3 * treesCode r.trees := by
  unfold Record.passAuto
  split
  · exact passRec_treesCode r k hnd
  · exact passRec_treesCode (r.relistPlain _ _) k hnd

theorem wbPassFirst_trees {P : ℕ} (r : Record) (k i : ℕ) (hP : ∀ t ∈ r.rtrees, t.Payload P)
    (hn : ∀ i, r.graph.cornerNames.getD i 0 ≤ P) (hk : ∀ it ∈ r.allItems, it.key ≤ P) :
    ∀ t ∈ (r.wbPassFirst ops k i).rtrees, t.Payload (2 * P + 1 + (r.wbPassFirst ops k i).program.length) := by
  unfold Record.wbPassFirst
  split
  · intro t ht; exact (hP t ht).mono (by omega)
  · exact passAuto_trees ops r k i hP hn hk

theorem wbPassLast_trees {P : ℕ} (r : Record) (k i : ℕ) (hP : ∀ t ∈ r.rtrees, t.Payload P)
    (hn : ∀ i, r.graph.cornerNames.getD i 0 ≤ P) (hk : ∀ it ∈ r.allItems, it.key ≤ P) :
    ∀ t ∈ (r.wbPassLast ops k i).rtrees, t.Payload (2 * P + 1 + (r.wbPassLast ops k i).program.length) := by
  unfold Record.wbPassLast
  split
  · split
    · intro t ht; exact (hP t ht).mono (by omega)
    · intro t ht
      have ht' : t ∈ r.rtrees := by
        unfold Record.relistAuto at ht; split at ht
        · exact ht
        · exact ht
      exact (hP t ht').mono (by omega)
  · exact passAuto_trees ops r k i hP hn hk

theorem wbPassFirst_treesCode (r : Record) (k i : ℕ) (hnd : (r.stretches.map Prod.fst).Nodup) :
    treesCode (r.wbPassFirst ops k i).trees ≤ 3 * treesCode r.trees := by
  unfold Record.wbPassFirst; split
  · omega
  · exact passAuto_treesCode ops r k i hnd

theorem wbPassLast_treesCode (r : Record) (k i : ℕ) (hnd : (r.stretches.map Prod.fst).Nodup) :
    treesCode (r.wbPassLast ops k i).trees ≤ 3 * treesCode r.trees := by
  unfold Record.wbPassLast; split
  · split
    · omega
    · unfold Record.relistAuto; split
      · show treesCode r.trees ≤ _; omega
      · show treesCode r.trees ≤ _; omega
  · exact passAuto_treesCode ops r k i hnd

mutual
theorem RTree.payload_flipKey {P : ℕ} (κ p' : ℕ) (hp : p' ≤ P) :
    ∀ t : RTree, t.Payload P → (t.flipKey κ p').Payload P
  | .equality cs, h => RForest.payload_flipKey κ p' hp cs h
  | .crossing key p inv c, h => by
      simp only [RTree.flipKey]
      split
      · exact ⟨h.1, hp, RTree.payload_flipKey κ p' hp c h.2.2⟩
      · exact ⟨h.1, h.2.1, RTree.payload_flipKey κ p' hp c h.2.2⟩
  | .readout _ _ _ _, h => h
  | .corner _, h => h

theorem RForest.payload_flipKey {P : ℕ} (κ p' : ℕ) (hp : p' ≤ P) :
    ∀ cs : RForest, cs.Payload P → (cs.flipKey κ p').Payload P
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.payload_flipKey κ p' hp t h.1, RForest.payload_flipKey κ p' hp rest h.2⟩
end

mutual
theorem RTree.code_flipKey (κ p' : ℕ) : ∀ t : RTree, (t.flipKey κ p').code.length = t.code.length
  | .equality cs => by
      have := RForest.code_flipKey κ p' cs
      have hl := RForest.length_flipKey κ p' cs
      simp only [RTree.flipKey, RTree.code, List.length_cons, this, hl]
  | .crossing _ _ _ c => by
      simp only [RTree.flipKey]
      split <;> simp only [RTree.code, List.length_cons, RTree.code_flipKey κ p' c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.code_flipKey (κ p' : ℕ) : ∀ cs : RForest, (cs.flipKey κ p').code.length = cs.code.length
  | .nil => rfl
  | .cons t rest => by
      simp only [RForest.flipKey, RForest.code, List.length_append, RTree.code_flipKey κ p' t,
        RForest.code_flipKey κ p' rest]

theorem RForest.length_flipKey (κ p' : ℕ) : ∀ cs : RForest, (cs.flipKey κ p').length = cs.length
  | .nil => rfl
  | .cons _ rest => by simp [RForest.flipKey, RForest.length, RForest.length_flipKey κ p' rest]
end

theorem flipStem_trees {P : ℕ} (r : Record) (j : ℕ) (hP : ∀ t ∈ r.rtrees, t.Payload P) :
    ∀ t ∈ (r.flipStem j).rtrees, t.Payload (P + (r.flipStem j).program.length) := by
  unfold Record.flipStem
  split
  · next x _ =>
    have hp : r.program.length ≤ P + (r.flipCrossing x.1 x.2).program.length := by
      simp [Record.flipCrossing, Record.renameKey]; omega
    intro t ht
    simp only [Record.flipCrossing, Record.renameKey, Record.rtrees, List.map_map, List.mem_append,
      List.mem_map, List.mem_flatMap, Function.comp_apply] at ht
    rcases ht with ⟨v, hv, rfl⟩ | ⟨s', ⟨s, hs, rfl⟩, hu⟩
    · exact RTree.payload_flipKey _ _ hp _
        ((hP _ (List.mem_append_left _ (List.mem_map_of_mem hv))).mono (by omega))
    · simp only [List.mem_map] at hu
      obtain ⟨w, ⟨w₀, hw₀, rfl⟩, rfl⟩ := hu
      exact RTree.payload_flipKey _ _ hp _
        ((hP _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, List.mem_map_of_mem hw₀⟩))).mono (by omega))
  · intro t ht; exact (hP t ht).mono (by omega)

theorem flipStem_treesCode (r : Record) (j : ℕ) : treesCode (r.flipStem j).trees = treesCode r.trees := by
  unfold Record.flipStem
  split
  · simp only [treesCode, Record.trees, Record.flipCrossing, Record.renameKey, List.map_map, List.map_append,
      List.sum_append]
    congr 1
    · simp [Function.comp_def, RTree.code_flipKey]
    · rw [sum_flatMap_eq, sum_flatMap_eq, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp [Function.comp_def, RTree.code_flipKey]
  · rfl

end SymPlGH.Paper.Section14Record
