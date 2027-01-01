module

public import SymPlGH.Paper.Section14RecordMoveM2RunCuts

/-!
# The closing of the cups against the old interval (Lemma 14.8 on records, proof of Lemma 14.23)

When the tree of `x` is a leg that ends nowhere and the moved interval has a piece, write `Y` for the string of its
pieces. The view of the face of `ra` reads the items `A`, then the old interval `M`, which spells `Y`, then `B₁`,
with `m2Pos` letters in `A`. The content of that face after the cups has the target items of `A`, the pieces
forwards, their duals in reverse order, then those of `M` and of `B₁` (`m2Core_cupLegs`). So after the letters of
`A Y` it is cut before `Y^∨ Y`, at an item boundary: the cut of the closing (`m2_dead_close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem itemsWord_fwdItems_eq (ws : WordProgram) (ps : List ℕ) :
    itemsWord ws (fwdItems ps) = ps.flatMap ws.word := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [fwdItems, List.map_cons, itemsWord, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

theorem itemsWord_dualRevItems_eq (ws : WordProgram) (ps : List ℕ) :
    itemsWord ws (dualRevItems ps) = WordNode.dualWord (ps.flatMap ws.word) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [dualRevItems, List.reverse_cons, List.map_append, itemsWord_append_m2c] at ih ⊢
    rw [ih, List.flatMap_cons, dualWord_append_m2c]
    simp [itemsWord, Item.word]

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- The node written for the pieces reads the string of the pieces, on the program after the normal form. -/
theorem m2Nf_word_pieces (hI : RunInvCore K r) (hps : intervalPieces (r.m2Fz d) ≠ []) :
    (r.m2Nf d).2.1.1.word (r.m2Wy d).2 = piecesWord r.program (intervalPieces (r.m2Fz d)) := by
  have hwy : r.m2Wy d = writePieces r.program (intervalPieces (r.m2Fz d)) := by
    unfold Record.m2Wy m2Write; rw [if_neg hps]
  obtain ⟨-, -, hlt, hw, -⟩ := writePieces_spec hI.backward _ hps (m2Pieces_below hI)
  obtain ⟨m₂, h₂⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d))
    ((r.m2Wy d).1, 2 * r.keyBound + 1)
  unfold Record.m2Nf
  rw [h₂, WordProgram.word_append _ _ (by rw [hwy]; exact hlt), hwy, hw]

/-- **The target items of the content of the face of `ra` after the cups**: those of the old content cut at
`m2Pos`, with the pieces forwards and their duals in reverse order inserted at the cut. -/
theorem m2Core_cupLegs (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1) (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)
    (hcut : ∀ tgt, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems r.program (r.m2Pos d) tgt = some s)
    (hne : ∀ p < r'.program.length, r'.program.word p ≠ []) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) {L₁ L₂ : List Item}
    (hlc : r.exprLegs K f.2.2 = some ([], L₁ ++ L₂))
    (hsplit : splitItems r.program (r.m2Pos d) (L₁ ++ L₂) = some (L₁, L₂)) :
    r'.exprLegs K (r.m2CupTop d) = some ([], L₁ ++ fwdItems (r.m2Pn d) ++ dualRevItems (r.m2Pn d) ++ L₂) := by
  have hcf := m2CupFace_eq hI hf hra
  have hE := m2Core_extends h
  have hc := lt_of_exprLegs_some hlc
  have hel : r'.exprLegs K f.2.2 = r.exprLegs K f.2.2 :=
    exprLegs_extend hK hE hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hc
  unfold Record.m2CupTop
  rw [hcf]
  by_cases hpn : r.m2Pn d = []
  · rw [hpn]
    simp only [cupChainTop, ↓reduceIte, fwdItems, dualRevItems, List.map_nil, List.reverse_nil,
      List.append_nil, hel, hlc]
  · obtain ⟨srcm, tgt, s, hl₁, -, hs, hch⟩ := m2_chains_typed hI h hface hform hcut hK hne
    rw [hcf, hlc] at hl₁
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hl₁
    rw [← hl₁, hsplit, Option.some.injEq] at hs
    have hk : (r.m2Pn d).length - 1 < (r.m2Pn d).length := by
      have := List.length_pos_iff.mpr hpn; omega
    have h₁ := (hch _ hk).1.1
    have htop : cupChainTop (r.m2Pn d) f.2.2 r.exprs.length = r.exprs.length + ((r.m2Pn d).length - 1) := by
      have := List.length_pos_iff.mpr hpn
      simp only [cupChainTop, hpn, ↓reduceIte]; omega
    rw [htop, h₁, m2ChainTgt, ← hs, Nat.sub_add_cancel (List.length_pos_iff.mpr hpn), List.take_length]

/-- **The items of the content of the face of `ra` after the cups**, when the tree of `x` is a leg that ends
nowhere and the moved interval has a piece, and the view of that face reads items `A` with `m2Pos` letters, then the
old interval `M` spelling the string of the pieces, then `B₁`: the target items of `A`, the pieces forwards, their
duals in reverse order, those of `M` and of `B₁`; cut after `m2CloseAt` letters, and then before `Y^∨ Y`. -/
theorem m2_dead_items (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    (hC₂ : RunInvCore K r') (hdead : r.m2Dead d = true) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hra : r.m2Ra d ∈ f.1) (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)
    (hcut : ∀ tgt, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems r.program (r.m2Pos d) tgt = some s)
    {its : List (List Item)} (hl : r.exprLegs K f.2.2 = some ([], its.flatten)) {A M B₁ : List RItem}
    (hF : List.Forall₂ (fun (it : RItem) l => (itemsWord r.program l).length = (r.program.word it.node).length)
      (A ++ M ++ B₁) its) (hw : (nodeValue K r f.2.2).tgt = (A ++ M ++ B₁).flatMap r.itemWord)
    (hAl : itemLetters r.program A = r.m2Pos d)
    (hMw : M.flatMap r.itemWord = piecesWord r.program (intervalPieces (r.m2Fz d))) :
    ∃ itsA itsM itsB : List (List Item),
      List.Forall₂ (fun (it : RItem) l => (itemsWord r.program l).length = (r.program.word it.node).length) A itsA ∧
      List.Forall₂ (fun (it : RItem) l => (itemsWord r.program l).length = (r.program.word it.node).length) B₁ itsB ∧
      r'.exprLegs K (r.m2CupTop d) = some ([], itsA.flatten ++ fwdItems (r.m2Pn d) ++ dualRevItems (r.m2Pn d) ++
        (itsM.flatten ++ itsB.flatten)) ∧
      splitItems r'.program (r.m2CloseAt d) (itsA.flatten ++ fwdItems (r.m2Pn d) ++ dualRevItems (r.m2Pn d) ++
        (itsM.flatten ++ itsB.flatten)) =
        some (itsA.flatten ++ fwdItems (r.m2Pn d), dualRevItems (r.m2Pn d) ++ (itsM.flatten ++ itsB.flatten)) ∧
      splitItems r'.program (2 * (r'.program.word (r.m2Wy d).2).length)
        (dualRevItems (r.m2Pn d) ++ (itsM.flatten ++ itsB.flatten)) =
        some (dualRevItems (r.m2Pn d) ++ itsM.flatten, itsB.flatten) ∧
      itemsWord r'.program (dualRevItems (r.m2Pn d) ++ itsM.flatten) =
        WordNode.dualWord (r'.program.word (r.m2Wy d).2) ++ r'.program.word (r.m2Wy d).2 ∧
      itemsWord r.program itsA.flatten = A.flatMap r.itemWord ∧
      itemsWord r.program itsB.flatten = B₁.flatMap r.itemWord ∧
      (r.m2Pn d).flatMap r'.program.word = r'.program.word (r.m2Wy d).2 ∧
      ∀ x ∈ itsA.flatten ++ (itsM.flatten ++ itsB.flatten), x.InProgram r.program := by
  have hps : intervalPieces (r.m2Fz d) ≠ [] := by
    intro e
    simp only [Record.m2Dead, Bool.and_eq_true, decide_eq_true_eq] at hdead
    exact hdead.2 (by simp [Record.m2Pn, e, pieceNodes])
  obtain ⟨itsAM, itsB, rfl, hFAM, hFB⟩ := forall₂_split_m2c (A ++ M) B₁ hF
  obtain ⟨itsA, itsM, rfl, hFA, hFM⟩ := forall₂_split_m2c A M hFAM
  have hne0 := items_word_ne hI hl
  have hfl : (itsA ++ itsM ++ itsB).flatten = itsA.flatten ++ (itsM.flatten ++ itsB.flatten) := by simp
  rw [hfl] at hl hne0
  have hsplit : splitItems r.program (r.m2Pos d) (itsA.flatten ++ (itsM.flatten ++ itsB.flatten)) =
      some (itsA.flatten, itsM.flatten ++ itsB.flatten) := by
    rw [← hAl, ← itemsWord_length_of_forall₂ _ hFA]
    exact splitItems_of_append _ _ _ fun x hx => hne0 x (List.mem_append_left _ hx)
  have hTop := m2Core_cupLegs hK hI h ⟨f, hf, hra⟩ hform hcut hC₂.wordsNonempty hf hra hl hsplit
  have hneT := items_word_ne hC₂ hTop
  -- the words of the old items
  obtain ⟨more, hm⟩ := (m2Core_extends h).program
  have hon : ∀ x ∈ itsA.flatten ++ (itsM.flatten ++ itsB.flatten), x.InProgram r.program :=
    fun x hx => itemsOn_of_wellTyped hI.typed _ _ hl x (by simpa using hx)
  have hkeep : ∀ l : List Item, (∀ x ∈ l, x ∈ itsA.flatten ++ (itsM.flatten ++ itsB.flatten)) →
      itemsWord r'.program l = itemsWord r.program l := fun l hl' => by
    rw [hm]; exact itemsWord_append_prog _ _ _ fun x hx => hon x (hl' x hx)
  have hlenw : ∀ l : List RItem, (l.flatMap r.itemWord).length = itemLetters r.program l := fun l => by
    simp [List.length_flatMap, itemLetters, length_itemWord_m2r]
  have hMword : itemsWord r.program itsM.flatten = M.flatMap r.itemWord := by
    obtain ⟨src', tgt', he, -, ht, -⟩ := hI.typed f.2.2 (lt_of_exprLegs_some hl)
    rw [hl] at he
    cases he
    rw [hw] at ht
    simp only [itemsWord_append_m2c, List.flatMap_append, List.append_assoc] at ht
    obtain ⟨-, ht₂⟩ := List.append_inj ht (by rw [itemsWord_length_of_forall₂ _ hFA, hlenw])
    exact (List.append_inj ht₂ (by rw [itemsWord_length_of_forall₂ _ hFM, hlenw])).1
  have hABword : itemsWord r.program itsA.flatten = A.flatMap r.itemWord ∧
      itemsWord r.program itsB.flatten = B₁.flatMap r.itemWord := by
    obtain ⟨src', tgt', he, -, ht, -⟩ := hI.typed f.2.2 (lt_of_exprLegs_some hl)
    rw [hl] at he
    cases he
    rw [hw] at ht
    simp only [itemsWord_append_m2c, List.flatMap_append, List.append_assoc] at ht
    obtain ⟨ht₁, ht₂⟩ := List.append_inj ht (by rw [itemsWord_length_of_forall₂ _ hFA, hlenw])
    exact ⟨ht₁, (List.append_inj ht₂ (by rw [itemsWord_length_of_forall₂ _ hFM, hlenw])).2⟩
  have hY : r'.program.word (r.m2Wy d).2 = piecesWord r.program (intervalPieces (r.m2Fz d)) := by
    rw [m2Core_program_eq h]; exact m2Nf_word_pieces hI hps
  have hU : (r.m2Pn d).flatMap r'.program.word = piecesWord r.program (intervalPieces (r.m2Fz d)) :=
    m2Pn_word hI h
  have hM' : itemsWord r'.program itsM.flatten = r'.program.word (r.m2Wy d).2 := by
    rw [hkeep _ fun x hx => by simp [hx], hMword, hMw, hY]
  have hA' : (itemsWord r'.program itsA.flatten).length = r.m2Pos d := by
    rw [hkeep _ fun x hx => List.mem_append_left _ hx, itemsWord_length_of_forall₂ _ hFA, hAl]
  refine ⟨itsA, itsM, itsB, hFA, hFB, hTop, ?_, ?_, ?_, hABword.1, hABword.2, by rw [hU, hY], hon⟩
  · have hlen : (itemsWord r'.program (itsA.flatten ++ fwdItems (r.m2Pn d))).length = r.m2CloseAt d := by
      rw [itemsWord_append_m2c, List.length_append, hA', itemsWord_fwdItems_eq, hU, ← hY]
      unfold Record.m2CloseAt
      rw [← m2Core_program_eq h]
    have e : itsA.flatten ++ fwdItems (r.m2Pn d) ++ dualRevItems (r.m2Pn d) ++ (itsM.flatten ++ itsB.flatten) =
        (itsA.flatten ++ fwdItems (r.m2Pn d)) ++ (dualRevItems (r.m2Pn d) ++ (itsM.flatten ++ itsB.flatten)) := by
      simp only [List.append_assoc]
    rw [← hlen, e]
    exact splitItems_of_append _ _ _ fun x hx => hneT x (by rw [e]; exact List.mem_append_left _ hx)
  · have hlen : (itemsWord r'.program (dualRevItems (r.m2Pn d) ++ itsM.flatten)).length =
        2 * (r'.program.word (r.m2Wy d).2).length := by
      rw [itemsWord_append_m2c, List.length_append, itemsWord_dualRevItems_eq, length_dualWord_m2d, hU, ← hY, hM']
      omega
    rw [← hlen, ← List.append_assoc]
    exact splitItems_of_append _ _ _ fun x hx => hneT x (by
      simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx])
  · rw [itemsWord_append_m2c, itemsWord_dualRevItems_eq, hU, ← hY, hM']


/-- **The cut of the closing**: when the tree of `x` is a leg that ends nowhere and the moved interval has a piece,
and the view of the face of `ra` reads items with `m2Pos` letters, then the old interval spelling the string of the
pieces, the content of that face after the cups is cut after `m2CloseAt` letters before items spelling `Y^∨ Y`. -/
theorem m2_dead_close (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    (hC₂ : RunInvCore K r') (hdead : r.m2Dead d = true) (view : List ℕ × List (List RItem) × ℕ → List RItem)
    (hV : ∀ f ∈ r.faces, ∃ its : List (List Item), r.exprLegs K f.2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) l => (itemsWord r.program l).length = (r.program.word it.node).length)
        (view f) its ∧ (nodeValue K r f.2.2).tgt = (view f).flatMap r.itemWord)
    (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1) (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)
    (hcut : ∀ tgt, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems r.program (r.m2Pos d) tgt = some s)
    (hDc : ∀ f ∈ r.faces, r.m2Ra d ∈ f.1 → ∃ A M B₁, view f = A ++ M ++ B₁ ∧
      itemLetters r.program A = r.m2Pos d ∧ M.flatMap r.itemWord = piecesWord r.program (intervalPieces (r.m2Fz d))) :
    ∀ T, r'.exprLegs K (r.m2CupTop d) = some ([], T) → ∃ c e,
      splitItems r'.program (r.m2CloseAt d) T = some c ∧
      splitItems r'.program (2 * (r'.program.word (r.m2Wy d).2).length) c.2 = some e ∧
      itemsWord r'.program e.1 = WordNode.dualWord (r'.program.word (r.m2Wy d).2) ++ r'.program.word (r.m2Wy d).2 := by
  intro T hT
  obtain ⟨f, hf, hra⟩ := hface
  obtain ⟨A, M, B₁, hv, hAl, hMw⟩ := hDc f hf hra
  obtain ⟨its, hl, hF, hw⟩ := hV f hf
  rw [hv] at hF hw
  obtain ⟨itsA, itsM, itsB, -, -, hTop, h₁, h₂, h₃, -⟩ :=
    m2_dead_items hK hI h hC₂ hdead hf hra hform hcut hl hF hw hAl hMw
  rw [hTop] at hT
  cases hT
  exact ⟨_, _, h₁, h₂, h₃⟩

end SymPlGH.Paper.Section14Record
