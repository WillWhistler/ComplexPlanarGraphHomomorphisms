module

public import SymPlGH.Paper.Section14RecordMoveM2InvContentCup
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupMatch

/-!
# The items of the contents after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The target items of a content are cut, item by item of its reading, into lists of the lengths of the strings of the
items (`Record.ContentItems`). When every item of a new reading has the legs of a run of consecutive blocks of legs,
and every block has as many legs as letters of a list of target items, the target items are cut along the new reading
as well (`items_regroup`).

After the contraction every face not holding `ra` reads its old legs in runs of the legs of its old items, and keeps
its content; the face of `ra` reads in runs the legs of the old items before the cut, those of the moved interval,
the strip legs reversed, and the legs of the old items after the cut, and its content has the target items of the old
content with the nodes of the pieces and their duals in reverse order inserted at the cut (`m2_chains_typed`). The
items of the moved interval stand at the nodes of its pieces (`RTree.ritems_node`), so the contents after the move
have their items (`m2_contentItems_of_coarse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Regrouping -/

theorem regroup_pairs {α β : Type} : ∀ (Ls : List (List α)) (X : List (α × β)), Ls.flatten = X.map Prod.fst →
    ∃ Ms : List (List (α × β)), Ms.flatten = X ∧ List.Forall₂ (fun L M => M.map Prod.fst = L) Ls Ms
  | [], X, h => ⟨[], by simpa using (List.map_eq_nil_iff.mp h.symm).symm, .nil⟩
  | L :: Ls, X, h => by
    simp only [List.flatten_cons] at h
    have h₁ : (X.take L.length).map Prod.fst = L := by
      rw [List.map_take, ← h, List.take_left]
    have h₂ : Ls.flatten = (X.drop L.length).map Prod.fst := by
      rw [List.map_drop, ← h, List.drop_left]
    obtain ⟨Ms, e, hM⟩ := regroup_pairs Ls _ h₂
    exact ⟨X.take L.length :: Ms, by rw [List.flatten_cons, e, List.take_append_drop], .cons h₁ hM⟩

theorem forall₂_split_m2c {α β : Type} {R : α → β → Prop} :
    ∀ (l₁ l₂ : List α) {A : List β}, List.Forall₂ R (l₁ ++ l₂) A →
      ∃ A₁ A₂, A = A₁ ++ A₂ ∧ List.Forall₂ R l₁ A₁ ∧ List.Forall₂ R l₂ A₂
  | [], _, A, h => ⟨[], A, rfl, .nil, h⟩
  | _ :: l₁, l₂, _, .cons hab h => by
    obtain ⟨A₁, A₂, rfl, h₁, h₂⟩ := forall₂_split_m2c l₁ l₂ h
    exact ⟨_ :: A₁, A₂, rfl, .cons hab h₁, h₂⟩

theorem itemsWord_append_m2c (ws : WordProgram) (l₁ l₂ : List Item) :
    itemsWord ws (l₁ ++ l₂) = itemsWord ws l₁ ++ itemsWord ws l₂ := by simp [itemsWord]

theorem length_itemsWord_flatten (ws : WordProgram) : ∀ M : List (List ℕ × List Item),
    (itemsWord ws (M.map Prod.snd).flatten).length = (M.map fun x => (itemsWord ws x.2).length).sum
  | [] => rfl
  | x :: M => by
    simp only [List.map_cons, List.flatten_cons, itemsWord_append_m2c, List.length_append, List.sum_cons,
      length_itemsWord_flatten ws M]

theorem length_flatten_fst : ∀ M : List (List ℕ × List Item),
    ((M.map Prod.fst).flatten).length = (M.map fun x => x.1.length).sum
  | [] => rfl
  | x :: M => by simp [length_flatten_fst M]

theorem regroup_lengths (ws : WordProgram) (len : RItem → ℕ) (X : List (List ℕ × List Item))
    (hX : ∀ x ∈ X, x.1.length = (itemsWord ws x.2).length) :
    ∀ (R : List RItem) (Ls : List (List (List ℕ))) (Ms : List (List (List ℕ × List Item))),
      List.Forall₂ (fun it L => len it = L.flatten.length) R Ls →
      List.Forall₂ (fun L M => M.map Prod.fst = L) Ls Ms → (∀ M ∈ Ms, ∀ x ∈ M, x ∈ X) →
      List.Forall₂ (fun it l => (itemsWord ws l).length = len it) R (Ms.map fun M => (M.map Prod.snd).flatten)
  | [], [], [], .nil, .nil, _ => .nil
  | it :: R, L :: Ls, M :: Ms, .cons h₁ h₂, .cons h₃ h₄, hm => by
    refine .cons ?_ (regroup_lengths ws len X hX R Ls Ms h₂ h₄ fun M' hM' => hm M' (List.mem_cons_of_mem _ hM'))
    rw [h₁, ← h₃, length_itemsWord_flatten, length_flatten_fst]
    congr 1
    exact List.map_congr_left fun x hx => (hX x (hm M List.mem_cons_self x hx)).symm

/-- **Target items cut along a coarser reading**: blocks of legs `as`, each with as many legs as letters of the
target items `bs` beside it, grouped in runs `Ls` with the legs of the items of a reading `R`. -/
theorem items_regroup (ws : WordProgram) (len : RItem → ℕ) (as : List (List ℕ)) (bs : List (List Item))
    (hab : as.map List.length = bs.map fun l => (itemsWord ws l).length) {R : List RItem}
    {Ls : List (List (List ℕ))} (hL : Ls.flatten = as)
    (hR : List.Forall₂ (fun it L => len it = L.flatten.length) R Ls) :
    ∃ its : List (List Item), its.flatten = bs.flatten ∧
      List.Forall₂ (fun it l => (itemsWord ws l).length = len it) R its := by
  have hlen : as.length = bs.length := by
    have := congrArg List.length hab; simpa using this
  set X := as.zip bs
  have hfst : X.map Prod.fst = as := List.map_fst_zip (by omega)
  have hsnd : X.map Prod.snd = bs := List.map_snd_zip (by omega)
  have hX : ∀ x ∈ X, x.1.length = (itemsWord ws x.2).length := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [X, List.getElem_zip]
    have hk' : k < as.length := by simp [X] at hk; omega
    have := congrArg (fun l => l[k]?) hab
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem (by omega : k < bs.length),
      Option.map_some, Option.some.injEq] at this
    exact this
  obtain ⟨Ms, e, hM⟩ := regroup_pairs Ls X (by rw [hL, hfst])
  refine ⟨Ms.map fun M => (M.map Prod.snd).flatten, ?_, regroup_lengths ws len X hX R Ls Ms hR hM
    fun M hM' x hx => by rw [← e]; exact List.mem_flatten.mpr ⟨M, hM', hx⟩⟩
  rw [← hsnd, ← e, List.map_flatten, List.flatten_flatten, List.map_map]
  rfl

/-- The letters of the target items cut along a reading are the letters of the reading. -/
theorem itemsWord_length_of_forall₂ (ws : WordProgram) : ∀ {A : List RItem} {its : List (List Item)},
    List.Forall₂ (fun (it : RItem) l => (itemsWord ws l).length = (ws.word it.node).length) A its →
    (itemsWord ws its.flatten).length = itemLetters ws A
  | [], [], .nil => rfl
  | it :: A, l :: its, .cons h₁ h₂ => by
    rw [List.flatten_cons, itemsWord_append_m2c, List.length_append, h₁, itemsWord_length_of_forall₂ ws h₂]
    simp [itemLetters]

theorem length_legs_m2c (ws : WordProgram) (nm : Naming) (it : RItem) :
    (it.legs ws nm).length = (ws.word it.node).length := by
  simp [RItem.legs, length_names]

/-! ## The nodes of the items of a tree -/

mutual
/-- **The items of a tree stand at the nodes of its pieces**, in order. -/
theorem RTree.ritems_node : ∀ t : RTree, t.ritems.map RItem.node = t.pieces.map Prod.fst
  | .equality cs => RForest.ritems_node cs
  | .crossing _ p _ c => by
    simp [RTree.ritems, RTree.pieces, RTree.ritems_node c]
  | .readout _ _ p _ => by simp [RTree.ritems, RTree.pieces]
  | .corner _ => by simp [RTree.ritems, RTree.pieces]

theorem RForest.ritems_node : ∀ cs : RForest, cs.ritems.map RItem.node = cs.pieces.map Prod.fst
  | .nil => by simp [RForest.ritems, RForest.pieces]
  | .cons t rest => by
    simp [RForest.ritems, RForest.pieces, RTree.ritems_node t, RForest.ritems_node rest]
end

theorem intervalItems_node (fs : List (Bool × RTree)) :
    (intervalItems fs).map RItem.node = (intervalPieces fs).map Prod.fst := by
  simp only [intervalItems, intervalPieces, List.map_flatMap]
  exact List.flatMap_congr fun f _ => RTree.ritems_node f.2

/-! ## The contents after the contraction -/

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **The letters of the items of the moved interval** are those of the nodes of the pieces after the move. -/
theorem m2_moved_lengths (hI : RunInvCore K r) (h : m2Core r d = some r') :
    (intervalItems (r.m2Fz d)).map (fun it => (r'.program.word it.node).length) =
      (r.m2Pn d).map fun p => (r'.program.word p).length := by
  have hb := m2Pieces_below (d := d) hI
  obtain ⟨more, hm⟩ := (m2Core_extends h).program
  have hpn : r.m2Pn d = pieceNodes r.program (intervalPieces (r.m2Fz d)) := rfl
  have hlhs : (intervalItems (r.m2Fz d)).map (fun it => (r'.program.word it.node).length) =
      (intervalPieces (r.m2Fz d)).map fun x => (pieceWord r.program x).length := by
    have e := congrArg (List.map fun p => (r'.program.word p).length) (intervalItems_node (r.m2Fz d))
    simp only [List.map_map] at e
    rw [show (fun it : RItem => (r'.program.word it.node).length) =
      (fun p => (r'.program.word p).length) ∘ RItem.node from rfl, e]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply, pieceWord, length_crossWord, hm]
    rw [WordProgram.word_append _ _ (hb x hx)]
  rw [hlhs]
  -- the nodes of the pieces read the strings of the pieces
  by_cases hps : intervalPieces (r.m2Fz d) = []
  · rw [hpn, hps]; rfl
  have hw := pieceNodes_word hI.backward (intervalPieces (r.m2Fz d)) hb
  have hwy : r.m2Wy d = writePieces r.program (intervalPieces (r.m2Fz d)) := by
    unfold Record.m2Wy m2Write; simp [hps]
  obtain ⟨more', hm'⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d))
    ((r.m2Wy d).1, 2 * r.keyBound + 1)
  have hprog : r'.program = (r.m2Wy d).1 ++ more' := by rw [m2Core_program_eq h]; exact hm'
  rw [hwy] at hprog
  have key : ∀ (ns : List ℕ) (ps : List (ℕ × Bool)), ns.length = ps.length →
      (∀ y ∈ ns.zip ps, y.1 < (writePieces r.program (intervalPieces (r.m2Fz d))).1.length ∧
        (writePieces r.program (intervalPieces (r.m2Fz d))).1.word y.1 = pieceWord r.program y.2) →
      ps.map (fun x => (pieceWord r.program x).length) = ns.map fun p => (r'.program.word p).length := by
    intro ns
    induction ns with
    | nil => intro ps hl _; cases ps with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons n ns ih =>
      intro ps hl hy
      cases ps with
      | nil => simp at hl
      | cons x ps =>
        simp only [List.map_cons]
        have h₀ := hy (n, x) List.mem_cons_self
        rw [hprog, WordProgram.word_append _ _ h₀.1, h₀.2, ← hprog,
          ih ps (by simpa using hl) fun y hy' => hy y (List.mem_cons_of_mem _ hy')]
  rw [hpn]
  exact key _ _ (length_pieceNodes _ _) hw

theorem fwdItems_eq_flatten (ps : List ℕ) : fwdItems ps = (ps.map fun p => [Item.node p false]).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, List.flatten_cons, ← ih]; rfl

theorem length_itemsWord_dualRevItems_m2c (ws : WordProgram) (ps : List ℕ) :
    (itemsWord ws (dualRevItems ps)).length = nodesLetters ws ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [dualRevItems, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      itemsWord_append_m2c, List.length_append] at ih ⊢
    rw [ih]
    simp [itemsWord, Item.word, nodesLetters, WordNode.dualWord, Nat.add_comm]

/-- **The items of the contents after the contraction**, from the readings in runs of blocks of legs: at a face not
holding `ra` the legs of its old items; at the face of `ra` the legs of the old items before the cut (of `m2Pos`
legs), of the moved interval, the strip legs `ys` reversed (as many as the letters of the pieces), and the legs of the
old items after the cut. -/
theorem m2_contentItems_of_coarse (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    (view : List ℕ × List (List RItem) × ℕ → List RItem)
    (hV : ∀ f ∈ r.faces, ∃ its : List (List SymPlGH.Paper.Section14Record.Item),
      r.exprLegs K f.2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List SymPlGH.Paper.Section14Record.Item) =>
        (itemsWord r.program l).length = (r.program.word it.node).length) (view f) its)
    (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1) (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)
    (hcut : ∀ tgt, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems r.program (r.m2Pos d) tgt = some s)
    (hne : ∀ p < r'.program.length, r'.program.word p ≠ [])
    (nm nm' : Naming) (ys : List ℕ) (hys : ys.length = nodesLetters r'.program (r.m2Pn d))
    (hco : ∀ f ∈ r.faces, r.m2Ra d ∉ f.1 → ∃ Ls : List (List (List ℕ)),
      Ls.flatten = (view f).map (RItem.legs r.program nm) ∧
      List.Forall₂ (fun it L => it.legs r'.program nm' = L.flatten) (Record.faceReading (r.m2Face d f)) Ls)
    (hcc : ∀ f ∈ r.faces, r.m2Ra d ∈ f.1 → ∃ A B, view f = A ++ B ∧
      (readingLegs r.program nm A).length = r.m2Pos d ∧ ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs r.program nm) ++ (intervalItems (r.m2Fz d)).map (RItem.legs r'.program nm') ++
          [ys.reverse] ++ B.map (RItem.legs r.program nm) ∧
        List.Forall₂ (fun it L => it.legs r'.program nm' = L.flatten) (Record.faceReading (r.m2Face d f)) Ls) :
    r'.ContentItems K := by
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hE := m2Core_extends h
  obtain ⟨more, hm⟩ := hE.program
  have hel : ∀ i < r.exprs.length, r'.exprLegs K i = r.exprLegs K i := fun i hi =>
    exprLegs_extend hK hE hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) i hi
  -- the lengths of the new items are those of their legs
  have hlenR : ∀ (R : List RItem) (Ls : List (List (List ℕ))),
      List.Forall₂ (fun it L => it.legs r'.program nm' = L.flatten) R Ls →
      List.Forall₂ (fun it L => (r'.program.word it.node).length = L.flatten.length) R Ls := by
    intro R Ls hR
    exact hR.imp fun it L e => by rw [← e, length_legs_m2c]
  -- old target items keep their strings
  have hkeep : ∀ (l : List Item), (∀ x ∈ l, x.InProgram r.program) →
      itemsWord r'.program l = itemsWord r.program l := fun l hl => by
    rw [hm]; exact itemsWord_append_prog _ _ _ hl
  intro f' hf'
  rw [m2Core_faces_eq h] at hf'
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
  obtain ⟨its, hlc, hF⟩ := hV f hf
  have hc := lt_of_exprLegs_some hlc
  have hon : ∀ x ∈ its.flatten, x.InProgram r.program := fun x hx =>
    itemsOn_of_wellTyped hI.typed _ _ hlc x (by simpa using hx)
  have honl : ∀ l ∈ its, ∀ x ∈ l, x.InProgram r.program := fun l hl x hx =>
    hon x (List.mem_flatten.mpr ⟨l, hl, hx⟩)
  have hold : ∀ {C : List RItem} {itsC : List (List Item)},
      List.Forall₂ (fun (it : RItem) l => (itemsWord r.program l).length = (r.program.word it.node).length)
        C itsC → (∀ l ∈ itsC, ∀ x ∈ l, x.InProgram r.program) →
      C.map (fun it => (it.legs r.program nm).length) = itsC.map fun l => (itemsWord r'.program l).length := by
    intro C itsC hC hCon
    induction hC with
    | nil => rfl
    | cons h₁ _ ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨by rw [length_legs_m2c, ← h₁, hkeep _ (hCon _ List.mem_cons_self)],
        ih fun l hl => hCon l (List.mem_cons_of_mem _ hl)⟩
  by_cases hra : r.m2Ra d ∈ f.1
  · -- the face of `ra`
    have hcf := m2CupFace_eq hI hf hra
    obtain ⟨A, B, hAB, hAlen, Ls, hLs, hR⟩ := hcc f hf hra
    rw [hAB] at hF
    obtain ⟨itsA, itsB, rfl, hFA, hFB⟩ := forall₂_split_m2c A B hF
    have hfirst : (r.m2Face d f).2.2 = cupChainTop (r.m2Pn d) f.2.2 r.exprs.length := by
      simp [Record.m2Face, hra]
    -- the cut of the old target items
    have hnonempty : ∀ x ∈ itsA.flatten, x.word r.program ≠ [] := by
      intro x hx
      have hx' := hon x (by simp only [List.flatten_append, List.mem_append]; exact Or.inl hx)
      cases x with
      | node j b =>
        have := hI.wordsNonempty j hx'
        cases b <;> simp [Item.word, WordNode.dualWord, this]
      | wire x => simp [Item.word]
    have hsplit := splitItems_of_append r.program itsA.flatten itsB.flatten hnonempty
    rw [itemsWord_length_of_forall₂ r.program hFA, ← length_readingLegs r.program nm, hAlen] at hsplit
    -- the target items of the new content
    have hnew : r'.exprLegs K (r.m2Face d f).2.2 = some ([], itsA.flatten ++ fwdItems (r.m2Pn d) ++
        dualRevItems (r.m2Pn d) ++ itsB.flatten) := by
      rw [hfirst]
      by_cases hpn : r.m2Pn d = []
      · rw [hpn]
        simp only [cupChainTop, ↓reduceIte, fwdItems, dualRevItems, List.map_nil, List.reverse_nil,
          List.append_nil, hel _ hc, hlc, List.flatten_append]
      · have hK' := hK
        obtain ⟨srcm, tgt, s, hl₁, -, hs, hch⟩ := m2_chains_typed hI h hface hform hcut hK hne
        rw [hcf, hlc] at hl₁
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hl₁
        rw [← hl₁, List.flatten_append, hsplit, Option.some.injEq] at hs
        have hk : (r.m2Pn d).length - 1 < (r.m2Pn d).length := by
          have := List.length_pos_iff.mpr hpn; omega
        have h₁ := (hch _ hk).1.1
        have htop : cupChainTop (r.m2Pn d) f.2.2 r.exprs.length = r.exprs.length + ((r.m2Pn d).length - 1) := by
          have := List.length_pos_iff.mpr hpn
          simp only [cupChainTop, hpn, ↓reduceIte]; omega
        rw [htop, h₁, m2ChainTgt, ← hs, Nat.sub_add_cancel (List.length_pos_iff.mpr hpn), List.take_length]
    -- the blocks of legs and the target items beside them
    set as := A.map (RItem.legs r.program nm) ++ (intervalItems (r.m2Fz d)).map (RItem.legs r'.program nm') ++
      [ys.reverse] ++ B.map (RItem.legs r.program nm)
    set bs := itsA ++ (r.m2Pn d).map (fun p => [Item.node p false]) ++ [dualRevItems (r.m2Pn d)] ++ itsB
    have hab : as.map List.length = bs.map fun l => (itemsWord r'.program l).length := by
      simp only [as, bs, List.map_append, List.map_map, List.map_cons, List.map_nil]
      have hA := hold hFA fun l hl => honl l (List.mem_append_left _ hl)
      have hB := hold hFB fun l hl => honl l (List.mem_append_right _ hl)
      have hM : (intervalItems (r.m2Fz d)).map (List.length ∘ RItem.legs r'.program nm') =
          (r.m2Pn d).map ((fun l => (itemsWord r'.program l).length) ∘ fun p => [Item.node p false]) := by
        have := m2_moved_lengths hI h
        rw [show (List.length ∘ RItem.legs r'.program nm') = fun it => (r'.program.word it.node).length from
          funext fun it => length_legs_m2c _ _ it, this]
        refine List.map_congr_left fun p _ => ?_
        simp [itemsWord, Item.word]
      rw [show (List.length ∘ RItem.legs r.program nm) = fun it => (it.legs r.program nm).length from rfl, hA, hB,
        hM, List.length_reverse, hys, length_itemsWord_dualRevItems_m2c]
    obtain ⟨its', e, hR'⟩ := items_regroup r'.program (fun it => (r'.program.word it.node).length) as bs hab hLs
      (hlenR _ _ hR)
    refine ⟨its', ?_, hR'⟩
    rw [hnew, e]
    simp only [bs, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [fwdItems_eq_flatten]
  · -- a face not holding `ra`
    obtain ⟨Ls, hLs, hR⟩ := hco f hf hra
    have hfirst : (r.m2Face d f).2.2 = f.2.2 := by simp [Record.m2Face, hra]
    have hab : ((view f).map (RItem.legs r.program nm)).map List.length =
        its.map fun l => (itemsWord r'.program l).length := by
      rw [List.map_map]; exact hold hF honl
    obtain ⟨its', e, hR'⟩ := items_regroup r'.program (fun it => (r'.program.word it.node).length) _ its hab hLs
      (hlenR _ _ hR)
    exact ⟨its', by rw [hfirst, hel _ hc, hlc, e], hR'⟩

end SymPlGH.Paper.Section14Record
