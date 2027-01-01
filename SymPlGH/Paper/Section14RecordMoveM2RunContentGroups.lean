module

public import SymPlGH.Paper.Section14RecordMoveM2InvContentItems

/-!
# The items of the contents after the contraction with its cups (Lemma 14.8 on records, proof of Lemma 14.23)

From the readings in runs of blocks of legs, the contents after the contraction with its cups have the target items
of their readings (`m2_contentItems_of_groups`): at a face not holding `ra` the legs of the old items of its view;
at the face of `ra` the legs of the old items before the cut, of the moved interval, the strip legs `ys` reversed
when the moved interval has a piece, and the legs of the old items after the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **The items of the contents after the contraction with its cups**, from the readings in runs of blocks of legs: at a face not
holding `ra` the legs of its old items; at the face of `ra` the legs of the old items before the cut (of `m2Pos`
legs), of the moved interval, the strip legs `ys` reversed (as many as the letters of the pieces), and the legs of the
old items after the cut. -/
theorem m2_contentItems_of_groups (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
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
          (if intervalPieces (r.m2Fz d) = [] then [] else [ys.reverse]) ++ B.map (RItem.legs r.program nm) ∧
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
      (if intervalPieces (r.m2Fz d) = [] then [] else [ys.reverse]) ++ B.map (RItem.legs r.program nm)
    set bs := itsA ++ (r.m2Pn d).map (fun p => [Item.node p false]) ++
      (if intervalPieces (r.m2Fz d) = [] then [] else [dualRevItems (r.m2Pn d)]) ++ itsB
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
        hM]
      by_cases hps : intervalPieces (r.m2Fz d) = []
      · simp only [hps, ↓reduceIte, List.map_nil]
      · simp only [hps, ↓reduceIte, List.map_cons, List.map_nil, List.length_reverse, hys,
          length_itemsWord_dualRevItems_m2c]
    obtain ⟨its', e, hR'⟩ := items_regroup r'.program (fun it => (r'.program.word it.node).length) as bs hab hLs
      (hlenR _ _ hR)
    refine ⟨its', ?_, hR'⟩
    rw [hnew, e]
    by_cases hps : intervalPieces (r.m2Fz d) = []
    · have hpn : r.m2Pn d = [] := by simp [Record.m2Pn, hps, pieceNodes]
      simp only [bs, hps, ↓reduceIte, List.flatten_append, List.flatten_nil, List.append_nil, hpn, List.map_nil,
        fwdItems, dualRevItems, List.reverse_nil]
    · simp only [bs, hps, ↓reduceIte, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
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
