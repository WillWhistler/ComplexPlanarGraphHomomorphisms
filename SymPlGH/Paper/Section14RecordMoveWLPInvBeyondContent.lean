module

public import SymPlGH.Paper.Section14RecordMoveWLPInvBeyond
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvProgram

/-!
# The items and the string of the new content of the face beyond (proof of Lemma 14.23)

After the move at an unshaded doubled leaf the content of the face beyond has items spelling the strings of its new
reading, one block for each item, and its target is the string of the reading (`wlpStep_beyond`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- **The new content of the face beyond**: its items spell the strings of its reading, one block for each item, and
its target is the string of its reading. -/
theorem wlpStep_beyond (hK : K.DetachedLocal) (hI : StageInv K letters r) (hS : LeafShape r d) (hP : LeafForms r d)
    (hl : LeafRefsLaw lk r d) (hL : LeafLegsLaw K lk r d) (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hro : ∀ x, lk.readout r d = some x → x.2 < (r.program ++ lk.prog r d).length)
    (hlkNE : NoEmpty (lk.prog r d)) (h : wlpStep ops lk r d = some r') :
    ∃ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) ∧
      ∃ its : List (List Item),
        r'.exprLegs K (wlpContent ops lk r d U (r.wlpNew lk d)).2.node = some ([], its.flatten) ∧
        List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r'.program l = r'.itemWord it)
          (r.leafEntries lk d U (r.faceWith (r.graph.leafKi d))).reverse.flatten its ∧
        (nodeValue K r' (wlpContent ops lk r d U (r.wlpNew lk d)).2.node).tgt =
          (r.leafEntries lk d U (r.faceWith (r.graph.leafKi d))).reverse.flatten.flatMap r'.itemWord := by
  obtain ⟨U, cz, th, hs, -, -, -, -, hprog, hexprs, -⟩ := wlpStep_all h
  refine ⟨U, cz, th, hs, ?_⟩
  have hUe : r.leafU d = U := leafU_eq hs
  have hF' : LeafFaces r d (r.leafU d) := hS.faces
  have hF : LeafFaces r d U := hUe ▸ hF'
  set Y := r.faceWith (r.graph.leafKi d)
  set s₀ := r.wlpS₀ lk d
  set x := wlpContent ops lk r d U (r.wlpNew lk d)
  have hR : WlpExt x.1 r' := ⟨⟨[], by rw [hprog]; simp⟩, ⟨[], by rw [hexprs]; simp⟩⟩
  obtain ⟨⟨mx, hmx⟩, ⟨ex, hex⟩⟩ := wlpContent_ext ops lk r d U (r.wlpNew lk d)
  have hEs : s₀.Extends r' := ⟨⟨mx, by rw [hprog]; exact hmx⟩, ⟨ex, by rw [hexprs]; exact hex⟩⟩
  have hE₀ : r.Extends s₀ := ⟨⟨lk.prog r d, rfl⟩, ⟨lk.exprs r d, rfl⟩⟩
  have hEr : r.Extends r' := ⟨⟨lk.prog r d ++ mx, by rw [hprog, hmx]; simp⟩,
    ⟨lk.exprs r d ++ ex, by rw [hexprs, hex]; simp⟩⟩
  have hOr : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hTs : s₀.WellTyped K := wellTyped_extend hOr hE₀ hL.typed
  have hbs : ∀ e ∈ s₀.exprs, e.NodesBelow s₀.program.length := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact wlpNodesBelow_le (show r.program.length ≤ (r.program ++ lk.prog r d).length by simp) e
        (hI.exprsBelow e he)
    · exact hlkE e he
  have hOs : OldExprs K s₀ := ⟨hlkB, hbs, hTs, hK⟩
  have hsp : s₀.program = r.program ++ lk.prog r d := rfl
  have hrp : ∃ m, r'.program = s₀.program ++ m := hEs.program
  obtain ⟨m', hm'⟩ := hrp
  -- words of the program after the move are nonempty
  have hGood := wlpStep_good hK hI hF' hP hl hlkB hlkE hro h
  have hne' := wlp_words_nonempty h hGood.1 hI.wordsNonempty hlkNE
  -- the old content of the face beyond
  obtain ⟨its, hlρ, hfa⟩ := hI.contentItems Y hF.beyond.1
  have lρr : r.LegsAt K Y.2.2 [] its.flatten := legsAt_of_typed hI.typed hlρ
  have hW : List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r.program l = r.itemWord it)
      (Record.faceReading Y) its := by
    refine forall₂_words r.program r.itemWord ?_ ?_
    · exact forall₂_imp_of_mem (fun it l _ _ e => by rw [e, itemWord_length_eq]) hfa
    · rw [lρr.2.2.1, hI.contentWord Y hF.beyond.1]
  have hsplit := beyond_split (lk := lk) hI hF
  rw [hsplit.1] at hW
  obtain ⟨m₁, IC, rfl, hW₁, hWC⟩ := forall₂_append_left_split _ _ _ hW
  obtain ⟨IA, IF, rfl, hWA, hWF⟩ := forall₂_append_left_split _ _ _ hW₁
  have hflat : (IA ++ IF ++ IC).flatten = IA.flatten ++ IF.flatten ++ IC.flatten := by simp
  rw [hflat] at lρr
  have lρ := legsAt_extend hOr hEr lρr
  have honρ := lρr.2.2.2
  -- the emitted vector
  obtain ⟨Ns, UI, hlE, hNs, hUI⟩ := hL.legs
  have lEs : s₀.LegsAt K (r.wlpFE lk d).node [] (Ns.flatten ++ UI) := legsAt_of_typed hTs hlE
  have lE := legsAt_extend hOs hEs lEs
  have honE := lEs.2.2.2
  -- the words on the program after the move
  have wr : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) → itemsWord r'.program l = itemsWord r.program l :=
    fun l hl' => by
      obtain ⟨m, hm⟩ := hEr.program; rw [hm]; exact itemsWord_append_prog _ _ _ hl'
  have ws : ∀ l : List Item, (∀ it ∈ l, it.InProgram s₀.program) → itemsWord r'.program l = itemsWord s₀.program l :=
    fun l hl' => by rw [hm']; exact itemsWord_append_prog _ _ _ hl'
  have onA : ∀ it ∈ IA.flatten, it.InProgram r.program := fun it hit => honρ it (by simp [hit])
  have onF : ∀ it ∈ IF.flatten, it.InProgram r.program := fun it hit => honρ it (by simp [hit])
  have onC : ∀ it ∈ IC.flatten, it.InProgram r.program := fun it hit => honρ it (by simp [hit])
  have onN : ∀ it ∈ Ns.flatten, it.InProgram s₀.program := fun it hit => honE it (by simp [hit])
  have onU : ∀ it ∈ UI, it.InProgram s₀.program := fun it hit => honE it (by simp [hit])
  have hpre := wlpPre_lt hI hF.beyond.1
  have hsuf := wlpSuf_lt hI hF.beyond.1 U
  have hwA : itemsWord r.program IA.flatten = (r.wlpPre d).flatMap r.itemWord := forall₂_flatten_words _ _ hWA
  have hwF : itemsWord r.program IF.flatten = (leafFar U).flatMap r.itemWord := forall₂_flatten_words _ _ hWF
  have hwC : itemsWord r.program IC.flatten = (r.wlpSuf d U).flatMap r.itemWord := forall₂_flatten_words _ _ hWC
  have hwN : itemsWord s₀.program Ns.flatten = (r.wlpNew lk d).flatMap s₀.itemWord := forall₂_flatten_words _ _ hNs
  have lenS : ∀ l : List RItem, (∀ it ∈ l, it.node < r.program.length) →
      itemsLetters s₀.program l = itemsLetters r.program l := fun l hl' => by
    rw [hsp]; exact itemsLetters_append_program _ _ _ hl'
  have hne : ∀ it ∈ IA.flatten ++ IF.flatten ++ IC.flatten ++ Ns.flatten ++ UI, it.word r'.program ≠ [] := by
    intro it hit
    refine item_word_ne_of_inProgram hne' ?_
    simp only [List.mem_append] at hit
    rcases hit with (((hit | hit) | hit) | hit) | hit
    · exact lρ.2.2.2 it (by simp [hit])
    · exact lρ.2.2.2 it (by simp [hit])
    · exact lρ.2.2.2 it (by simp [hit])
    · exact lE.2.2.2 it (by simp [hit])
    · exact lE.2.2.2 it (by simp [hit])
  have L := legs_wlpContent ops lk r d U (r.wlpNew lk d) hR (fρ_lt hI hP).1
    (by have := (wlpS₀_fE_free hI hF' hP hl).1; exact this)
    (A := IA.flatten) (F := IF.flatten) (C := IC.flatten) (N := Ns.flatten) (UI := UI)
    (by rw [hP.beyondNode]; exact lρ) lE
    (by
      rw [wr _ onA, hwA, ← itemsLetters_eq_itemWord, itemsString_length, lenS _ hpre])
    (by rw [ws _ onN, hwN, ← itemsLetters_eq_itemWord])
    (by
      rw [length_itemsWord_append, ws _ onN, wr _ onC, hwN, hwC, ← itemsLetters_eq_itemWord,
        ← itemsLetters_eq_itemWord, itemsString_length, itemsLetters_append', lenS _ hsuf])
    (wlpNewSuf_lt hI hF' hro U)
    (fun hU => by
      subst hU
      refine ⟨items_nil_of_length (ws := s₀.program) (by rw [hUI, hUe]; rfl)
        (fun it hit => item_word_ne_of_inProgram (fun p hp => ?_) (onU it hit)), ?_⟩
      · rw [hsp] at hp ⊢
        exact hne' p (by rw [hm', hsp, List.length_append]; omega) |> fun hne'' => by
          rwa [hm', hsp, WordProgram.word_append _ _ hp] at hne''
      · cases hWF; rfl)
    (fun k p inv hU => by
      have hp := hubSplit_U_lt hI hs k p inv hU
      obtain ⟨hfar, hnear⟩ := itemWord_sides hI hs hU s₀ rfl
      obtain ⟨hfar', -⟩ := itemWord_sides hI hs hU r rfl
      refine ⟨hp, ?_, ?_⟩
      · rw [ws _ onU, hUI, hUe, hU]
        simp only [leafNear, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hnear, closeWord_eq]
        simp only [crossWord, hsp, WordProgram.word_append _ _ hp]
      · rw [wr _ onF, hwF, hU]
        simp only [leafFar, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hfar', closeWord_eq, dualWord_dual])
    hne
  -- the new reading
  have hT := hS.trees
  have iwOld : ∀ it ∈ r.wlpPre d ++ r.wlpSuf d U, r'.itemWord it = r.itemWord it := fun it hit => by
    have hκ := beyond_not_U hI hF (it := it)
      (by rcases List.mem_append.mp hit with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h'))
    refine wlpStep_itemWord hI h hT hs hκ ?_
    rcases List.mem_append.mp hit with h' | h'
    · exact hpre it h'
    · exact hsuf it h'
  have iwNew : ∀ it ∈ r.wlpNew lk d, r'.itemWord it = s₀.itemWord it := fun it hit => by
    unfold Record.wlpNew at hit
    rcases List.mem_append.mp hit with h' | h'
    · have hn := leafInterval_items_lt hI d it h'
      rw [wlpStep_itemWord hI h hT hs (beyond_not_U hI hF (Or.inr (Or.inr h'))) hn]
      exact (itemWord_progExt r (lk.prog r d) it hn).symm
    · unfold wlpReadout at h'
      rcases hx : lk.readout r d with _ | ⟨k₀, p₀⟩
      · rw [hx] at h'; simp [readoutItems] at h'
      · rw [hx] at h'
        simp only [Option.map_some, readoutItems, List.mem_singleton] at h'
        subst h'
        have hp₀ := hro _ hx
        unfold Record.itemWord
        simp only
        rw [hm']
        exact WordProgram.word_append _ _ hp₀
  have hnewR : (r.leafEntries lk d U Y).reverse.flatten = r.wlpPre d ++ r.wlpNew lk d ++ r.wlpSuf d U :=
    hsplit.2
  have FA : List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r'.program l = r'.itemWord it)
      (r.wlpPre d) IA :=
    forall₂_imp_of_mem (fun it l hit hl' e => by
      rw [wr l (fun y hy => onA y (List.mem_flatten.mpr ⟨l, hl', hy⟩)), e,
        iwOld it (List.mem_append_left _ hit)]) hWA
  have FC : List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r'.program l = r'.itemWord it)
      (r.wlpSuf d U) IC :=
    forall₂_imp_of_mem (fun it l hit hl' e => by
      rw [wr l (fun y hy => onC y (List.mem_flatten.mpr ⟨l, hl', hy⟩)), e,
        iwOld it (List.mem_append_right _ hit)]) hWC
  have FN : List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r'.program l = r'.itemWord it)
      (r.wlpNew lk d) Ns :=
    forall₂_imp_of_mem (fun it l hit hl' e => by
      rw [ws l (fun y hy => onN y (List.mem_flatten.mpr ⟨l, hl', hy⟩)), e, iwNew it hit]) hNs
  have Fall := List.rel_append (List.rel_append FA FN) FC
  refine ⟨IA ++ Ns ++ IC, ?_, ?_, ?_⟩
  · rw [L.1]; simp
  · rw [hnewR]; exact Fall
  · rw [← L.2.2.1, hnewR, ← forall₂_flatten_words _ _ Fall]
    simp [itemsWord_append']

end SymPlGH.Paper.Section14Record
