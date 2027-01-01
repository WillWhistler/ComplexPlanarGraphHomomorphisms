module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWReading
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWState
public import SymPlGH.Paper.Section14RecordMoveShadedOuter

/-!
# The face of the retired tree of the shaded doubled leaf, outer (proof of Lemma 14.23)

The face `W` on the other side of the leaf read by the record listed to end at `L d`, for any face of the record
matched with a listing of `W` (`sl_W_core`), and when `W` is the outer face (`sl_W_reading_outer`, `sl_W_tgt_outer`):
the parts of the reading as for an inner `W`; read from the mark, the outer reading of the state is the block `blK`
between two parts that read `blH` and `blP` in turn; and the outer map is the content of the record's face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Core

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- **The face `W` of the shaded doubled leaf on the record, for a matched listing**: as `sl_W_parts`, for any face
of the record matched with a face of the state listed from `right d`, and a state `S₀` that reads the legs of the
state. -/
theorem sl_W_core (hd : DenotesE Kt K r nm e st) (hrun : RunInv K r) (hs : StageInv K letters r)
    {S₀ : OState D} {pl : BBPlan D} {s : Bool} {y : D} (hS : S₀.S = st.S) (hUy : S₀.blU pl s = y)
    (hfr : ∀ z, S₀.fringes z = st.fringes z) (hsegI : ∀ z, itemLegs (S₀.seg z) = itemLegs (st.seg z))
    (hchI : ∀ (p : D) (M : List D), itemLegs (S₀.deco.chain p M) = itemLegs (st.deco.chain p M)) {w : D}
    {L : List D}
    (cyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm S₀.S)
      (S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L))
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {ds₀ : List D} {R₀ : List ℕ → ℂ}
    {rd₀ : List SymPlGH.Decision.Even.Open.Item} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f ds₀ R₀ rd₀)
    (hrot : ∃ j, S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L = ds₀.rotate j) :
    r.slW (e y).val = f ∧
    readingLegs r.program nm (r.slA (e y).val) =
        intervalLegs (S₀.fringes (S₀.S.right (S₀.blR pl s))) ∧
      readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
        S₀.blK pl s ∧
      readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (S₀.seg (S₀.blH pl s)) ∧
      readingLegs r.program nm (r.slRho (e y).val) ++ readingLegs r.program nm (r.slA (e y).val) =
        S₀.blP pl s w L ∧
      (readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).rotate
          (sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val)) =
        S₀.blK pl s ++ itemLegs (S₀.seg (S₀.blH pl s)) ++ S₀.blP pl s w L ∧
      (∀ it ∈ r.slRho (e y).val ++ r.slA (e y).val ++ r.slSegU (e y).val ++ r.slBs (e y).val ++
        r.slSegR (e y).val ++ r.slY₀ (e y).val, it ∈ r.allItems) ∧
      r.slW (e y).val ∈ r.faces ∧
      (∃ T : List RItem, Record.faceReading (r.slW (e y).val) = r.slY₀ (e y).val ++ T ∧
        T ++ r.slY₀ (e y).val = r.slA (e y).val ++ (r.slSegU (e y).val ++ r.slBs (e y).val) ++
          r.slSegR (e y).val ++ r.slRho (e y).val) ∧
      itemLegs (st.deco.reading (S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L)) =
        S₀.blP pl s w L ++ S₀.blK pl s ++ itemLegs (S₀.seg (S₀.blH pl s)) := by
  set rU := S₀.S.right (S₀.blU pl s) with hrU
  set rR := S₀.blR pl s with hrR
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  -- the darts of the face
  have hrU' : rU = st.S.right y := by rw [hrU, hS, hUy]
  have hstep : SymPlGH.Decision.Even.Open.facePerm S₀.S rU = rR := by
    have := cyc.2.2 0 (by simp)
    simpa using this
  have hleft : st.S.left y = rR := by
    rw [← hstep, hS, hrU']
    show st.S.left y = st.S.left (st.S.right (st.S.right y))
    rw [hpair]
  have cyc₁ : IsCycleList (SymPlGH.Decision.Even.Open.facePerm S₀.S) (rR :: (w :: L) ++ [rU]) := by
    have := cyc.rotate 1
    simpa using this
  have hlastH : st.S.right ((w :: L).getLast (List.cons_ne_nil _ _)) = S₀.blH pl s := by
    have h := cyc₁.run_last
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at h
    show _ = S₀.S.left⁻¹ (S₀.S.right (S₀.blU pl s))
    rw [← hrU, ← h, hS]
    simp [SymPlGH.Decision.Even.Open.facePerm]
  -- the face listed to end at the corner of the leaf
  have hWds : ∃ j', (w :: L) ++ [rU, rR] = ds₀.rotate j' := by
    obtain ⟨j, hj⟩ := hrot
    refine ⟨j + 2, ?_⟩
    rw [← List.rotate_rotate, ← hj]
    simp [List.rotate_cons_succ]
  obtain ⟨hgl, hch, hentB, hentA, hpreB, hpreA, hfW, hiW, hEnE⟩ := face_endAt_two hd hrun hf hm (List.cons_ne_nil w L) hWds
  have hLd : r.graph.L (e y).val = (e rR).val := by rw [← hleft]; exact (hd.2.1.1 y).symm
  have hslW : r.slW (e y).val = r.faces.getD (faceOf r (e rR).val) ([], [], 0) := by
    unfold Record.slW; rw [hLd]
  have hslEn : r.slEn (e y).val = (endAt r.program (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val).2.1 := by
    unfold Record.slEn; rw [hslW, hLd]
  have hRR : ∀ z, (e (st.S.right z)).val = r.graph.right.getD (e z).val 0 := fun z => hd.2.1.2.1 z
  have hslA : r.slA (e y).val = r.stretchItems (e (st.S.right rR)).val := by
    show stretchItemsOf _ = _
    rw [hRR, ← hLd]; rfl
  have hslBs : r.slBs (e y).val = r.stretchItems (e (st.S.right rU)).val := by
    show stretchItemsOf _ = _
    rw [hrU', hpair]; rfl
  set En := (endAt r.program (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val).2.1 with hEn
  have hlen2 : En.length - 2 = (w :: L).length := by rw [hgl]; rfl
  -- the parts of the entries
  obtain ⟨segU', hA'⟩ := hpreA
  obtain ⟨segR', hB'⟩ := hpreB
  have hsegU : r.slSegU (e y).val = segU' := by
    show ((r.slEn (e y).val).getLastD []).drop (r.slA (e y).val).length = _
    rw [hslEn, ← hA', hslA, List.drop_left]
  have hsegR : r.slSegR (e y).val = segR' := by
    show ((r.slEn (e y).val).getD ((r.slEn (e y).val).length - 2) []).drop (r.slBs (e y).val).length = _
    rw [hslEn, hlen2, ← hB', hslBs, List.drop_left]
  have hrho : r.slRho (e y).val = ((En.take (w :: L).length).reverse).flatten := by
    unfold Record.slRho; rw [hslEn, hlen2]
  have hfl : ∀ z, st.deco.fringeLegs z = readingLegs r.program nm (r.stretchItems (e z).val) := fun z =>
    fringe_legs hd hs z
  -- the entry of the corner of the leaf
  have hU1 : readingLegs r.program nm segU' = itemLegs (st.seg y) := by
    have h₁ := hentA
    rw [← hA', readingLegs_append, List.map_append] at h₁
    have h₂ : st.deco.entry rR rU = (st.deco.fringeLegs (st.S.right rR)).map Sum.inl ++ st.seg y := by
      show _ ++ st.seg (st.S.right rU) = _
      rw [hrU', hpair]; rfl
    rw [h₂, hfl] at h₁
    have h₃ := List.append_cancel_left h₁
    rw [h₃, itemLegs_map_inl]
  -- the entry of the dart before it
  have hB1 : readingLegs r.program nm segR' = itemLegs (st.seg (S₀.blH pl s)) := by
    have h₁ := hentB
    rw [← hB', readingLegs_append, List.map_append] at h₁
    have h₂ : st.deco.entry rU ((w :: L).getLast (List.cons_ne_nil _ _)) =
        (st.deco.fringeLegs (st.S.right rU)).map Sum.inl ++ st.seg (S₀.blH pl s) := by
      show _ ++ st.seg (st.S.right _) = _
      rw [hlastH]; rfl
    rw [h₂, hfl] at h₁
    have h₃ := List.append_cancel_left h₁
    rw [h₃, itemLegs_map_inl]
  have hAleg : readingLegs r.program nm (r.slA (e y).val) = intervalLegs (S₀.fringes (S₀.S.right rR)) := by
    rw [hslA, hS]
    show _ = (S₀.fringes (st.S.right rR)).flatMap fun f => f.2.legs
    rw [hfr]; exact (fringe_legs hd hs _).symm
  have hBleg : readingLegs r.program nm (r.slBs (e y).val) = intervalLegs (S₀.fringes y) := by
    rw [hslBs, hrU', hpair]
    show _ = (S₀.fringes y).flatMap fun f => f.2.legs
    rw [hfr]; exact (fringe_legs hd hs _).symm
  have hRho : readingLegs r.program nm (r.slRho (e y).val) = itemLegs (S₀.deco.chain rR (w :: L)) := by
    rw [hchI, hch, itemLegs_map_inl, hrho]
  have p1 : readingLegs r.program nm (r.slA (e y).val) =
      intervalLegs (S₀.fringes (S₀.S.right (S₀.blR pl s))) := hAleg
  have p2 : readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
      S₀.blK pl s := by
    rw [hsegU, hU1, hBleg]
    show _ = itemLegs (S₀.seg (S₀.blU pl s)) ++ intervalLegs (S₀.fringes (S₀.blU pl s))
    rw [hUy, hsegI]
  have p3 : readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (S₀.seg (S₀.blH pl s)) := by
    rw [hsegR, hB1]
    show _ = itemLegs (S₀.seg (S₀.blH pl s))
    rw [hsegI]
  have p4 : readingLegs r.program nm (r.slRho (e y).val) ++ readingLegs r.program nm (r.slA (e y).val) =
      S₀.blP pl s w L := by
    rw [hRho, hAleg]; rfl
  -- the old reading, rotated
  have hT : readingLegs r.program nm En.reverse.flatten =
      readingLegs r.program nm (r.slA (e y).val) ++ (S₀.blK pl s ++
        itemLegs (S₀.seg (S₀.blH pl s)) ++ readingLegs r.program nm (r.slRho (e y).val)) := by
    rw [hEnE, ← p2, ← p3, hrho, hsegU, hsegR, ← hA', ← hB']
    simp [readingLegs_append, List.append_assoc, hslA, hslBs]
  obtain ⟨eo, en, elen⟩ := endAt_legs r.program nm (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val 0
    (hrun.facesNodup.2.2 _ hfW) hiW
  have hY : sbItemsLen r.program (r.slY₀ (e y).val) =
      (readingLegs r.program nm (((r.faces.getD (faceOf r (e rR).val) ([], [], 0)).2.1.drop
        ((r.faces.getD (faceOf r (e rR).val) ([], [], 0)).1.idxOf (e rR).val + 1)).reverse.flatten)).length := by
    rw [readingLegs_length]; unfold Record.slY₀; rw [hslW, hLd]
  have p5 : (readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).rotate
        (sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val)) =
      S₀.blK pl s ++ itemLegs (S₀.seg (S₀.blH pl s)) ++ S₀.blP pl s w L := by
    rw [hY, ← readingLegs_length, hslW, eo, ← List.rotate_rotate, List.rotate_append_length_eq]
    have en' : readingLegs r.program nm (Record.faceReading ((endAt r.program
        (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val).1, En, 0)) =
        readingLegs r.program nm En.reverse.flatten := rfl
    rw [← en, en', hT, List.rotate_append_length_eq, ← p4]
    simp [List.append_assoc]
  -- the map of the face
  have hread : itemLegs (st.deco.reading (rU :: rR :: w :: L)) =
      S₀.blP pl s w L ++ S₀.blK pl s ++ itemLegs (S₀.seg (S₀.blH pl s)) := by
    have hgl' : (rU :: rR :: w :: L).getLast? = some ((w :: L).getLast (List.cons_ne_nil _ _)) := by
      rw [List.getLast?_eq_getLast (by simp)]
      simp [List.getLast_cons]
    have hr : st.deco.reading (rU :: rR :: w :: L) = (st.deco.chain rR (w :: L) ++ st.deco.entry rR rU) ++
        st.deco.entry rU ((w :: L).getLast (List.cons_ne_nil _ _)) := by
      unfold Deco.reading; rw [hgl']; rfl
    rw [hr, hch, hentA, hentB, ← hA', ← hB', ← p4, ← p2, ← p3, hrho, hsegU, hsegR, hslA, hslBs]
    simp [Decision.Even.Open.itemLegs_append, itemLegs_map_inl, readingLegs_append, List.append_assoc]
  have hmemI : ∀ it ∈ r.slRho (e y).val ++ r.slA (e y).val ++ r.slSegU (e y).val ++ r.slBs (e y).val ++
      r.slSegR (e y).val ++ r.slY₀ (e y).val, it ∈ r.allItems := by
    have hEn : ∀ it ∈ En.flatten, it ∈ r.allItems := fun it hit => mem_allItems_of_endAt hfW r.program _ hit
    have hne : En ≠ [] := by
      intro h0; have := hgl; rw [h0] at this; simp at this
    have hmB : En.getD (w :: L).length [] ∈ En := by
      rw [List.getD_eq_getElem _ _ (by have := hgl; simp at this ⊢; omega)]; exact List.getElem_mem _
    have hmA : En.getLastD [] ∈ En := by
      rw [List.getLastD_eq_getLast? , List.getLast?_eq_getLast hne]; exact List.getLast_mem _
    intro it hit
    simp only [List.mem_append] at hit
    rcases hit with ((((h₁ | h₁) | h₁) | h₁) | h₁) | h₁
    · rw [hrho] at h₁
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp h₁
      exact hEn it (List.mem_flatten.mpr ⟨l, List.mem_of_mem_take (List.mem_reverse.mp hl), hil⟩)
    · refine hEn it (List.mem_flatten.mpr ⟨En.getLastD [], ?_, by rw [← hA', ← hslA]; exact List.mem_append_left _ h₁⟩)
      first | exact hmA | exact hmB
    · refine hEn it (List.mem_flatten.mpr ⟨En.getLastD [], ?_, by rw [← hA', ← hsegU]; exact List.mem_append_right _ h₁⟩)
      first | exact hmA | exact hmB
    · refine hEn it (List.mem_flatten.mpr ⟨En.getD (w :: L).length [], ?_, by rw [← hB', ← hslBs]; exact List.mem_append_left _ h₁⟩)
      first | exact hmA | exact hmB
    · refine hEn it (List.mem_flatten.mpr ⟨En.getD (w :: L).length [], ?_, by rw [← hB', ← hsegR]; exact List.mem_append_right _ h₁⟩)
      first | exact hmA | exact hmB
    · unfold Record.slY₀ at h₁
      rw [hslW, hLd] at h₁
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp h₁
      exact List.mem_flatMap.mpr ⟨_, hfW, List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hil⟩⟩
  have hsplit : ∃ T : List RItem, Record.faceReading (r.slW (e y).val) = r.slY₀ (e y).val ++ T ∧
      T ++ r.slY₀ (e y).val = r.slA (e y).val ++ (r.slSegU (e y).val ++ r.slBs (e y).val) ++
        r.slSegR (e y).val ++ r.slRho (e y).val := by
    set f := r.faces.getD (faceOf r (e rR).val) ([], [], 0) with hf
    have hk : f.1.idxOf (e rR).val + 1 ≤ f.2.1.length := by
      have := List.idxOf_lt_length_of_mem hiW
      rw [hrun.facesNodup.2.2 _ hfW]; omega
    obtain ⟨e₁, e₂⟩ := reverse_rotate_split f.2.1 (f.1.idxOf (e rR).val + 1) hk
    refine ⟨((f.2.1.take (f.1.idxOf (e rR).val + 1)).reverse).flatten, ?_, ?_⟩
    · unfold Record.faceReading Record.slY₀
      rw [hslW, hLd, e₂, List.flatten_append]
    · have hY : r.slY₀ (e y).val = ((f.2.1.drop (f.1.idxOf (e rR).val + 1)).reverse).flatten := by
        unfold Record.slY₀; rw [hslW, hLd]
      have hEnr : En.reverse.flatten = ((f.2.1.take (f.1.idxOf (e rR).val + 1)).reverse).flatten ++
          ((f.2.1.drop (f.1.idxOf (e rR).val + 1)).reverse).flatten := by
        show (f.2.1.rotate (f.1.idxOf (e rR).val + 1)).reverse.flatten = _
        rw [e₁, List.flatten_append]
      rw [hY, ← hEnr, hEnE, hrho, hsegU, hsegR, ← hA', ← hB', hslA, hslBs]
      simp [List.append_assoc]
  have hff : r.faces.getD (faceOf r (e rR).val) ([], [], 0) = f := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    have hbw : rR ∈ ds₀ := by obtain ⟨j, hj⟩ := hrot; exact List.mem_rotate.mp (by rw [← hj]; simp)
    rw [hds, List.mem_rotate] at hbw
    exact (faceOf_getD hrun.facesNodup.1 hf (mem_face_of_dartsOf e hbw)).1
  exact ⟨by rw [hslW, hff], p1, p2, p3, p4, p5, hmemI, hslW ▸ hfW, hsplit, hread⟩

end Core

/-! ## The lift reads the legs of the state -/

/-- The corner of the lift holding the marks reads the legs of the corner of the state. -/
theorem itemLegs_liftSeg {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (c z : D) :
    itemLegs ((st.liftAt c).seg z) = itemLegs (st.seg z) := by
  show itemLegs ((st.liftSeg c) z) = _
  unfold OState.liftSeg
  by_cases h : z = c
  · subst h; rw [Function.update_self]; simp [itemLegs, List.filterMap_cons, Sum.getLeft?_inr]
  · rw [Function.update_of_ne h]

/-- A chain of entries with the marks put at a corner reads the legs of the chain. -/
theorem itemLegs_chain_withSeg {D : Type} [DecidableEq D] (dc : Deco D) (c : D) :
    ∀ (M : List D) (p : D), itemLegs ((dc.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: dc.seg c)).chain p M) =
      itemLegs (dc.chain p M)
  | [], _ => rfl
  | x :: xs, p => by
    show itemLegs ((dc.withSeg c _).chain x xs ++ (dc.withSeg c _).entry x p) = itemLegs (dc.chain x xs ++ dc.entry x p)
    rw [Decision.Even.Open.itemLegs_append, Decision.Even.Open.itemLegs_append, itemLegs_chain_withSeg dc c xs x]
    congr 1
    simp only [Deco.entry, Deco.withSeg, Deco.fringeLegs, Decision.Even.Open.itemLegs_append]
    congr 1
    by_cases h : dc.right p = c
    · rw [h, Function.update_self]; simp [itemLegs, List.filterMap_cons, Sum.getLeft?_inr]
    · rw [Function.update_of_ne h]

/-- **Read from the mark, a reading with a block in the middle** is the block between two parts that read in turn the
part after the block and the part before it. -/
theorem afterMark_block (X Kb Y : List SymPlGH.Decision.Even.Open.Item) (m : ℕ) (hm : Sum.inr m ∈ X ++ Y)
    (hK : Sum.inr m ∉ Kb) : ∃ A B, afterMark (X ++ Kb ++ Y) m = A ++ Kb ++ B ∧ B ++ A = Y ++ X := by
  by_cases hX : Sum.inr m ∈ X
  · set i := X.idxOf (Sum.inr m) with hi
    have hlt : i < X.length := List.idxOf_lt_length_iff.mpr hX
    have idx : (X ++ Kb ++ Y).idxOf (Sum.inr m) = i := by
      rw [List.append_assoc]; exact List.idxOf_append_of_mem hX
    refine ⟨X.drop (i + 1), Y ++ X.take (i + 1), ?_, by simp [List.append_assoc]⟩
    unfold afterMark
    rw [idx, List.rotate_eq_drop_append_take (by simp; omega), List.append_assoc,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    simp only [List.append_assoc]
  · have hY : Sum.inr m ∈ Y := (List.mem_append.mp hm).resolve_left hX
    set j := Y.idxOf (Sum.inr m) with hj
    have hlt : j < Y.length := List.idxOf_lt_length_iff.mpr hY
    have idx : (X ++ Kb ++ Y).idxOf (Sum.inr m) = (X ++ Kb).length + j :=
      List.idxOf_append_of_notMem fun h => (List.mem_append.mp h).elim hX hK
    refine ⟨Y.drop (j + 1) ++ X, Y.take (j + 1), ?_, by simp [← List.append_assoc]⟩
    unfold afterMark
    rw [idx, List.rotate_eq_drop_append_take (by simp; omega),
      show (X ++ Kb).length + j + 1 = (X ++ Kb).length + (j + 1) by omega, List.drop_append, List.take_append]
    simp only [List.drop_eq_nil_of_le (show (X ++ Kb).length ≤ (X ++ Kb).length + (j + 1) by omega),
      List.nil_append, Nat.add_sub_cancel_left,
      List.take_of_length_le (show (X ++ Kb).length ≤ (X ++ Kb).length + (j + 1) by omega), List.append_assoc]

/-! ## `W` outer -/

section Outer

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- **The face `W` of the shaded doubled leaf, outer, on the record**: the parts of the reading as for `W` inner;
read from the mark, the outer reading of the state after the normal form is the block `blK` between two parts that
read `blH` and `blP` in turn; and at every valid labelling the outer map at the outer reading is the content of the
record's face (the outer face) at its reading. -/
theorem sl_W_reading_outer (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {y : D}
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (dat : BLBase k.S₀ k.pl k.s) (fresh : BBFresh Kt k.S₀ k.pl) {w : D} {L : List D}
    (hWo : Piece.face (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) ∈ k.S₀.pieces) :
    readingLegs r.program nm (r.slA (e y).val) =
        intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s))) ∧
      readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
        k.S₀.blK k.pl k.s ∧
      readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ∧
      readingLegs r.program nm (r.slRho (e y).val) ++ readingLegs r.program nm (r.slA (e y).val) =
        k.S₀.blP k.pl k.s w L ∧
      (readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).rotate
          (sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val)) =
        k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++ k.S₀.blP k.pl k.s w L ∧
      (∃ A B : List SymPlGH.Decision.Even.Open.Item,
        k.S₀.frame.outerReading = A ++ (k.S₀.blK k.pl k.s).map Sum.inl ++ B ∧
        itemLegs B ++ itemLegs A = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++ k.S₀.blP k.pl k.s w L) ∧
      ∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map st.ltr)
          ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ) →
        k.S₀.outerMap ((itemLegs k.S₀.frame.outerReading).map ℓ) =
          contentMap K r (r.slW (e y).val).2.2
            ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ) := by
  have hk0 := SLCase.Valid.S₀_eq h
  obtain ⟨hS, -, -, -, hU⟩ := SLCase.Valid.base h
  have inv₁ := SLCase.Valid.stateInv hu hp spot hb move hcd h
  have hW := BLBase.memW_outer hWo
  obtain ⟨cyc, -⟩ := inv₁.white_face hW
  -- the outer face of the record
  obtain ⟨outer, inner, hfaces, ⟨ds₀, hp₀, hmO⟩, -⟩ := hd.2.1.2.2.2.2.2.2.2
  have hds : ds₀ = ds := by
    rw [hp] at hp₀; simp only [List.cons.injEq, Piece.face.injEq, and_true] at hp₀; exact hp₀.symm
  subst hds
  have hfO : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
  have hpS : k.S₀.pieces = [Piece.face (ds₀.drop (blTurn (st.S.right y) ds₀) ++ ds₀.take (blTurn (st.S.right y) ds₀))] := by
    rw [hk0, blNorm_pieces_lift, hp, pieces_rotateBy_face]
  have hW₀ : k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L =
      ds₀.drop (blTurn (st.S.right y) ds₀) ++ ds₀.take (blTurn (st.S.right y) ds₀) := by
    rw [hpS] at hWo; simpa using hWo
  have hrot : ∃ j, k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L = ds₀.rotate j := by
    refine ⟨blTurn (st.S.right y) ds₀, ?_⟩
    rw [hW₀, List.rotate_eq_drop_append_take]
    unfold blTurn; split
    · exact (List.idxOf_lt_length_of_mem ‹_›).le
    · omega
  have hfr : ∀ z, k.S₀.fringes z = st.fringes z := by intro z; rw [hk0]; rfl
  have hsegI : ∀ z, itemLegs (k.S₀.seg z) = itemLegs (st.seg z) := by
    intro z; rw [hk0]; exact itemLegs_liftSeg st c z
  have hchI : ∀ (p : D) (M : List D), itemLegs (k.S₀.deco.chain p M) = itemLegs (st.deco.chain p M) := by
    intro p M; rw [hk0]; exact itemLegs_chain_withSeg st.deco c M p
  obtain ⟨hslW, p1, p2, p3, p4, p5, -, -, -, -⟩ :=
    sl_W_core hd hrun hs hS hU hfr hsegI hchI cyc hfO hmO hrot
  refine ⟨p1, p2, p3, p4, p5, ?_, fun ℓ hv => ?_⟩
  · -- the outer reading from the mark
    obtain ⟨r₁, -⟩ := dat.bl_readings inv₁ (Kt := Kt) cyc
    set X := k.S₀.deco.chain (k.S₀.blR k.pl k.s) (w :: L) ++
      (k.S₀.deco.fringeLegs (k.S₀.S.right (k.S₀.blR k.pl k.s))).map Sum.inl with hXdef
    set Y := k.S₀.seg (k.S₀.blH k.pl k.s) with hYdef
    have h₁ : k.S₀.deco.pieceReading (Piece.face (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L)) =
        X ++ (k.S₀.blK k.pl k.s).map Sum.inl ++ Y := by
      simp only [Deco.pieceReading]
      rw [r₁, dat.seg_u_legs inv₁ k.move₁.2.1]
      simp only [OState.blK, List.map_append, List.append_assoc]
      rfl
    rcases inv₁.pieces_shape with ⟨P, hP, hm₁, -⟩ | ⟨P₁, P₂, hP, -, -⟩
    · have eP : P = Piece.face (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) := by
        rw [hP] at hWo; exact (List.mem_singleton.mp hWo).symm
      subst eP
      have hmXY : Sum.inr markOne ∈ X ++ Y := by
        rw [h₁] at hm₁
        rcases List.mem_append.mp hm₁ with h' | h'
        · rcases List.mem_append.mp h' with h'' | h''
          · exact List.mem_append_left _ h''
          · exact absurd h'' (inr_not_mem_map_inl _ _)
        · exact List.mem_append_right _ h'
      obtain ⟨A, B, eAB, eBA⟩ := afterMark_block X ((k.S₀.blK k.pl k.s).map Sum.inl) Y markOne hmXY
        (inr_not_mem_map_inl _ _)
      refine ⟨A, B, ?_, ?_⟩
      · rw [Frame.outerReading_one (fr := k.S₀.frame) hP, ← eAB, ← h₁]; rfl
      · rw [← Decision.Even.Open.itemLegs_append, eBA, Decision.Even.Open.itemLegs_append, hXdef,
          Decision.Even.Open.itemLegs_append, itemLegs_map_inl]
        rfl
    · rw [hpS] at hP; simp at hP
  · have hκ := fun (κ : ℕ → ℕ) => outerVal_of_pieces Kt k.S₀ hpS κ ℓ
    have hst := OState.openInv_liftAt hu hp spot
    have mv := spot.leafAt hu move hcd
    have hb' : (st.liftAt c).C.faceColour (blE (st.liftAt c).S y k.s) = true := by
      rw [mv.colour_blE (st.liftAt c).C k.s]; exact hb
    have hnorm : k.S₀.frame.outerVal Kt (fun _ => 0) ℓ = st.frame.outerVal Kt (fun _ => 0) ℓ := by
      rw [hk0]
      unfold OState.blNorm
      rw [outerVal_rotatePieces (hst.inv.blMid hb') (blTurn ((st.liftAt c).S.right y)) (fun _ => 0) ℓ]
      exact outerVal_liftAt hu hp spot (fun _ => 0) ℓ
    rw [← hκ (fun _ => 0), hnorm, outerVal_of_pieces Kt st hp (fun _ => 0) ℓ, hslW]
    obtain ⟨-, j', t, -, hrd, hR⟩ := hmO
    have hrd' : st.frame.outerReading = _ := hrd
    rw [hrd', ← List.map_rotate, itemLegs_map_inl, List.map_rotate]
    rw [hslW] at hv
    exact hR _ hv

end Outer

section Tgt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- **The face `W` of the shaded doubled leaf, outer, on the record, with its items**: the conclusions of `sl_W_core`
for the outer face. -/
theorem sl_W_core_outer (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {y : D}
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D} (h : SLCase.Valid Kt st c y k) {w : D} {L : List D}
    (hWo : Piece.face (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) ∈ k.S₀.pieces) :
    readingLegs r.program nm (r.slA (e y).val) =
        intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s))) ∧
      readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
        k.S₀.blK k.pl k.s ∧
      readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ∧
      readingLegs r.program nm (r.slRho (e y).val) ++ readingLegs r.program nm (r.slA (e y).val) =
        k.S₀.blP k.pl k.s w L ∧
      (readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).rotate
          (sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val)) =
        k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++ k.S₀.blP k.pl k.s w L ∧
      (∀ it ∈ r.slRho (e y).val ++ r.slA (e y).val ++ r.slSegU (e y).val ++ r.slBs (e y).val ++
        r.slSegR (e y).val ++ r.slY₀ (e y).val, it ∈ r.allItems) ∧
      r.slW (e y).val ∈ r.faces ∧
      ∃ T : List RItem, Record.faceReading (r.slW (e y).val) = r.slY₀ (e y).val ++ T ∧
        T ++ r.slY₀ (e y).val = r.slA (e y).val ++ (r.slSegU (e y).val ++ r.slBs (e y).val) ++
          r.slSegR (e y).val ++ r.slRho (e y).val := by
  have hk0 := SLCase.Valid.S₀_eq h
  obtain ⟨hS, -, -, -, hU⟩ := SLCase.Valid.base h
  have inv₁ := SLCase.Valid.stateInv hu hp spot hb move hcd h
  have hW := BLBase.memW_outer hWo
  obtain ⟨cyc, -⟩ := inv₁.white_face hW
  -- the outer face of the record
  obtain ⟨outer, inner, hfaces, ⟨ds₀, hp₀, hmO⟩, -⟩ := hd.2.1.2.2.2.2.2.2.2
  have hds : ds₀ = ds := by
    rw [hp] at hp₀; simp only [List.cons.injEq, Piece.face.injEq, and_true] at hp₀; exact hp₀.symm
  subst hds
  have hfO : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
  have hpS : k.S₀.pieces = [Piece.face (ds₀.drop (blTurn (st.S.right y) ds₀) ++ ds₀.take (blTurn (st.S.right y) ds₀))] := by
    rw [hk0, blNorm_pieces_lift, hp, pieces_rotateBy_face]
  have hW₀ : k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L =
      ds₀.drop (blTurn (st.S.right y) ds₀) ++ ds₀.take (blTurn (st.S.right y) ds₀) := by
    rw [hpS] at hWo; simpa using hWo
  have hrot : ∃ j, k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L = ds₀.rotate j := by
    refine ⟨blTurn (st.S.right y) ds₀, ?_⟩
    rw [hW₀, List.rotate_eq_drop_append_take]
    unfold blTurn; split
    · exact (List.idxOf_lt_length_of_mem ‹_›).le
    · omega
  have hfr : ∀ z, k.S₀.fringes z = st.fringes z := by intro z; rw [hk0]; rfl
  have hsegI : ∀ z, itemLegs (k.S₀.seg z) = itemLegs (st.seg z) := by
    intro z; rw [hk0]; exact itemLegs_liftSeg st c z
  have hchI : ∀ (p : D) (M : List D), itemLegs (k.S₀.deco.chain p M) = itemLegs (st.deco.chain p M) := by
    intro p M; rw [hk0]; exact itemLegs_chain_withSeg st.deco c M p
  obtain ⟨-, p1, p2, p3, p4, p5, hmem, hfW, hsplit, -⟩ :=
    sl_W_core hd hrun hs hS hU hfr hsegI hchI cyc hfO hmO hrot
  exact ⟨p1, p2, p3, p4, p5, hmem, hfW, hsplit⟩

/-- **The content of `W` on the program of the move, by its parts**, from the items of `W`: the target of the content
is the string of the items after `L d` and a word `Z`, which followed by that string is the string of `A`, of `S_u B`,
of `S_h` and of `ρ`; the nodes lie below the program of the move. -/
theorem sl_W_tgt_of (hK : K.DetachedLocal) (hrun : RunInv K r) (hs : StageInv K letters r) {y : D}
    (hmem : ∀ it ∈ r.slRho (e y).val ++ r.slA (e y).val ++ r.slSegU (e y).val ++ r.slBs (e y).val ++
      r.slSegR (e y).val ++ r.slY₀ (e y).val, it ∈ r.allItems)
    (hfW : r.slW (e y).val ∈ r.faces) {T : List RItem}
    (hT₁ : Record.faceReading (r.slW (e y).val) = r.slY₀ (e y).val ++ T)
    (hT₂ : T ++ r.slY₀ (e y).val = r.slA (e y).val ++ (r.slSegU (e y).val ++ r.slBs (e y).val) ++
      r.slSegR (e y).val ++ r.slRho (e y).val) :
    ∃ Z : Word,
      (nodeValue K { r with program := r.slProgram (e y).val } (r.slFormOf (r.slW (e y).val).2.2).node).tgt =
        itemsString (r.slProgram (e y).val) ((r.slY₀ (e y).val).map r.slItemFlag) ++ Z ∧
      Z ++ itemsString (r.slProgram (e y).val) ((r.slY₀ (e y).val).map r.slItemFlag) =
        itemsString (r.slProgram (e y).val) ((r.slA (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slSegR (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slRho (e y).val).map r.slItemFlag) ∧
      ∀ x ∈ (r.slY₀ (e y).val).map r.slItemFlag ++ (r.slA (e y).val).map r.slItemFlag ++
          (r.slSegR (e y).val).map r.slItemFlag ++ (r.slRho (e y).val).map r.slItemFlag ++
          (r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag, x.1 < (r.slProgram (e y).val).length := by
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hrun (e y).val
  have hnode : ∀ it ∈ r.allItems, (r.slItemFlag it).1 < r.program.length := by
    intro it hit
    have h' : (r.slItemFlag it).1 = it.node := by unfold Record.slItemFlag; split <;> rfl
    rw [h']
    obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp (hrun.itemsOfTrees it hit)
    rw [RTree.ritems_eq] at hti
    obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.mp hti
    rcases z with it' | c
    · simp only [Sum.getLeft?_inl, Option.some.injEq] at hz'
      subst hz'
      exact (RTree.citems_facts t (hrun.treesBelow t ht) _ hz).2
    · simp at hz'
  have hfr : ∀ it ∈ Record.faceReading (r.slW (e y).val), it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨_, hfW, by
      unfold Record.faceReading at hit
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hit
      exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mp hl, hil⟩⟩
  have hT : ∀ it ∈ T, it ∈ r.allItems := fun it hit => hfr it (by rw [hT₁]; exact List.mem_append_right _ hit)
  -- the target of the content on the program of the move
  have hval : nodeValue K { r with program := r.slProgram (e y).val } (r.slFormOf (r.slW (e y).val).2.2).node =
      nodeValue K r (r.slW (e y).val).2.2 := by
    rw [Record.slFormOf_node]
    by_cases hi : (r.slW (e y).val).2.2 < r.exprs.length
    · exact nodeValue_extend hK ⟨⟨more, hmore⟩, ⟨[], by simp⟩⟩ hs.backward hs.exprsBelow _ hi
    · unfold nodeValue
      rw [List.getD_eq_default _ _ (by rw [length_valuesFrom]; simp; omega),
        List.getD_eq_default _ _ (by rw [length_valuesFrom]; simp; omega)]
  have hstr : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) →
      itemsString (r.slProgram (e y).val) (l.map r.slItemFlag) = l.flatMap r.itemWord := by
    intro l hl
    rw [hmore, itemsString_grow r.program more _ (fun x hx => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx; exact hnode it (hl it hit)), itemsString_slItemFlag]
  refine ⟨itemsString (r.slProgram (e y).val) (T.map r.slItemFlag), ?_, ?_, ?_⟩
  · rw [hval, hs.contentWord _ hfW, hT₁, List.flatMap_append,
      ← hstr _ (fun it hit => hmem it (by simp [hit])), ← hstr _ hT]
  · rw [← itemsString_append', ← List.map_append, hT₂]
    simp only [List.map_append, itemsString_append', List.append_assoc]
  · intro x hx
    rw [hmore, List.length_append]
    have : ∃ it ∈ r.allItems, x = r.slItemFlag it := by
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ((((⟨it, hit, rfl⟩ | ⟨it, hit, rfl⟩) | ⟨it, hit, rfl⟩) | ⟨it, hit, rfl⟩) | ⟨it, hit, rfl⟩) <;>
        exact ⟨it, hmem it (by simp at hit ⊢; tauto), rfl⟩
    obtain ⟨it, hit, rfl⟩ := this
    have := hnode it hit
    omega


theorem sl_W_tgt_outer (hK : K.DetachedLocal) (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hrun : RunInv K r) (hs : StageInv K letters r) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
    (spot : LiftSpot st ds c) {y : D} (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D}
    (h : SLCase.Valid Kt st c y k) {w : D} {L : List D}
    (hWo : Piece.face (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) ∈ k.S₀.pieces) :
    ∃ Z : Word,
      (nodeValue K { r with program := r.slProgram (e y).val } (r.slFormOf (r.slW (e y).val).2.2).node).tgt =
        itemsString (r.slProgram (e y).val) ((r.slY₀ (e y).val).map r.slItemFlag) ++ Z ∧
      Z ++ itemsString (r.slProgram (e y).val) ((r.slY₀ (e y).val).map r.slItemFlag) =
        itemsString (r.slProgram (e y).val) ((r.slA (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slSegR (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slRho (e y).val).map r.slItemFlag) ∧
      ∀ x ∈ (r.slY₀ (e y).val).map r.slItemFlag ++ (r.slA (e y).val).map r.slItemFlag ++
          (r.slSegR (e y).val).map r.slItemFlag ++ (r.slRho (e y).val).map r.slItemFlag ++
          (r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag, x.1 < (r.slProgram (e y).val).length := by
  obtain ⟨-, -, -, -, -, hmem, hfW, T, hT₁, hT₂⟩ := sl_W_core_outer hd hu hrun hs hp spot hb move hcd h hWo
  exact sl_W_tgt_of hK hrun hs hmem hfW hT₁ hT₂

end Tgt

/-! ## A face of two darts -/

section Pair

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **A face of the record matched with a face of two darts `a`, `b` of the state**, listed to end at `b`: its two
entries, of `a` and of `b`, read their own items and start with the items of the stretches on their edges. -/
theorem face_endAt_pair (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {ds₀ : List Dt} {R₀ : List ℕ → ℂ} {rd₀ : List SymPlGH.Decision.Even.Open.Item}
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f ds₀ R₀ rd₀) {a b : Dt} (hW : ∃ j, [a, b] = ds₀.rotate j) :
    ∃ eB eA : List RItem,
      (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1 = [eB, eA] ∧
      st.deco.entry a b = (readingLegs r.program nm eB).map Sum.inl ∧
      st.deco.entry b a = (readingLegs r.program nm eA).map Sum.inl ∧
      r.stretchItems (e (st.S.right a)).val <+: eB ∧ r.stretchItems (e (st.S.right b)).val <+: eA ∧
      r.faces.getD (faceOf r (e b).val) ([], [], 0) = f ∧ (e b).val ∈ f.1 := by
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hndf : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hbw : b ∈ ds₀ := by
    obtain ⟨j, hj⟩ := hW
    exact List.mem_rotate.mp (by rw [← hj]; simp)
  have hbi : (e b).val ∈ f.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hbw
    exact mem_face_of_dartsOf e hbw
  obtain ⟨hget, -⟩ := faceOf_getD hI.facesNodup.1 hf hbi
  rw [hget]
  set g := endAt r.program f (e b).val with hg
  obtain ⟨hD, hent⟩ := dartsOf_endAt hm hlt hndf hlen r.program (Wds := [a, b]) (x := b) hW (by simp)
  have hz : ([a, b] : List Dt).zip (([a, b] : List Dt).rotate (([a, b] : List Dt).length - 1)) = [(a, b), (b, a)] := rfl
  rw [hz] at hent
  generalize hX : g.2.1 = X at hent
  rcases hent with _ | ⟨h₁, hent⟩
  rcases hent with _ | ⟨h₂, hent⟩
  rcases hent with _ | _
  rename_i eB eA
  have hg1 : g.1 = [(e a).val, (e b).val] := by
    rw [← dartsOf_val_norm e g.1 (fun i hi => hlt i (List.mem_rotate.mp hi)), hD]; rfl
  have hzip : ∀ p ∈ g.1.zip g.2.1, p ∈ f.1.zip f.2.1 := by
    intro p hp
    have : g.1.zip g.2.1 = (f.1.zip f.2.1).rotate (f.1.idxOf (e b).val + 1) := zip_rotate hlen.symm _
    rw [this] at hp
    exact List.mem_rotate.mp hp
  have hR : ∀ z, (e (st.S.right z)).val = r.graph.right.getD (e z).val 0 := fun z => hd.2.1.2.1 z
  have pB := hI.entriesStart f hf ((e a).val, eB) (hzip _ (by rw [hg1, hX]; simp))
  have pA := hI.entriesStart f hf ((e b).val, eA) (hzip _ (by rw [hg1, hX]; simp))
  rw [← hR] at pB pA
  exact ⟨eB, eA, rfl, h₁, h₂, pB, pA, rfl, hbi⟩

end Pair

end SymPlGH.Paper.Section14Record
