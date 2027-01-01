module

public import SymPlGH.Paper.Section14OpenUnmarkedM2
public import SymPlGH.Decision.Even.Open.StateM2Regions

/-!
# The entries of the state after the contraction (Lemma 14.8)

The state after the contraction on the unmarked state is the strip of the library's state after M2 of the lift
(`m2_unmarked`). Its entry at a dart, with the dart before it, is the entry of the decorations after M2 at their
original addresses with the marks erased (`m2Strip_entry`); the decorations of the lift are those of the state with the
two marks put into one white corner, so with the marks erased they read the state's entries
(`filter_entry_withSeg`). Together with the change of the decorations at M2 (`M2Change`) this gives the entries of every
dart after the contraction in terms of the state before it: kept away from `a`, `h` and `rg`
(`m2Strip_entry_same`), with the block of the new legs in the entry of `ra` (`m2Strip_entry_ra`), and the merged
entry at the dart after the removed darts of the white face of `z` (`m2Strip_entry_rg`, `m2Strip_entry_hrg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The marks erased from a list of legs and the rest. -/
theorem filter_notMark_append_inl (a : List ℕ) (l : List Item) :
    (a.map Sum.inl ++ l).filter notMark = a.map Sum.inl ++ l.filter notMark := by
  rw [List.filter_append, filter_notMark_map_inl]

/-- **The entry of the state after the contraction**, at original addresses, with the marks erased. -/
theorem m2Strip_entry (Kt : OpenKit) (L : OState D) (d : D) (move : M2At L.S L.markedP d) (yf ys : List ℕ)
    (y y' : (move.cut L.C).Dart) :
    ((L.m2Next Kt d move yf ys).strip).deco.entry y y' =
      ((L.m2Deco d yf ys).entry ((move.cut L.C).flag y) ((move.cut L.C).flag y')).filter notMark := by
  have hm : ∀ e, (move.cut L.C).flag ((move.cut L.C).map.right e) = (L.m2Deco d yf ys).right ((move.cut L.C).flag e) :=
    L.onCut_mate (move.cut L.C) (L.m2Data Kt d move yf ys) rfl
  show (((L.m2Next Kt d move yf ys).deco).stripSeg).entry y y' = _
  rw [OState.m2Next, OState.onCut_deco]
  simp only [Deco.entry, Deco.stripSeg, Deco.comap, Deco.fringeLegs, Function.comp_apply, hm,
    filter_notMark_append_inl]
  rfl

/-- **Entries of decorations with the contents of one corner changed by marks**: with the marks erased, the entry is
that of the old decorations with the marks erased. -/
theorem filter_entry_withSeg (dc : Deco D) (c : D) (w w' : D) :
    ((dc.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: dc.seg c)).entry w w').filter notMark =
      (dc.entry w w').filter notMark := by
  simp only [Deco.entry, Deco.withSeg, Deco.fringeLegs, filter_notMark_append_inl]
  congr 1
  by_cases h : dc.right w' = c
  · rw [h, Function.update_self]
    simp [notMark]
  · rw [Function.update_of_ne h]

/-- The contents of the corners of the lift, with the marks erased, are those of the state with the marks erased. -/
theorem liftSeg_filter (st : OState D) (c x : D) :
    ((st.liftSeg c) x).filter notMark = (st.seg x).filter notMark := by
  unfold OState.liftSeg
  by_cases h : x = c
  · subst h
    rw [Function.update_self]
    simp [notMark]
  · rw [Function.update_of_ne h]

/-- The decorations of the normal form for M2 of the lift are those of the lift. -/
theorem m2Norm_liftAt_deco (st : OState D) (c d : D) :
    ((st.liftAt c).m2Norm d).deco = st.deco.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) := rfl

theorem m2Norm_liftAt_seg (st : OState D) (c d : D) : ((st.liftAt c).m2Norm d).seg = st.liftSeg c := rfl

theorem m2Norm_liftAt_fringes (st : OState D) (c d : D) : ((st.liftAt c).m2Norm d).fringes = st.fringes := rfl

/-- **The merged white corner of M2 of the lift with the marks erased**: the corners `b`, `c` and `rg` of the state
with the legs of the interval between them. -/
theorem m2Sm_liftAt_filter (st : OState D) (c d : D) :
    (((st.liftAt c).m2Norm d).m2Sm d).filter notMark =
      (st.seg (st.S.right d)).filter notMark ++ (st.deco.fringeLegs (st.S.right d)).map Sum.inl ++
        (st.seg (st.S.left d)).filter notMark ++ (st.deco.fringeLegs (st.S.left d)).map Sum.inl ++
          (st.seg (((st.liftAt c).m2Norm d).m2rg d)).filter notMark := by
  simp only [OState.m2Sm, List.filter_append, filter_notMark_map_inl, m2Norm_liftAt_seg, liftSeg_filter]
  rfl

end SymPlGH.Paper.Section14Record
