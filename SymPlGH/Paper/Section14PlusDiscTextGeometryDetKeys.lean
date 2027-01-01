module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryTreeSplit
public import SymPlGH.Paper.Section14RecordPlusEvalTreeProgramKit

/-!
# The keys of the disc of a detached tree, subtree by subtree (Lemma 14.36)

The entries of the disc of a detached tree (`Record.detTreeE`) are read from the top down: a subtree stands at a
position of the disc (its prefix), at a leaf of `D⁺`, with the positions `G` of its front to be kept open and a counter
of local tensors. We keep a stack of subtrees with these data (`DItem`); one step takes the subtree on top, writes the
keys of the wraps at its root (the blocks of the string of a crossing, or of the last crossing absorbed by a listed
readout) and puts its subtrees back (`dStepItem`, `dStep`). The keys written and the keys of the subtrees on the stack
are always the keys of the disc (`dStep_inv`); every step lowers a weight of the stack (`dStep_weight`), so that
`(|ws| + 3) |code|` steps empty it (`dStep_iterate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- The data of a subtree on the stack: its prefix, its leaf, the positions of its front kept open, its counter. -/
abbrev DAttr := List Step × ℕ × List ℕ × ℕ

/-- A subtree on the stack, with its data. -/
abbrev DItem := RTree × DAttr

/-- Lists of keys. -/
abbrev KeyList := List (List Step × OccKey)

theorem prefK_append (p q : List Step) (ks : KeyList) : prefK p (prefK q ks) = prefK (p ++ q) ks := by
  simp [prefK, List.map_map, Function.comp_def, List.append_assoc]

theorem prefK_nil (ks : KeyList) : prefK [] ks = ks := by simp [prefK]

theorem prefK_app (p : List Step) (ks ls : KeyList) : prefK p (ks ++ ls) = prefK p ks ++ prefK p ls := by
  simp [prefK]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (i : ℕ) (s : Bool)

/-- The counter the map of a subtree leaves. -/
def Record.dCnt (t : RTree) (c : ℕ) : ℕ :=
  ((Cat.treeMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) i s t c).map
    Prod.snd).getD 0

/-- The number of the leaves of the map of a subtree. -/
def Record.dLc (t : RTree) (c : ℕ) : ℕ :=
  ((Cat.treeMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) i s t c).map
    fun y => leafCount y.1).getD 0

/-- **The keys of a subtree on the stack**: the keys of its disc, under its prefix. -/
def Record.dItemKeys (it : DItem) : KeyList :=
  prefK it.2.1 (geomKeys (Record.detTreeE Cat K r i s it.1 it.2.2.2.2 it.2.2.1 it.2.2.2.1))

/-- **One subtree taken from the stack**: the keys at its root, and its subtrees with their data. -/
def Record.dStepItem (t : RTree) (a : DAttr) : KeyList × List DItem :=
  let pre := a.1
  let o := a.2.1
  let G := a.2.2.1
  let j := a.2.2.2
  let c := t.code
  if c.headD 4 = 0 then
    if c.getD 1 0 = 0 then ([], [])
    else if c.getD 1 0 = 1 then ([], [(eqFirst t, a)])
    else
      ([], [(eqRest t, (pre ++ [Step.compR, Step.tens_l], o + 6, G, Record.dCnt Cat K r i s (eqFirst t) (j + 1))),
        (eqFirst t, (pre ++ [Step.compR, Step.tens_r, Step.tens_l],
          o + 6 + Record.dLc Cat K r i s (eqRest t) (Record.dCnt Cat K r i s (eqFirst t) (j + 1)),
          innerGaps (dualItemsLen Cat r.program (eqRest t).items) G, j + 1))])
  else if c.headD 4 = 1 then
    let p := c.getD 2 0
    let b := !decide (c.getD 3 0 = 1)
    let cuts := wrapCuts (oflat Cat r.program p b).length (dualItemsLen Cat r.program (crossChild t).items) G
    (prefK pre (geomKeys (crossWrapsE Cat r (o + 1) p b cuts)),
      [(crossChild t, (pre ++ p36WrapSteps (refsCut Cat r.program (p + 1) p b cuts).length, o + 16,
        innerGaps (oflat Cat r.program p b).length G, j))])
  else if c.headD 4 = 2 then
    if c.getD 4 0 = 0 then ([], [])
    else
      match readoutSplit r.program (c.getD 3 0) with
      | some xz =>
          let cuts := wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length G
          (prefK pre (geomKeys (crossWrapsE Cat r (o + 1) xz.1 true cuts)),
            [(.readout (c.getD 1 0) (c.getD 2 0) xz.2 (c.getD 4 0 - 1),
              (pre ++ p36WrapSteps (refsCut Cat r.program (xz.1 + 1) xz.1 true cuts).length, o + 16,
                innerGaps (oflat Cat r.program xz.1 true).length G, j))])
      | none => ([], [])
  else ([], [])

/-- **The keys of a subtree are those written at its root and those of the subtrees put back.** -/
theorem Record.dItemKeys_step (t : RTree) (a : DAttr) :
    Record.dItemKeys Cat K r i s (t, a) =
      (Record.dStepItem Cat K r i s t a).1 ++ (Record.dStepItem Cat K r i s t a).2.flatMap (Record.dItemKeys Cat K r i s) := by
  obtain ⟨pre, o, G, j⟩ := a
  rcases t with cs | ⟨key, p, inv, ch⟩ | ⟨key, k, p, d⟩ | x
  · rcases cs with _ | ⟨t, _ | ⟨u, more⟩⟩
    · simp [Record.dItemKeys, Record.dStepItem, RTree.code, RForest.length, Record.detTreeE, Record.detForestE,
        geomKeys, prefK]
    · simp [Record.dItemKeys, Record.dStepItem, RTree.code, RForest.length, Record.detTreeE, Record.detForestE,
        eqFirst]
    · have h1 : (RTree.equality (.cons t (.cons u more))).code.headD 4 = 0 := by simp [RTree.code]
      have h2 : (RTree.equality (.cons t (.cons u more))).code.getD 1 0 = more.length + 2 := by
        simp [RTree.code, RForest.length]
      simp only [Record.dStepItem, h1, h2, ite_true, show more.length + 2 ≠ 0 by omega,
        show more.length + 2 ≠ 1 by omega, ite_false, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      simp only [Record.dItemKeys, eqFirst, eqRest]
      rw [Record.detTreeE, Record.detForestE, geomKeys_append, geomKeys_prefE, geomKeys_prefE, prefK_app,
        prefK_append, prefK_append]
      all_goals first | rfl | (intro h; cases h)
  · have h1 : (RTree.crossing key p inv ch).code.headD 4 = 1 := by simp [RTree.code]
    have hinv : (!decide ((RTree.crossing key p inv ch).code.getD 3 0 = 1)) = !inv := by
      cases inv <;> simp [RTree.code]
    have hp : (RTree.crossing key p inv ch).code.getD 2 0 = p := by simp [RTree.code]
    simp only [Record.dStepItem, h1, show (1 : ℕ) ≠ 0 by omega, ite_false, ite_true, hinv, hp, crossChild,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [Record.dItemKeys]
    rw [Record.detTreeE, geomKeys_append, geomKeys_prefE, prefK_app, prefK_append]
  · have h1 : (RTree.readout key k p d).code.headD 4 = 2 := by simp [RTree.code]
    have hd : (RTree.readout key k p d).code.getD 4 0 = d := by simp [RTree.code]
    have hp : (RTree.readout key k p d).code.getD 3 0 = p := by simp [RTree.code]
    have hk : (RTree.readout key k p d).code.getD 2 0 = k := by simp [RTree.code]
    have hkey : (RTree.readout key k p d).code.getD 1 0 = key := by simp [RTree.code]
    simp only [Record.dStepItem, h1, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true, hd,
      hp, hk, hkey]
    rcases d with _ | d
    · simp [Record.dItemKeys, Record.detTreeE, Record.detReadE, geomKeys, prefK]
    · simp only [show d + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
      simp only [Record.dItemKeys, Record.detTreeE, Record.detReadE]
      cases hs : readoutSplit r.program p with
      | none => simp [geomKeys, prefK]
      | some xz =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [geomKeys_append, geomKeys_prefE, prefK_app, prefK_append]
          rfl
  · simp [Record.dItemKeys, Record.dStepItem, RTree.code, Record.detTreeE, geomKeys, prefK]

/-! ## The stack -/

/-- **One step**: the subtree on top taken, its keys written, its subtrees put back. -/
def Record.dStep (st : List DItem × KeyList) : List DItem × KeyList :=
  match st.1 with
  | [] => st
  | it :: stk => ((Record.dStepItem Cat K r i s it.1 it.2).2 ++ stk, st.2 ++ (Record.dStepItem Cat K r i s it.1 it.2).1)

/-- The keys written and the keys of the subtrees on the stack. -/
def Record.dTotal (st : List DItem × KeyList) : KeyList := st.2 ++ st.1.flatMap (Record.dItemKeys Cat K r i s)

theorem Record.dStep_inv (st : List DItem × KeyList) :
    Record.dTotal Cat K r i s (Record.dStep Cat K r i s st) = Record.dTotal Cat K r i s st := by
  obtain ⟨stk, out⟩ := st
  rcases stk with _ | ⟨⟨t, a⟩, stk⟩
  · rfl
  · simp only [Record.dStep, Record.dTotal, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rw [Record.dItemKeys_step Cat K r i s t a, List.append_assoc]

theorem Record.dStep_iter_inv (st : List DItem × KeyList) : ∀ n : ℕ,
    Record.dTotal Cat K r i s ((Record.dStep Cat K r i s)^[n] st) = Record.dTotal Cat K r i s st
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', Record.dStep_inv, Record.dStep_iter_inv st n]

/-! ## The weight of the stack -/

mutual
/-- The weight of a subtree: every node and every further leg, a listed readout by the crossings it may still
absorb. -/
def dWeightT (L : ℕ) : RTree → ℕ
  | .equality cs => 1 + dWeightF L cs
  | .crossing _ _ _ c => 1 + dWeightT L c
  | .readout _ _ p d => min d (min p L + 1) + 1
  | .corner _ => 1

/-- The weight of a forest. -/
def dWeightF (L : ℕ) : RForest → ℕ
  | .nil => 0
  | .cons t rest => dWeightT L t + 1 + dWeightF L rest
end

mutual
theorem dWeightT_le (L : ℕ) : ∀ t : RTree, dWeightT L t + 1 ≤ (L + 3) * t.code.length
  | .equality cs => by
      have := dWeightF_le L cs
      simp only [dWeightT, RTree.code, List.length_cons]
      nlinarith
  | .crossing _ _ _ c => by
      have := dWeightT_le L c
      simp only [dWeightT, RTree.code, List.length_cons]
      nlinarith
  | .readout _ _ p d => by
      simp only [dWeightT, RTree.code, List.length_cons, List.length_nil]
      have : min d (min p L + 1) ≤ L + 1 := (min_le_right _ _).trans (by omega)
      nlinarith
  | .corner _ => by simp only [dWeightT, RTree.code, List.length_cons, List.length_nil]; nlinarith

theorem dWeightF_le (L : ℕ) : ∀ cs : RForest, dWeightF L cs ≤ (L + 3) * cs.code.length
  | .nil => by simp [dWeightF]
  | .cons t rest => by
      have h1 := dWeightT_le L t
      have h2 := dWeightF_le L rest
      simp only [dWeightF, RForest.code, List.length_append]
      nlinarith
end

/-- The weight of a stack. -/
def dWeight (L : ℕ) (stk : List DItem) : ℕ := (stk.map fun it => dWeightT L it.1).sum

theorem Record.dStep_weight (hb : Backward r.program) (it : DItem) (stk : List DItem) (out : KeyList) :
    dWeight r.program.length (Record.dStep Cat K r i s (it :: stk, out)).1 < dWeight r.program.length (it :: stk) := by
  obtain ⟨t, a⟩ := it
  obtain ⟨pre, o, G, j⟩ := a
  simp only [Record.dStep, dWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  suffices h : ((Record.dStepItem Cat K r i s t (pre, o, G, j)).2.map fun it => dWeightT r.program.length it.1).sum <
      dWeightT r.program.length t by omega
  rcases t with cs | ⟨key, p, inv, ch⟩ | ⟨key, k, p, d⟩ | x
  · rcases cs with _ | ⟨t, _ | ⟨u, more⟩⟩
    · simp [Record.dStepItem, RTree.code, RForest.length, dWeightT]
    · simp [Record.dStepItem, RTree.code, RForest.length, dWeightT, dWeightF, eqFirst]; omega
    · have h1 : (RTree.equality (.cons t (.cons u more))).code.headD 4 = 0 := by simp [RTree.code]
      have h2 : (RTree.equality (.cons t (.cons u more))).code.getD 1 0 = more.length + 2 := by
        simp [RTree.code, RForest.length]
      simp only [Record.dStepItem, h1, h2, ite_true, show more.length + 2 ≠ 0 by omega,
        show more.length + 2 ≠ 1 by omega, ite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        eqFirst, eqRest, dWeightT, dWeightF]
      omega
  · simp [Record.dStepItem, RTree.code, crossChild, dWeightT]
  · have h1 : (RTree.readout key k p d).code.headD 4 = 2 := by simp [RTree.code]
    have hd : (RTree.readout key k p d).code.getD 4 0 = d := by simp [RTree.code]
    have hp : (RTree.readout key k p d).code.getD 3 0 = p := by simp [RTree.code]
    simp only [Record.dStepItem, h1, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true, hd, hp]
    rcases d with _ | d
    · simp [dWeightT]
    · simp only [show d + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
      cases hs : readoutSplit r.program p with
      | none => simp [dWeightT]
      | some xz =>
          obtain ⟨h3, h4⟩ := readoutSplit_lt_backward r.program hb hs
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dWeightT]
          omega
  · simp [Record.dStepItem, RTree.code, dWeightT]

theorem Record.dStep_nil (out : KeyList) : Record.dStep Cat K r i s ([], out) = ([], out) := rfl

/-- **Enough steps empty the stack.** -/
theorem Record.dStep_iterate (hb : Backward r.program) : ∀ (n : ℕ) (st : List DItem × KeyList),
    dWeight r.program.length st.1 ≤ n → ((Record.dStep Cat K r i s)^[n] st).1 = []
  | 0, st, h => by
      rcases st with ⟨_ | ⟨it, stk⟩, out⟩
      · rfl
      · have : 0 < dWeight r.program.length (it :: stk) := by
          obtain ⟨t, a⟩ := it
          have : 1 ≤ dWeightT r.program.length t := by
            rcases t with cs | _ | _ | _ <;> simp [dWeightT]
          simp only [dWeight, List.map_cons, List.sum_cons]
          omega
        simp at h; omega
  | n + 1, st, h => by
      rw [Function.iterate_succ_apply]
      rcases st with ⟨_ | ⟨it, stk⟩, out⟩
      · rw [Record.dStep_nil]
        induction n with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply, Record.dStep_nil]; exact ih (by simp [dWeight])
      · apply Record.dStep_iterate hb n
        have := Record.dStep_weight Cat K r i s hb it stk out
        change dWeight _ (it :: stk) ≤ n + 1 at h
        omega

/-- **The keys of the disc of a detached tree**, from the steps on the stack of its root. -/
theorem Record.detKeys_iterate (hb : Backward r.program) (t : RTree) (a : DAttr) (n : ℕ)
    (hn : (r.program.length + 3) * t.code.length ≤ n) :
    ((Record.dStep Cat K r i s)^[n] ([(t, a)], [])).2 = Record.dItemKeys Cat K r i s (t, a) := by
  have h1 := Record.dStep_iter_inv Cat K r i s ([(t, a)], []) n
  have h2 := Record.dStep_iterate Cat K r i s hb n ([(t, a)], []) (by
    have := dWeightT_le r.program.length t
    simp only [dWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega)
  simp only [Record.dTotal, h2, List.flatMap_nil, List.append_nil, List.flatMap_cons, List.nil_append] at h1
  exact h1

end SymPlGH.Paper.Section14Composite
