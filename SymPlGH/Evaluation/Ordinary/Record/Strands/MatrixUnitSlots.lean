module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRelations

/-!
# Index slots from a resolution of the coordinates

See Lemma 17.19.

When the live coordinates of a finite set are determined by an index below `B` and the rest of their data, and every
index occurs beside every rest of a live coordinate, moving the index of a live coordinate keeping the rest is an index
slot (`IdxShift.ofRest`), its block read from the rest; the other coordinates stay put. Its matrix units are the
indicators of the moves (`IdxShift.ofRest_op`). When the live coordinates are determined by a core datum, a row index
and a column index taking all pairs of values beside every core, the slot of the row index keeping the core and the
column index and the slot of the column index keeping the core and the row index are independent
(`IdxShift.rowSlot`, `IdxShift.colSlot`, `IdxShift.rowSlot_colSlot_indep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix

namespace IdxShift

variable {O R Blk : Type} {B : ℕ}

/-- **The index slot of an index and a rest**: the live coordinates, the block read from the rest, the index, and the
move of the index of a live coordinate to any value keeping the rest; the other coordinates stay put. -/
def ofRest (live : O → Bool) (rest : O → R) (idx : O → Fin B) (blk : R → Blk)
    (hex : ∀ o r, live o = true → ∃ o', live o' = true ∧ rest o' = rest o ∧ idx o' = r)
    (hinj : ∀ o o', live o = true → live o' = true → rest o = rest o' → idx o = idx o' → o = o') :
    IdxShift O Blk B where
  live := live
  blk o := blk (rest o)
  idx := idx
  set o r := if h : live o = true then Classical.choose (hex o r h) else o
  live_set o r := by
    by_cases h : live o = true
    · rw [dite_eq_left h, h]
      exact (Classical.choose_spec (hex o r h)).1
    · rw [dite_eq_right h]
  set_dead o r h := dite_eq_right (by rw [h]; exact Bool.false_ne_true)
  idx_set o r h := by
    rw [dite_eq_left h]
    exact (Classical.choose_spec (hex o r h)).2.2
  set_idx o := by
    by_cases h : live o = true
    · rw [dite_eq_left h]
      exact hinj _ _ (Classical.choose_spec (hex o (idx o) h)).1 h (Classical.choose_spec (hex o (idx o) h)).2.1
        (Classical.choose_spec (hex o (idx o) h)).2.2
    · rw [dite_eq_right h]
  set_set o r r' := by
    by_cases h : live o = true
    · have h₁ := Classical.choose_spec (hex o r h)
      rw [dite_eq_left h, dite_eq_left h₁.1, dite_eq_left h]
      have h₂ := Classical.choose_spec (hex (Classical.choose (hex o r h)) r' h₁.1)
      have h₃ := Classical.choose_spec (hex o r' h)
      exact hinj _ _ h₂.1 h₃.1 (h₂.2.1.trans (h₁.2.1.trans h₃.2.1.symm)) (h₂.2.2.trans h₃.2.2.symm)
    · rw [dite_eq_right h, dite_eq_right h]
  blk_set o r := by
    by_cases h : live o = true
    · show blk (rest (if h : live o = true then Classical.choose (hex o r h) else o)) = blk (rest o)
      rw [dite_eq_left h, (Classical.choose_spec (hex o r h)).2.1]
    · show blk (rest (if h : live o = true then Classical.choose (hex o r h) else o)) = blk (rest o)
      rw [dite_eq_right h]

variable (live : O → Bool) (rest : O → R) (idx : O → Fin B) (blk : R → Blk)
  (hex : ∀ o r, live o = true → ∃ o', live o' = true ∧ rest o' = rest o ∧ idx o' = r)
  (hinj : ∀ o o', live o = true → live o' = true → rest o = rest o' → idx o = idx o' → o = o')

/-- Setting a slot does not change its rest. -/
theorem ofRest_rest_set (o : O) (r : Fin B) : rest ((ofRest live rest idx blk hex hinj).set o r) = rest o := by
  show rest (if h : live o = true then Classical.choose (hex o r h) else o) = rest o
  by_cases h : live o = true
  · rw [dite_eq_left h]
    exact (Classical.choose_spec (hex o r h)).2.1
  · rw [dite_eq_right h]

/-- A coordinate is the move of a live coordinate exactly when it is live with its rest and the target index. -/
theorem ofRest_eq_set_iff (o o' : O) (r : Fin B) (hl : live o = true) :
    o' = (ofRest live rest idx blk hex hinj).set o r ↔ live o' = true ∧ rest o' = rest o ∧ idx o' = r := by
  constructor
  · rintro rfl
    exact ⟨((ofRest live rest idx blk hex hinj).live_set o r).trans hl, ofRest_rest_set live rest idx blk hex hinj o r,
      (ofRest live rest idx blk hex hinj).idx_set o r hl⟩
  · rintro ⟨h0, h1, h2⟩
    exact hinj _ _ h0 (((ofRest live rest idx blk hex hinj).live_set o r).trans hl)
      (h1.trans (ofRest_rest_set live rest idx blk hex hinj o r).symm)
      (h2.trans ((ofRest live rest idx blk hex hinj).idx_set o r hl).symm)

section Pair

variable {C : Type} (core : O → C) (idxR idxC : O → Fin B) (blkR blkC : C → Blk)
  (hex2 : ∀ o r q, live o = true → ∃ o', live o' = true ∧ core o' = core o ∧ idxR o' = r ∧ idxC o' = q)
  (hinj3 : ∀ o o', live o = true → live o' = true → core o = core o' → idxR o = idxR o' → idxC o = idxC o' → o = o')

/-- **The slot of the row index**, keeping the core and the column index. -/
def rowSlot : IdxShift O Blk B :=
  ofRest live (fun o => (core o, idxC o)) idxR (fun p => blkR p.1)
    (fun o r h => by
      obtain ⟨o', h0, h1, h2, h3⟩ := hex2 o r (idxC o) h
      exact ⟨o', h0, Prod.ext h1 h3, h2⟩)
    (fun o o' h h' he hr => hinj3 o o' h h' (congrArg Prod.fst he) hr (congrArg Prod.snd he))

/-- **The slot of the column index**, keeping the core and the row index. -/
def colSlot : IdxShift O Blk B :=
  ofRest live (fun o => (core o, idxR o)) idxC (fun p => blkC p.1)
    (fun o q h => by
      obtain ⟨o', h0, h1, h2, h3⟩ := hex2 o (idxR o) q h
      exact ⟨o', h0, Prod.ext h1 h2, h3⟩)
    (fun o o' h h' he hq => hinj3 o o' h h' (congrArg Prod.fst he) (congrArg Prod.snd he) hq)

/-- Setting the row slot does not change the core. -/
theorem rowSlot_core_set (o : O) (r : Fin B) :
    core ((rowSlot live core idxR idxC blkR hex2 hinj3).set o r) = core o :=
  congrArg Prod.fst (ofRest_rest_set live (fun o => (core o, idxC o)) idxR (fun p : C × Fin B => blkR p.1) _ _ o r)

/-- Setting the row slot does not change the column index. -/
theorem rowSlot_idxC_set (o : O) (r : Fin B) :
    idxC ((rowSlot live core idxR idxC blkR hex2 hinj3).set o r) = idxC o :=
  congrArg Prod.snd (ofRest_rest_set live (fun o => (core o, idxC o)) idxR (fun p : C × Fin B => blkR p.1) _ _ o r)

/-- Setting the column slot does not change the core. -/
theorem colSlot_core_set (o : O) (q : Fin B) :
    core ((colSlot live core idxR idxC blkC hex2 hinj3).set o q) = core o :=
  congrArg Prod.fst (ofRest_rest_set live (fun o => (core o, idxR o)) idxC (fun p : C × Fin B => blkC p.1) _ _ o q)

/-- Setting the column slot does not change the row index. -/
theorem colSlot_idxR_set (o : O) (q : Fin B) :
    idxR ((colSlot live core idxR idxC blkC hex2 hinj3).set o q) = idxR o :=
  congrArg Prod.snd (ofRest_rest_set live (fun o => (core o, idxR o)) idxC (fun p : C × Fin B => blkC p.1) _ _ o q)

/-- **The slots of the row and the column index are independent.** -/
theorem rowSlot_colSlot_indep :
    Indep (rowSlot live core idxR idxC blkR hex2 hinj3) (colSlot live core idxR idxC blkC hex2 hinj3) where
  live_set o q := (colSlot live core idxR idxC blkC hex2 hinj3).live_set o q
  live_set' o r := (rowSlot live core idxR idxC blkR hex2 hinj3).live_set o r
  blk_set o q := by
    show blkR (core ((colSlot live core idxR idxC blkC hex2 hinj3).set o q)) = blkR (core o)
    rw [colSlot_core_set live core idxR idxC blkC hex2 hinj3]
  idx_set o q := colSlot_idxR_set live core idxR idxC blkC hex2 hinj3 o q
  blk_set' o r := by
    show blkC (core ((rowSlot live core idxR idxC blkR hex2 hinj3).set o r)) = blkC (core o)
    rw [rowSlot_core_set live core idxR idxC blkR hex2 hinj3]
  idx_set' o r := rowSlot_idxC_set live core idxR idxC blkR hex2 hinj3 o r
  comm o r q := by
    set S := rowSlot live core idxR idxC blkR hex2 hinj3
    set T := colSlot live core idxR idxC blkC hex2 hinj3
    by_cases hl : live o = true
    · have hlT : live (T.set o q) = true := (T.live_set o q).trans hl
      have hlS : live (S.set o r) = true := (S.live_set o r).trans hl
      refine hinj3 _ _ ((S.live_set _ r).trans hlT) ((T.live_set _ q).trans hlS)
        (by rw [rowSlot_core_set live core idxR idxC blkR hex2 hinj3, colSlot_core_set live core idxR idxC blkC hex2
          hinj3, colSlot_core_set live core idxR idxC blkC hex2 hinj3, rowSlot_core_set live core idxR idxC blkR hex2
          hinj3]) ?_ ?_
      · rw [colSlot_idxR_set live core idxR idxC blkC hex2 hinj3]
        exact (S.idx_set _ r hlT).trans (S.idx_set o r hl).symm
      · rw [rowSlot_idxC_set live core idxR idxC blkR hex2 hinj3]
        exact (T.idx_set _ q hl).trans (T.idx_set _ q hlS).symm
    · have hl' : live o = false := Bool.eq_false_iff.mpr hl
      rw [T.set_dead o q hl', S.set_dead o r hl', T.set_dead o q hl']

end Pair

variable [DecidableEq O] [DecidableEq Blk]

end IdxShift

end SymPlGH.Evaluation.Ordinary.TypedRecord
