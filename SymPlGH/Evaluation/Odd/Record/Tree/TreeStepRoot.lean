module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepPieces
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEnd

/-!
# The steps of the tree of a record expression read from its entry

Lemmas 12.7, 12.8, 15.23 and 15.24.

For a record expression `m ; c` (`m` a flat tree state) the entry of the stack reading of its tokens
(`seOf (Expr.comp m c)`) gives the data of the steps of its tree (`treeSource`): the number of steps
(`seSteps_root`), the positions read before a step (`pre_iff_readAt`), the key positions of a step of `m`
(`rootKeyPos_iff_readAt`) and of the check at the root (`rootKeyPos_last_iff`), the window of a step of `m`
(`seWins_root`), and the printing items of the complete parts before a step (`doneItems_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Summation (blocksOf)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)
variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

open Bend

/-- The root entry has one more step than the tree state. -/
theorem seSteps_root : seSteps (seOf (Expr.comp m c)) = R.treeStepCount m + 1 := by
  rw [R.seSteps_seOf]
  rfl

/-- The first arity of the root entry is the arity of the tree state. -/
theorem seArity1_root : seArity1 (seOf (Expr.comp m c)) = Expr.arity m := by
  change seArity (seOf m) = _
  rw [seArity_seOf]

/-- **The key positions of a step are those of its key list.** -/
theorem rootKeyPos_iff_mem (hm : IsFlatTreeState m) (j : ℕ) (p : Fin (Expr.arity (Expr.comp m c))) :
    R.RootKeyPos m c j p ↔ p.val ∈ R.rootKeyList m j := by
  constructor
  · rintro ⟨i, hi⟩
    exact List.mem_of_getElem? hi
  · intro h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
    have hlt : i < 8 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).1 (R.length_rootKeyList_le m hm j)
    exact ⟨⟨i, hlt⟩, hi⟩

/-- **The key positions of a step of `m`** are those it reads first and those of the top labels of the parts it
joins. -/
theorem rootKeyPos_iff_readAt (hm : IsFlatTreeState m) {j : ℕ} (hj : j < R.treeStepCount m)
    (p : Fin (Expr.arity (Expr.comp m c))) :
    R.RootKeyPos m c j p ↔
      (readAt (seOf (Expr.comp m c)) p).1 = j ∨ (readAt (seOf (Expr.comp m c)) p).2 = j + 1 := by
  rw [R.rootKeyPos_iff_mem m c hm, R.rootKeyList_of_lt m hj, ← R.treeKeyList_comp_of_lt m c hj]
  exact R.keysRead_comp m c (readsOK_seOf hm) (R.keysRead_flat hm) j (by change j < R.treeStepCount m + 1; omega)
    p p.isLt

/-- **The key positions of the check at the root**: the root label, the top label of `m` and that of `c`. -/
theorem rootKeyPos_last_iff (p : Fin (Expr.arity (Expr.comp m c))) :
    R.RootKeyPos m c (R.treeStepCount m) p ↔
      p.val = 0 ∨ p.val = 1 ∨ p.val = 1 + seArity1 (seOf (Expr.comp m c)) := by
  rw [R.seArity1_root m c]
  exact R.rootKeyPos_count_iff m c p

/-- **The positions read before a step** are those whose first reading step is earlier. -/
theorem pre_iff_readAt (hm : IsFlatTreeState m) {j : ℕ} (hj : j ≤ R.treeStepCount m)
    (p : Fin (Expr.arity (Expr.comp m c))) :
    (R.rootData code hr CL m c).pre j p ↔ (readAt (seOf (Expr.comp m c)) p).1 < j := by
  have hok := readsOK_seComp (seOf m) (seOf c) (readsOK_seOf hm)
  have hmem : readAt (seOf (Expr.comp m c)) p ∈ seReads (seOf (Expr.comp m c)) :=
    readAt_mem (by rw [length_seReads_seOf]; exact p.isLt)
  obtain ⟨h1, -, h3⟩ := hok _ hmem
  change (∃ j' < j, R.RootKeyPos m c j' p) ↔ _
  constructor
  · rintro ⟨j', hj', hk⟩
    rcases (R.rootKeyPos_iff_readAt m c hm (by omega) p).mp hk with h | h
    · omega
    · rcases h3 with h3 | h3
      · change (readAt (seOf (Expr.comp m c)) p).2 = 0 at h3
        omega
      · change (readAt (seOf (Expr.comp m c)) p).1 + 1 < (readAt (seOf (Expr.comp m c)) p).2 at h3
        omega
  · intro h
    exact ⟨_, h, (R.rootKeyPos_iff_readAt m c hm (by omega) p).mpr (Or.inl rfl)⟩

/-- **The window of a step of `m`**: the length of the word left of it and whether it has a letter. -/
theorem seWins_root (hm : IsFlatTreeState m) {j : ℕ} (hj : j < R.treeStepCount m) :
    (seWins (seOf (Expr.comp m c)))[j]? =
      some ((R.rootMove m c j).l.length, decide ((R.rootMove m c j).x ≠ [])) := by
  obtain ⟨hlen, hw⟩ := R.winsRead_flat hm
  change (seWins (seOf m) ++ [seDesc (seOf c)])[j]? = _
  rw [List.getElem?_append_left (by rw [hlen]; exact hj), hw j hj, R.rootMove_of_lt m c hj]
  rfl

/-- The window of a step has one letter exactly when it is read. -/
theorem rootMove_x_length (hm : IsFlatTreeState m) (j : ℕ) :
    (R.rootMove m c j).x.length = if decide ((R.rootMove m c j).x ≠ []) then 1 else 0 := by
  rcases R.rootMove_window m c hm j with h | ⟨a, h⟩ <;> rw [h] <;> rfl

/-- **The printing items of the complete parts before a step** are those of `m`. -/
theorem doneItems_root {J : ℕ} (hJ : J ≤ R.treeStepCount m)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :
    doneItems J ((Expr.comp m c).tokens.zip (Expr.postLabels code hr (Expr.comp m c) ℓ))
        (seFins (seOf (Expr.comp m c))) =
      doneItems J (m.tokens.zip (Expr.postLabels code hr m ℓ.2.1)) (seFins (seOf m)) := by
  change doneItems J (((m.tokens ++ c.tokens) ++ [(3, [])]).zip
    ((Expr.postLabels code hr m ℓ.2.1 ++ Expr.postLabels code hr c ℓ.2.2) ++ [[(code ℓ.1).val]]))
    (seFins (seComp (seOf m) (seOf c))) = _
  rw [seFins_seComp, List.zip_append (by simp [R.length_postLabels code hr]),
    List.zip_append (by rw [R.length_postLabels code hr]),
    doneItems_append _ _ _ _ _ (by simp [R.length_postLabels code hr, length_seFins_seOf]),
    doneItems_append _ _ _ _ _ (by simp [R.length_postLabels code hr, length_seFins_seOf]),
    doneItems_none J _ ((seFins (seOf c)).map _) (by
      intro f hf
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hf
      rw [R.seSteps_seOf]
      omega),
    doneItems_none J _ [seSteps (seOf m) + 1] (by
      intro f hf
      rw [List.mem_singleton] at hf
      subst hf
      rw [R.seSteps_seOf]
      omega)]
  simp only [List.append_nil]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
