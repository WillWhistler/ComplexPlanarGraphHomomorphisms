module

public import SymPlGH.Paper.Section14RecordMoveShadedForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivTagged

/-!
# The nested cups of a string, piece list by piece list (Lemma 14.40)

The nested cups of the pieces of several strings, one list after the other, are the cups of the first list, then
those of the second placed after the letters of the first (`Record.sbCupsP_append`). On the expansions, the chain of
the placed cups splits the same way: the cups of the second list are placed on the target items cut after the cups of
the first (`cupDatas_append`, `chainE_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P}

theorem chainE_append {ws : WordProgram} : ∀ (x : CExpr P.R.signature) (L₁ L₂ : List PlusCatalogue.CupData),
    Cat.chainE ws x (L₁ ++ L₂) = Cat.chainE ws (Cat.chainE ws x L₁) L₂
  | _, [], _ => rfl
  | x, s :: L₁, L₂ => chainE_append _ L₁ L₂

theorem fwdItems_append (A B : List ℕ) : fwdItems (A ++ B) = fwdItems A ++ fwdItems B := by
  simp [fwdItems]

theorem dualRevItems_append (A B : List ℕ) : dualRevItems (A ++ B) = dualRevItems B ++ dualRevItems A := by
  simp [dualRevItems]

/-- **The first cups of a chain of pieces** depend on the first pieces only. -/
theorem cupDatas_prefix (ws : WordProgram) (s : List Item × List Item) (A B : List ℕ) :
    ∀ k, k ≤ A.length → Cat.cupDatas ws s (A ++ B) k = Cat.cupDatas ws s A k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [PlusCatalogue.cupDatas_succ, PlusCatalogue.cupDatas_succ, cupDatas_prefix ws s A B k (by omega)]
    congr 2
    unfold PlusCatalogue.cupData
    rw [List.take_append_of_le_length (by omega)]
    have : (A ++ B).getD k 0 = A.getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    rw [this]

/-- **The cups of a second list of pieces** are placed on the target items cut after the cups of the first. -/
theorem cupDatas_append (ws : WordProgram) (s : List Item × List Item) (A B : List ℕ) :
    ∀ j, j ≤ B.length → Cat.cupDatas ws s (A ++ B) (A.length + j) =
      Cat.cupDatas ws s (A ++ B) A.length ++
        Cat.cupDatas ws (s.1 ++ fwdItems A, dualRevItems A ++ s.2) B j
  | 0, _ => by simp [PlusCatalogue.cupDatas]
  | j + 1, hj => by
    rw [show A.length + (j + 1) = (A.length + j) + 1 by omega, PlusCatalogue.cupDatas_succ,
      cupDatas_append ws s A B j (by omega), PlusCatalogue.cupDatas_succ, List.append_assoc]
    congr 2
    unfold PlusCatalogue.cupData
    have ht : (A ++ B).take (A.length + j) = A ++ B.take j := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      congr 2; omega
    have hg : (A ++ B).getD (A.length + j) 0 = B.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      congr 2; omega
    rw [ht, hg, fwdItems_append, dualRevItems_append, List.append_assoc, List.append_assoc]

namespace Record

/-- **The nested cups of two lists of pieces**: those of the first, then those of the second after the letters of the
first. -/
theorem sbCupsP_append (fi : ℕ) (ws : WordProgram) : ∀ (A B : List ℕ) (pos : ℕ) (s : Record),
    Record.sbCupsP fi ws (A ++ B) pos s =
      Record.sbCupsP fi ws B (pos + (A.flatMap ws.word).length) (Record.sbCupsP fi ws A pos s)
  | [], B, pos, s => by simp [Record.sbCupsP]
  | p :: A, B, pos, s => by
    show Record.sbCupsP fi ws (A ++ B) (pos + (ws.word p).length) (s.cupFace p fi pos) = _
    rw [sbCupsP_append fi ws A B]
    show _ = Record.sbCupsP fi ws B _ (Record.sbCupsP fi ws A (pos + (ws.word p).length) (s.cupFace p fi pos))
    congr 1
    simp [List.flatMap_cons]
    omega

end Record

end SymPlGH.Paper.Section14Record
