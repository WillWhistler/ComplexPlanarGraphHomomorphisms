module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberPlacement
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAct
public import SymPlGH.Evaluation.Frames.PaletteFrameCorollaries
public import SymPlGH.Evaluation.Frames.PaletteFrameCorollariesThreaded

/-!
# The frame unit, product and coproduct on references with empty blocks as members

Lemma 13.28 (slot products, units, adjoints and permutations on the full frame are actual), Theorem 15.22.

At a placement of a member frame on a palette (`LinePlacement.placement`), the reference with the empty block is
placed on the frame (`LinePlacement.blockChart_empty`). A frame unit, a frame coproduct and a frame product on two
references with empty blocks are members when they are members at the frame chart (`LinePlacement.placement_unit`,
`LinePlacement.placement_comul`, `LinePlacement.placement_mulEmpty`).

At the placement of a code family (`SlotPlacementData.placement`) the frame is the frame cable of the codes, and the
frame unit (`SlotPlacementData.placement_unit`, from `palette_frameUnit`), the frame coproduct
(`SlotPlacementData.placement_comul`, from `palette_frameComul`) and the frame product
(`SlotPlacementData.placement_mulEmpty`, from `palette_frameMul`) are members, given the unit, the COPY product and
coproduct and the crossings of the codes as members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace SlotPlacementData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

/-- The ordered product chart with the empty chart on the right is the left chart, reindexed by the
unit product. -/
theorem orderedProductChart_one_empty {I : Type} {m : ℕ} (M : Matrix (Fin m → Fin qP ⊕ Fin qP) I ℂ) :
    orderedProductChart M (fun _ _ => 1 : Matrix (Fin 0 → Fin qP ⊕ Fin qP) Unit ℂ) =
      M.submatrix id (Equiv.prodPUnit I) := by
  ext z ⟨i, u⟩
  change M ((Fin.appendEquiv m 0).symm z).1 i * 1 = M z i
  rw [mul_one]
  rfl

/-- The ordered product chart commutes with reindexing the two factors' columns. -/
theorem orderedProductChart_submatrix_equiv {I I' J J' : Type} {m k : ℕ} (A : Matrix (Fin m → Fin qP ⊕ Fin qP) I ℂ)
    (B : Matrix (Fin k → Fin qP ⊕ Fin qP) J ℂ) (e : I' ≃ I) (e' : J' ≃ J) :
    orderedProductChart (A.submatrix id e) (B.submatrix id e') =
      (orderedProductChart A B).submatrix id (e.prodCongr e') := by
  ext z ⟨i, j⟩
  rfl

/-- The shores of a word tensored with the empty word are those of the word. -/
theorem shores_tensor_empty (X : Word (Letter Rp)) : shores (.tensor X .empty) = shores X := by
  rw [shores_tensor]
  exact Fin.append_right_nil _ _ rfl

/-- The currents of a word tensored with the empty word are those of the word. -/
theorem currents_tensor_empty (X : Word (Letter Rp)) : currents (.tensor X .empty) = currents X := by
  rw [currents_tensor]
  exact Fin.append_right_nil _ _ rfl

end SlotPlacementData

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp))

/-- The coordinates of a reference with the empty block are its frame coordinates. -/
def emptyEquiv : Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.elim0 : Fin 0 → D.sorts))) ≃ T :=
  (Lp.blockEquiv (Fin.elim0 : Fin 0 → D.sorts)).trans (Equiv.prodUnique T (Lp.LinesTup (Fin.elim0 : Fin 0 → D.sorts)))

/-- **The reference with the empty block is placed on the frame.** -/
theorem blockChart_empty : Lp.blockChart (Fin.elim0 : Fin 0 → D.sorts) =
    (Lp.frameChart.submatrix id Lp.emptyEquiv :
      Matrix (Fin (len (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))) → Fin qP ⊕ Fin qP) _ ℂ) := by
  ext z x
  simp only [blockChart, Matrix.submatrix_apply, id, orderedProductChart, Matrix.kroneckerMap_apply, emptyEquiv,
    Equiv.trans_apply, Equiv.prodUnique_apply]
  change Lp.frameChart _ _ * 1 = _
  rw [mul_one]
  congr 1

/-- The block word of the empty sort list has the shores of the frame word. -/
theorem shores_blockWord_empty : shores (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)) = shores Lp.frameWord := by
  rw [shores_tensor]
  exact Fin.append_right_nil _ _ rfl

/-- The block word of the empty sort list has the currents of the frame word. -/
theorem currents_blockWord_empty :
    currents (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)) = currents Lp.frameWord := by
  rw [currents_tensor]
  exact Fin.append_right_nil _ _ rfl

/-- A member from the empty word to the frame is a member from the empty word to the reference with the empty
block. -/
theorem bankMem_toEmptyBlock {M : Matrix T Unit ℂ}
    (h : M ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord)
      (currents (.empty : Word (Letter Rp))) (currents Lp.frameWord) (emptyChart qP) Lp.frameChart) :
    lineBankMem D sortP T Lp.placement .empty (refEmpty D) (M.submatrix Lp.emptyEquiv id) := by
  refine lineBankMem_of_mem _ ?_
  have r := Rp.currentCodeMapBank_recastCuts (u' := shores (.empty : Word (Letter Rp)))
    (v' := shores (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))) (p' := currents (.empty : Word (Letter Rp)))
    (q' := currents (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))) (A' := emptyChart qP)
    (B' := Lp.blockChart (Fin.elim0 : Fin 0 → D.sorts)) h rfl rfl rfl
    (by rw [shores_blockWord_empty]; rfl) rfl (by rw [currents_blockWord_empty]; rfl)
    (Equiv.refl Unit) Lp.emptyEquiv rfl (by rw [blockChart_empty]; rfl)
  exact r

/-- **The frame unit on the reference with the empty block is a member** (Lemma 13.28), when the frame unit is a member
at the frame chart. -/
theorem placement_unit (frameUnit : T → ℂ)
    (unit : vecCol frameUnit ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord)
      (currents (.empty : Word (Letter Rp))) (currents Lp.frameWord) (emptyChart qP) Lp.frameChart) :
    lineBankMem D sortP T Lp.placement .empty (refEmpty D) (slotUnitCol D sortP frameUnit) := by
  have r := Lp.bankMem_toEmptyBlock unit
  have e : slotUnitCol D sortP frameUnit = (vecCol frameUnit).submatrix Lp.emptyEquiv id := by
    ext i u
    rfl
  rw [e]
  exact r

/-- The tuple chart of a pair of empty references is the ordered product of two frame charts,
reindexed along the empty-block equivalences. -/
theorem tupleChart_refEmpty_pair :
    Lp.placement.tupleChart (.tensor (refEmpty D) (refEmpty D)) =
      ((orderedProductChart Lp.frameChart Lp.frameChart).submatrix id (Lp.emptyEquiv.prodCongr Lp.emptyEquiv) :
        Matrix (Fin (len (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)) +
          len (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))) → Fin qP ⊕ Fin qP) _ ℂ) := by
  change orderedProductChart (Lp.blockChart (Fin.elim0 : Fin 0 → D.sorts))
    (Lp.blockChart (Fin.elim0 : Fin 0 → D.sorts)) = _
  rw [blockChart_empty]
  exact SlotPlacementData.orderedProductChart_submatrix_equiv _ _ _ _

/-- The tuple chart of a pair of empty references tensored with the empty word is the ordered
product of two frame charts, reindexed. -/
theorem tupleChart_refEmpty_pair_empty :
    Lp.placement.tupleChart (.tensor (.tensor (refEmpty D) (refEmpty D)) .empty) =
      ((orderedProductChart Lp.frameChart Lp.frameChart).submatrix id
        ((Equiv.prodPUnit _).trans (Lp.emptyEquiv.prodCongr Lp.emptyEquiv)) :
        Matrix (Fin (len (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)) +
          len (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)) + 0) → Fin qP ⊕ Fin qP) _ ℂ) := by
  change orderedProductChart (Lp.placement.tupleChart (.tensor (refEmpty D) (refEmpty D)))
    (fun _ _ => 1 : Matrix (Fin 0 → Fin qP ⊕ Fin qP) Unit ℂ) = _
  rw [tupleChart_refEmpty_pair]
  exact SlotPlacementData.orderedProductChart_one_empty _

/-- **The frame coproduct on references with empty blocks is a member** (Lemma 13.28), when the frame coproduct is a
member at the frame charts. -/
theorem placement_comul (frameMul : Matrix T (T × T) ℂ)
    (comul : frameMulᴴ ∈ Rp.currentCodeMapBank (shores Lp.frameWord)
      (Fin.append (shores Lp.frameWord) (shores Lp.frameWord)) (currents Lp.frameWord)
      (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) Lp.frameChart
      (orderedProductChart Lp.frameChart Lp.frameChart)) :
    lineBankMem D sortP T Lp.placement (refEmpty D) (.tensor (.tensor (refEmpty D) (refEmpty D)) .empty)
      (slotComulMat D sortP frameMul) := by
  refine lineBankMem_of_mem _ ?_
  change _ ∈ Rp.currentCodeMapBank _ _ _ _ (Lp.blockChart (Fin.elim0 : Fin 0 → D.sorts)) _
  rw [tupleChart_refEmpty_pair_empty, blockChart_empty]
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)))
    (v' := shores (.tensor (.tensor (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))
      (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))) .empty))
    (p' := currents (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)))
    (q' := currents (.tensor (.tensor (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))
      (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))) .empty))
    (A' := (Lp.frameChart.submatrix id Lp.emptyEquiv :
      Matrix (Fin (len (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))) → Fin qP ⊕ Fin qP) _ ℂ))
    (B' := ((orderedProductChart Lp.frameChart Lp.frameChart).submatrix id
        ((Equiv.prodPUnit _).trans (Lp.emptyEquiv.prodCongr Lp.emptyEquiv)) :
        Matrix (Fin (len (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)) +
          len (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)) + 0) → Fin qP ⊕ Fin qP) _ ℂ))
    comul rfl rfl (by rw [shores_blockWord_empty]; rfl)
    (by rw [SlotPlacementData.shores_tensor_empty, shores_tensor, shores_blockWord_empty]; rfl)
    (by rw [currents_blockWord_empty]; rfl)
    (by rw [SlotPlacementData.currents_tensor_empty, currents_tensor, currents_blockWord_empty]; rfl)
    Lp.emptyEquiv ((Equiv.prodPUnit _).trans (Lp.emptyEquiv.prodCongr Lp.emptyEquiv))
    (by ext z x; rfl) (by ext z x; rfl)
  have e : slotComulMat D sortP frameMul =
      frameMulᴴ.submatrix ((Equiv.prodPUnit _).trans (Lp.emptyEquiv.prodCongr Lp.emptyEquiv)) Lp.emptyEquiv := by
    ext ⟨⟨a, b⟩, u⟩ c
    rfl
  rw [e]
  exact r

end LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp))

namespace SlotPlacementData

/-- The coordinates of a reference with the empty block are its frame tuples. -/
def emptyEquiv : Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort)
    (Fin.elim0 : Fin 0 → D.sorts))) ≃ F.Tup sort :=
  (blockEquiv D F sort (Fin.elim0 : Fin 0 → D.sorts)).trans
    (Equiv.prodUnique (F.Tup sort) (F.Tup (Fin.elim0 : Fin 0 → D.sorts)))

/-- **The reference with the empty block is placed on the frame cable.** -/
theorem blockChart_empty : S.blockChart sort (Fin.elim0 : Fin 0 → D.sorts) =
    ((S.frameChart sort).submatrix id (emptyEquiv sort) :
      Matrix (Fin (len (S.blockWord sort (Fin.elim0 : Fin 0 → D.sorts))) → Fin qP ⊕ Fin qP) _ ℂ) :=
  (S.toLine sort).blockChart_empty

/-- The block word of the empty sort list has the shores of the frame word. -/
theorem shores_blockWord_empty : shores (S.blockWord sort (Fin.elim0 : Fin 0 → D.sorts)) = shores (S.frameWord sort) :=
  (S.toLine sort).shores_blockWord_empty

/-- The block word of the empty sort list has the currents of the frame word. -/
theorem currents_blockWord_empty :
    currents (S.blockWord sort (Fin.elim0 : Fin 0 → D.sorts)) = currents (S.frameWord sort) :=
  (S.toLine sort).currents_blockWord_empty

/-- A member from the empty word to the frame cable is a member from the empty word to the reference with the
empty block. -/
theorem bankMem_toEmptyBlock {M : Matrix (F.Tup sort) Unit ℂ}
    (h : M ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp))) (shores (S.frameWord sort))
      (currents (.empty : Word (Letter Rp))) (currents (S.frameWord sort)) (emptyChart qP) (S.frameChart sort)) :
    bankMem D F sort (S.placement sort) .empty (refEmpty D) (M.submatrix (emptyEquiv sort) id) :=
  (S.toLine sort).bankMem_toEmptyBlock h

variable (unit : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
  (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
  (S.codeChart s))

include unit in
/-- **The frame unit on the reference with the empty block is a member** (Lemma 13.28). -/
theorem placement_unit : bankMem D F sort (S.placement sort) .empty (refEmpty D)
    (slotUnitCol D (Sigma.fst : F.Pt → D.sorts) (F.frameUnit sort)) :=
  (S.toLine sort).placement_unit (F.frameUnit sort)
    (palette_frameUnit (W := fun i => S.codeWord (sort i)) (χ := fun i => S.codeChart (sort i))
      (fun i => unit (sort i)))

variable (comul : ∀ s, copyMatrix (F.X s) ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (currents (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s)))
    (S.codeChart s) (orderedProductChart (S.codeChart s) (S.codeChart s)))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))

/-- The tuple chart of a pair of empty references is the ordered product of two frame charts,
reindexed along the empty-block equivalences. -/
theorem tupleChart_refEmpty_pair :
    (S.placement sort).tupleChart (.tensor (refEmpty D) (refEmpty D)) =
      ((orderedProductChart (S.frameChart sort) (S.frameChart sort)).submatrix id
        ((emptyEquiv sort).prodCongr (emptyEquiv sort)) :
        Matrix (Fin (len (S.blockWord sort (Fin.elim0 : Fin 0 → D.sorts)) +
          len (S.blockWord sort (Fin.elim0 : Fin 0 → D.sorts))) → Fin qP ⊕ Fin qP) _ ℂ) :=
  (S.toLine sort).tupleChart_refEmpty_pair

/-- The tuple chart of a pair of empty references tensored with the empty word is the ordered
product of two frame charts, reindexed. -/
theorem tupleChart_refEmpty_pair_empty :
    (S.placement sort).tupleChart (.tensor (.tensor (refEmpty D) (refEmpty D)) .empty) =
      ((orderedProductChart (S.frameChart sort) (S.frameChart sort)).submatrix id
        ((Equiv.prodPUnit _).trans ((emptyEquiv sort).prodCongr (emptyEquiv sort))) :
        Matrix (Fin (len (S.blockWord sort (Fin.elim0 : Fin 0 → D.sorts)) +
          len (S.blockWord sort (Fin.elim0 : Fin 0 → D.sorts)) + 0) → Fin qP ⊕ Fin qP) _ ℂ) :=
  (S.toLine sort).tupleChart_refEmpty_pair_empty

include comul cross in
/-- **The frame coproduct on references with empty blocks is a member** (Lemma 13.28). -/
theorem placement_comul : bankMem D F sort (S.placement sort) (refEmpty D)
    (.tensor (.tensor (refEmpty D) (refEmpty D)) .empty)
    (slotComulMat D (Sigma.fst : F.Pt → D.sorts) (F.frameMul sort)) :=
  (S.toLine sort).placement_comul (F.frameMul sort)
    (palette_frameComul F S.codeWord S.codeChart S.codeIso S.codeWire comul cross sort)

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
  (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
  (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
  (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
