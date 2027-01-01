module

public import SymPlGH.Evaluation.Ordinary.Record.QTBitCells

/-!
# Finite cells at the codes with sectors

See Lemmas 17.27 and 17.26.

A code with sectors carries the sectors of its legs as a list. A cell reads them through a fixed number `K` of entries
(`secRead`), held as a finite vector (`SecVec`, read off the list by `secVecP`), so a finite cell read at the
labelled configuration of a code and at the first `K` sectors (`qCellAtR`) is a program on the enumerated exterior
label, the two tuples of tags and the code with its sectors (`qCellPR`, `qCellPR_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record Strand LabelProp Ribbon

section Vec

/-- **A vector of `k` sectors**, as nested pairs. -/
def SecVec : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin 2 × SecVec k

/-- The finitely many vectors of sectors. -/
@[instance_reducible]
def secVecFintype : ∀ k, Fintype (SecVec k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd (Fin 2) (SecVec k) _ (secVecFintype k)

variable {X : Type} {I : BitEncoding X} (lProgram : Program X (List (Fin 2)) I (listBitEncoding (finBitEncoding 2)))

end Vec

section Cell

variable {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] {D nC nO nJ : ℕ} [NeZero D] [NeZero nC]
  (eJ : J₀ ≃ Fin nJ) (tagTr : Fin D → G) (codeTr : Fin nC → G) {β : Type} (ob : BitEncoding β) (K : ℕ)
  (cell : Bool → Fin nO → Config D → J₀ → LabVal D nC → LabVal D nC → (ℕ → Fin 2) → β)

end Cell

end SymPlGH.Evaluation.Ordinary.TypedRecord
