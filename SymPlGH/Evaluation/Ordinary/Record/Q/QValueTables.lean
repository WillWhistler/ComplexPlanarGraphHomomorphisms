module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QValueLink
public import SymPlGH.Evaluation.Ordinary.Record.Q.QLocalTables
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitShiftProgram

/-!
# The Q value at an exterior label from the local tables of the bit parts

Lemma 17.27 (the local
arrays; Clifford summands).
When the matrix parts of the atoms satisfy the sector law with the offsets of their port slots and a bit program
computes the bit computation with offsets at the local tables of an exterior label, the Q value of the template of a
closed expression is its labelled evaluation there (`qValueL_eq_lvalB_of_skelShift`). The bit program with offsets
at the tables of the substitution read from the two finite cells of a cell (`qCellEff`, `qTbl2Program`) is such a program
(`qBitShiftP_qTblP`); the offsets of a code may be read from its reflection flag and kind (`offKindP`). When the bit
part of every atom has the form of the local table of its code at the exterior label (`QLocalForm`), the bit tables,
the local phase forms and the agreement of the tables are those of the tables (`qLocalPhaseOf`, `qLocalAgrees_of`,
`qShiftAgrees_effTab`), so the Q value is the labelled evaluation under the remaining hypotheses
(`qValueL_eq_lvalB_of_tables`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement SymPlGH.Complexity.Structured
open SymPlGH.Complexity SymPlGH.Evaluation.Ordinary LabelProp Strand
open scoped BigOperators

section Skel

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (nb : Fin n → ℕ)
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K) {Oc : Type} (ob : BitEncoding Oc)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (sc : Fin n → ℕ) (atomQ : A → List (RefEntryL m R nA nC × Bool)) (ocOf : A → Oc) (ι : L.K)
  (offF : Fin nJ × (List (Fin D) × List (Fin D)) → Oc → List (Option (Fin 2)))
  (pinF : Fin nJ × (List (Fin D) × List (Fin D)) → Oc → Option (Fin 2))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QSkel Oc) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (qSkelBits ob))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (tabQ2 : Fin nJ → List (Fin D) × List (Fin D) → Oc × Fin 2 → QLocal)

end Skel

section Table

variable {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] {D nC nO nJ : ℕ} [NeZero D] [NeZero nC]
  (eJ : J₀ ≃ Fin nJ) (tagTr : Fin D → G) (codeTr : Fin nC → G)
  (qCellF : Bool → Fin nO → Config D → J₀ → LabVal D nC → LabVal D nC → QLocal)
  (offP : Program (Bool × (Fin nO × TagRefsL nC)) (List (Option (Fin 2)))
    (prodBitEncoding boolBitEncoding (refAtomLBits nO nC)) qOffBits)
  (pinP : Program (Bool × (Fin nO × TagRefsL nC)) (Option (Fin 2))
    (prodBitEncoding boolBitEncoding (refAtomLBits nO nC)) (optionBitEncoding (finBitEncoding 2)))
  (L : ExactFieldPresentation) (ι : L.K)

/-- **The cells of the tables of the substitution** at an offset, for the lists `χK` of the ports on the paths of a
reflection flag and kind. -/
def qCellEff (χK : Bool → Fin nO → List (ZMod 2)) (c : Fin 2) (b : Bool) (k : Fin nO) (τ : Config D) (l : J₀)
    (v₀ v₁ : LabVal D nC) : QLocal :=
  effLocal (χK b k) (qCellF b k τ l v₀ v₁) c

/-- **The tables of the substitution at an enumerated exterior label, as a program**: the table programs of the two
cells of the substitution. -/
def qTbl2Program (χK : Bool → Fin nO → List (ZMod 2)) :
    Program ((Fin nJ × (List (Fin D) × List (Fin D))) × ((Bool × (Fin nO × TagRefsL nC)) × Fin 2)) QLocal
      (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
        (prodBitEncoding (prodBitEncoding boolBitEncoding (refAtomLBits nO nC)) (finBitEncoding 2))) qLocalBits :=
  tbl2SelProgram (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (prodBitEncoding boolBitEncoding (refAtomLBits nO nC))
    (qTblProgram eJ tagTr codeTr (qCellEff qCellF χK 0)) (qTblProgram eJ tagTr codeTr (qCellEff qCellF χK 1))

/-- The two-table program computes the selected local table. -/
theorem qTbl2Program_run (χK : Bool → Fin nO → List (ZMod 2)) (j : Fin nJ) (z : List (Fin D) × List (Fin D))
    (os : (Bool × (Fin nO × TagRefsL nC)) × Fin 2) :
    (qTbl2Program eJ tagTr codeTr qCellF χK).run ((j, z), os) =
      effTab (fun o => χK o.1 o.2.1) (qTabQ tagTr codeTr qCellF (eJ.symm j) z) os := by
  rw [qTbl2Program, tbl2SelProgram_run, qTblProgram_run', qTblProgram_run']
  obtain ⟨o, c⟩ := os
  by_cases h : c = 1
  · subst h; rfl
  · have h0 : c = 0 := by revert h; generalize c = c; revert c; decide
    subst h0; rfl

end Table

section Link

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (nb : Fin n → ℕ)
  {m R D nO nC nJ : ℕ} [NeZero R] [NeZero D] [NeZero nC] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tabP : Program (Fin nJ × (Fin R × Fin nO × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nO D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (sc : Fin n → ℕ) (atomQ : A → List (RefEntryL m R nO nC × Bool)) (ocOf : A → Bool × (Fin nO × TagRefsL nC))
  {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] (eJ : J₀ ≃ Fin nJ) (tagTr : Fin D → G)
  (codeTr : Fin nC → G) (qCellF : Bool → Fin nO → Config D → J₀ → LabVal D nC → LabVal D nC → QLocal) (ι : L.K)
  (offP : Program (Bool × (Fin nO × TagRefsL nC)) (List (Option (Fin 2)))
    (prodBitEncoding boolBitEncoding (refAtomLBits nO nC)) qOffBits)
  (pinP : Program (Bool × (Fin nO × TagRefsL nC)) (Option (Fin 2))
    (prodBitEncoding boolBitEncoding (refAtomLBits nO nC)) (optionBitEncoding (finBitEncoding 2)))

end Link

end SymPlGH.Evaluation.Ordinary.TypedRecord
