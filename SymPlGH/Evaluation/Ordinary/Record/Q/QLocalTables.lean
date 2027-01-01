module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QRecordTemplate
public import SymPlGH.Evaluation.Ordinary.Record.Q.QLocalForms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTables

/-!
# The local tables of the bit parts of a type Q record at an exterior label

See Lemma 17.27.

The local table of the bit part of an atom of a step (`QLocal`: rows, attachment row, coefficients of the exponent and
fixed exponent) depends on whether the atom is reflected, on its kind (a coupon or the cup of a letter), on its tags,
on the label of its left face and on the first two of its input wires. It is read from a finite cell (`qTabLab`): the
label of the left face is the exterior label moved over the wires to the left of the atom. At an exterior label and
two tuples of tags the table of a code reads the cell at the labelled configuration of its references (`qTabQ`). This
is a program (`qTblProgram`, `qTblProgram_run`), so the printed bit system of printed bit data at an enumerated exterior label is
a program (`qSysProgram_qTblP`). The cell of a reflected atom is the reflected cell of the atom (`qCellOf`,
`qTabQ_qCellOf_false`, `qTabQ_qCellOf_true`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record Strand LabelProp Ribbon

section Table

variable {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] {D nC nO nJ : ℕ} [NeZero D] [NeZero nC]
  (eJ : J₀ ≃ Fin nJ) (tagTr : Fin D → G) (codeTr : Fin nC → G)
  (qCellF : Bool → Fin nO → Config D → J₀ → LabVal D nC → LabVal D nC → QLocal)

/-- **The local table of a labelled configuration from a finite cell**: the cell at the reflection flag, the kind, the
tags, the label of the left face and the first two input wires. -/
def qTabLab (x : J₀) (b : Bool) (k : Fin nO) (τ : ConfigL D nC) : QLocal :=
  qCellF b k τ.1 (wiresLabel tagTr codeTr x τ.2.1) (τ.2.2.getD 0 labDflt) (τ.2.2.getD 1 labDflt)

/-- **The local table of a code at an exterior label and two tuples of tags**: the table at the labelled configuration
of its references. -/
def qTabQ (x : J₀) (z : List (Fin D) × List (Fin D)) (o : Bool × (Fin nO × TagRefsL nC)) : QLocal :=
  qTabLab tagTr codeTr qCellF x o.1 o.2.1 (refConfigL z o.2.2)

/-- Bits of the finite cell of the local tables. -/
abbrev qCellBits (nO D nC nJ : ℕ) :
    BitEncoding (Bool × Fin nO × Config D × Fin nJ × LabVal D nC × LabVal D nC) :=
  prodBitEncoding boolBitEncoding (prodBitEncoding (finBitEncoding nO) (prodBitEncoding (configBits D)
    (prodBitEncoding (finBitEncoding nJ) (prodBitEncoding (labValBits D nC) (labValBits D nC)))))

/-- **The local table of a code at an enumerated exterior label and two tuples of tags, as a program.** -/
def qTblProgram :
    Program ((Fin nJ × (List (Fin D) × List (Fin D))) × (Bool × (Fin nO × TagRefsL nC))) QLocal
      (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
        (prodBitEncoding boolBitEncoding (refAtomLBits nO nC))) qLocalBits := by
  let JZ := prodBitEncoding (finBitEncoding nJ) (tuplesBits D)
  let OB := prodBitEncoding boolBitEncoding (refAtomLBits nO nC)
  let I := prodBitEncoding JZ OB
  let jz := projectFirst JZ OB
  let o := projectSecond JZ OB
  let j := (projectFirst (finBitEncoding nJ) (tuplesBits D)).comp jz
  let z := (projectSecond (finBitEncoding nJ) (tuplesBits D)).comp jz
  let b := (projectFirst boolBitEncoding (refAtomLBits nO nC)).comp o
  let a := (projectSecond boolBitEncoding (refAtomLBits nO nC)).comp o
  let k := (projectFirst (finBitEncoding nO) (tagRefsLBits nC)).comp a
  let rs := (projectSecond (finBitEncoding nO) (tagRefsLBits nC)).comp a
  let cfg := (refConfigLProgram (D := D) (nC := nC)).comp (z.fanout rs)
  let τ := (projectFirst _ _).comp cfg
  let lefts := (projectFirst _ _).comp ((projectSecond _ _).comp cfg)
  let ins := (projectSecond _ _).comp ((projectSecond _ _).comp cfg)
  let lab := (wiresLabelProgram eJ tagTr codeTr).comp (j.fanout lefts)
  let get : ℕ → Program _ (LabVal D nC) I (labValBits D nC) := fun i =>
    (selectFramedListGetD (labValBits D nC) labDflt).comp ((constant I natBitEncoding i).fanout ins)
  let cell := ofFiniteDomain (qCellBits nO D nC nJ) qLocalBits
    fun p => qCellF p.1 p.2.1 p.2.2.1 (eJ.symm p.2.2.2.1) p.2.2.2.2.1 p.2.2.2.2.2
  exact cell.comp (b.fanout (k.fanout (τ.fanout (lab.fanout ((get 0).fanout (get 1))))))

/-- The table program computes the local table of a code. -/
theorem qTblProgram_run (x : J₀) (z : List (Fin D) × List (Fin D)) (o : Bool × (Fin nO × TagRefsL nC)) :
    (qTblProgram eJ tagTr codeTr qCellF).run ((eJ x, z), o) = qTabQ tagTr codeTr qCellF x z o := by
  obtain ⟨b, k, rs⟩ := o
  simp only [qTblProgram, Program.comp_run, Program.fanout_run, constant_run, ofFiniteDomain_run,
    projectFirst_run, projectSecond_run, refConfigLProgram_run, wiresLabelProgram_run, Equiv.symm_apply_apply,
    qTabQ, qTabLab]
  simp [selectFramedListGetD, List.getD_eq_getElem?_getD]

/-- **The table program at an enumerated exterior label** is the table at the exterior label it enumerates. -/
theorem qTblProgram_run' (j : Fin nJ) (z : List (Fin D) × List (Fin D)) (o : Bool × (Fin nO × TagRefsL nC)) :
    (qTblProgram eJ tagTr codeTr qCellF).run ((j, z), o) = qTabQ tagTr codeTr qCellF (eJ.symm j) z o := by
  rw [← qTblProgram_run eJ tagTr codeTr qCellF (eJ.symm j) z o, Equiv.apply_symm_apply]

end Table

section Cells

variable {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] {D nC nO : ℕ} [NeZero D] [NeZero nC]
  (tagTr : Fin D → G) (codeTr : Fin nC → G) {n : ℕ} (nb : Fin n → ℕ) (inK outK : Fin nO → List (Fin n))
  (fwd : Fin nO → Config D → J₀ → LabVal D nC → LabVal D nC → QLocal)

/-- **The cells of plain and reflected atoms**: the cell of an atom of a kind with input word `inK k` and output word
`outK k`, and for a reflected atom its reflected table. -/
def qCellOf (b : Bool) (k : Fin nO) (τ : Config D) (l : J₀) (v₀ v₁ : LabVal D nC) : QLocal :=
  if b then reflectLocal (LabelProp.wordBits nb (outK k)) (LabelProp.wordBits nb (inK k)) (fwd k τ l v₀ v₁)
  else fwd k τ l v₀ v₁

/-- The local table of an unreflected code is its forward cell. -/
theorem qTabQ_qCellOf_false (x : J₀) (z : List (Fin D) × List (Fin D)) (k : Fin nO) (rs : TagRefsL nC) :
    qTabQ tagTr codeTr (qCellOf nb inK outK fwd) x z (false, k, rs) =
      fwd k (refConfigL z rs).1 (wiresLabel tagTr codeTr x (refConfigL z rs).2.1)
        ((refConfigL z rs).2.2.getD 0 labDflt) ((refConfigL z rs).2.2.getD 1 labDflt) := rfl

/-- The local table of a reflected code is the reflected forward cell. -/
theorem qTabQ_qCellOf_true (x : J₀) (z : List (Fin D) × List (Fin D)) (k : Fin nO) (rs : TagRefsL nC) :
    qTabQ tagTr codeTr (qCellOf nb inK outK fwd) x z (true, k, rs) =
      reflectLocal (LabelProp.wordBits nb (outK k)) (LabelProp.wordBits nb (inK k))
        (fwd k (refConfigL z rs).1 (wiresLabel tagTr codeTr x (refConfigL z rs).2.1)
          ((refConfigL z rs).2.2.getD 0 labDflt) ((refConfigL z rs).2.2.getD 1 labDflt)) := rfl

end Cells

end SymPlGH.Evaluation.Ordinary.TypedRecord
