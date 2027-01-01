module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLocalTables

/-!
# Finite cells at the labelled configurations of the codes, the bit coordinates and a square root of `-1`

Lemma 17.27 (Clifford summands: one bit `c` on a letter of
type Q, and the fourth roots of unity of the bit phases).

A finite cell read at the reflection flag, the kind, the tags, the label of the left face and the first two input wires
of a code (`qCellAt`) is a program on the enumerated exterior label, the two tuples of tags and the code (`qCellProgram`,
`qCellProgram_run`), as the local tables are (`qTblProgram`). The local table of a code is its cell (`qTabQ_eq_qCellAt`). A letter
with one or two bit coordinates has its bit as a list of `0` or `1` bits (`qBx`, `qBx_apply`). A square root of `-1`
in a field with an embedding reaching `i` is the preimage of `i` (`sqrtNegOne`), and a conjugation reading as complex
conjugation negates it (`conj_sqrtNegOne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record Strand LabelProp Ribbon

section Cell

variable {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] {D nC nO nJ : ℕ} [NeZero D] [NeZero nC]
  (eJ : J₀ ≃ Fin nJ) (tagTr : Fin D → G) (codeTr : Fin nC → G) {β : Type} (ob : BitEncoding β)
  (cell : Bool → Fin nO → Config D → J₀ → LabVal D nC → LabVal D nC → β)

/-- **A finite cell at the labelled configuration of a code**: the cell at the reflection flag, the kind, the tags of
the references, the label of the left face and the first two input wires. -/
def qCellAt (x : J₀) (z : List (Fin D) × List (Fin D)) (o : Bool × (Fin nO × TagRefsL nC)) : β :=
  cell o.1 o.2.1 (refConfigL z o.2.2).1 (wiresLabel tagTr codeTr x (refConfigL z o.2.2).2.1)
    ((refConfigL z o.2.2).2.2.getD 0 labDflt) ((refConfigL z o.2.2).2.2.getD 1 labDflt)

/-- **A finite cell at the labelled configurations of the codes, as a program** on the enumerated exterior label, the
two tuples of tags and the code. -/
def qCellProgram :
    Program ((Fin nJ × (List (Fin D) × List (Fin D))) × (Bool × (Fin nO × TagRefsL nC))) β
      (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
        (prodBitEncoding boolBitEncoding (refAtomLBits nO nC))) ob := by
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
  let c := ofFiniteDomain (qCellBits nO D nC nJ) ob
    fun p => cell p.1 p.2.1 p.2.2.1 (eJ.symm p.2.2.2.1) p.2.2.2.2.1 p.2.2.2.2.2
  exact c.comp (b.fanout (k.fanout (τ.fanout (lab.fanout ((get 0).fanout (get 1))))))

/-- **The cell program at an enumerated exterior label** is the cell at the exterior label it enumerates. -/
theorem qCellProgram_run (j : Fin nJ) (z : List (Fin D) × List (Fin D)) (o : Bool × (Fin nO × TagRefsL nC)) :
    (qCellProgram eJ tagTr codeTr ob cell).run ((j, z), o) = qCellAt tagTr codeTr cell (eJ.symm j) z o := by
  obtain ⟨b, k, rs⟩ := o
  obtain ⟨x, rfl⟩ := eJ.surjective j
  simp only [qCellProgram, Program.comp_run, Program.fanout_run, constant_run, ofFiniteDomain_run,
    projectFirst_run, projectSecond_run, refConfigLProgram_run, wiresLabelProgram_run, Equiv.symm_apply_apply,
    qCellAt]
  simp [selectFramedListGetD, List.getD_eq_getElem?_getD]

end Cell

section Bits

/-- **The bits of a letter with one or two bit coordinates**: none on one coordinate, one on two. -/
def qBx (μ nb : ℕ) (hμ : μ = 1 ∨ μ = 2) (hnb : nb = if μ = 2 then 1 else 0) : Fin μ ≃ (Fin nb → ZMod 2) where
  toFun t _ := (t.val : ZMod 2)
  invFun f := if h : nb = 0 then ⟨0, by omega⟩ else
    ⟨(f ⟨0, Nat.pos_of_ne_zero h⟩).val, by
      rcases hμ with rfl | rfl
      · simp at hnb; exact absurd hnb h
      · exact (f ⟨0, Nat.pos_of_ne_zero h⟩).isLt⟩
  left_inv t := by
    rcases hμ with rfl | rfl
    · simp only [show nb = 0 by simpa using hnb, ↓reduceDIte]
      exact Fin.ext (by have := t.isLt; omega)
    · have h1 : nb = 1 := by simpa using hnb
      simp only [h1, one_ne_zero, ↓reduceDIte]
      apply Fin.ext
      show ((t.val : ZMod 2) : ZMod 2).val = t.val
      rw [ZMod.val_natCast]
      exact Nat.mod_eq_of_lt t.isLt
  right_inv f := by
    funext k
    rcases hμ with rfl | rfl
    · have h0 : nb = 0 := by simpa using hnb
      subst h0
      exact k.elim0
    · have h1 : nb = 1 := by simpa using hnb
      subst h1
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
      subst hk
      simp only [one_ne_zero, ↓reduceDIte]
      exact ZMod.natCast_zmod_val _

end Bits

section Root

variable {K : Type} [Field K] (κ : K →+* ℂ) (f : ℂ → K)

/-- **A square root of `-1`**: the preimage of `i` under the section of the embedding. -/
def sqrtNegOne : K := f Complex.I

variable {κ f}

/-- The chosen square root of `-1` maps to `i`. -/
theorem sqrtNegOne_spec (hf : κ (f Complex.I) = Complex.I) : κ (sqrtNegOne f) = Complex.I := hf

/-- The chosen square root of `-1` squares to `-1`. -/
theorem sqrtNegOne_sq (hf : κ (f Complex.I) = Complex.I) : sqrtNegOne f ^ 2 = -1 := by
  apply κ.injective
  rw [map_pow, sqrtNegOne_spec hf, Complex.I_sq, map_neg, map_one]

/-- **A conjugation reading as complex conjugation negates the square root of `-1`.** -/
theorem conj_sqrtNegOne (hf : κ (f Complex.I) = Complex.I) (σ : K →+* K) (hσ : ∀ x, κ (σ x) = star (κ x)) :
    σ (sqrtNegOne f) = -sqrtNegOne f := by
  apply κ.injective
  rw [hσ, map_neg, sqrtNegOne_spec hf]
  exact Complex.conj_I

end Root

end SymPlGH.Evaluation.Ordinary.TypedRecord
