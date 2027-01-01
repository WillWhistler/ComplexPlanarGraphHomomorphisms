module

public import SymPlGH.Even.Direct.Even.EvenTableLetters
public import SymPlGH.Even.Support.CableSymm
public import SymPlGH.Even.Support.CarryGates
public import SymPlGH.Even.Support.RailBraid

/-!
# The laws of the passages of the codes through the strands

See Section 14. The passages `c^t` of the two codes other than the class code through the two strands are the own
rectangles and the restrictions of the cables of the crossings (`codeStrandL`, `codeStrandR`). Each carries the COPY
diagonal of its strand through its cable (`EvenTableLetters.codeStrandL_diag`, `codeStrandR_diag`): the own
rectangle by its symmetric blocks, the restricted cable by `restrictCable_adjoint_diag`. Each is the inverse of a
passage with projection blocks (`codeStrandL_adjointBlocks`, `codeStrandR_adjointBlocks`), so it is natural for the
COPY of its strand, and the probe placement of the code through the strand is a placed exchange of the code with the
host of the strand (`EvenTableLetters.exchangeL`, `exchangeR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Even.Support FieldReaderCycle
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The passages through `A_L` are inverses of passages with projection blocks** (Section 13): the own
rectangle of `Q_L` and the restriction of the cable of the crossing to the atoms of `Q_R`. -/
theorem codeStrandL_adjointBlocks (t : NativeSourceUnit period phasePeriod) (c : EntranceCode)
    (hc : c ≠ .classCode) :
    ∃ O : Matrix (EntranceCodeType D (L := L) (T := T) DR c × Fin q) (Fin q × EntranceCodeType D (L := L) (T := T) DR c) ℂ,
      CheckerboardBlockProjections O ∧ (∀ w u, (passageBlock O w u)ᵀ = passageBlock O u w) ∧
        codeStrandL D DL DR C t c = Oᴴ := by
  have : Nonempty (Fin T.split.blockCount) := ⟨DR.root⟩
  have : Nonempty (Fin L.split.blockCount) := ⟨DL.root⟩
  cases c with
  | right =>
    exact ⟨restrictProbePassage (T.codeAtomProbeChart DR.root)
        (successiveCablePassage (checkerboardSourceCrossing (C.source DL.control t).matrix)
          (checkerboardSourceCrossing (C.source DL.control t).matrix))ᴴ,
      restrictCable_blocks _ (checkerboardSourceCrossing_turn _)
        (checkerboardSourceCrossing_adjoint_blocks (C.source DL.control t).hadamard) _
        (T.codeAtomProbeChart_isometry DR.root)
        (T.signedMatrixEnd_keeps_code (crossingPassage DL.control (C.source DL.control t)) DR.control DR.root
          DR.finiteHost),
      restrictCable_block_symm _ (checkerboardSourceCrossing_turn _) _ (codeAtomProbeChart_star_swap T DR.root),
      rfl⟩
  | left => exact ⟨codeOwnPass DL, codeOwnPass_blocks, codeOwnPass_symm, rfl⟩
  | classCode => exact (hc rfl).elim

/-- **The passages through `A_R` are inverses of passages with projection blocks** (Section 13): the own
rectangle of `Q_R` and the restriction of the cable of the mirrored crossing to the atoms of `Q_L`. -/
theorem codeStrandR_adjointBlocks (t : NativeSourceUnit period phasePeriod) (c : EntranceCode)
    (hc : c ≠ .classCode) :
    ∃ O : Matrix (EntranceCodeType D (L := L) (T := T) DR c × Fin q) (Fin q × EntranceCodeType D (L := L) (T := T) DR c) ℂ,
      CheckerboardBlockProjections O ∧ (∀ w u, (passageBlock O w u)ᵀ = passageBlock O u w) ∧
        codeStrandR D DL DR C t c = Oᴴ := by
  have : Nonempty (Fin T.split.blockCount) := ⟨DR.root⟩
  have : Nonempty (Fin L.split.blockCount) := ⟨DL.root⟩
  cases c with
  | right => exact ⟨codeOwnPass DR, codeOwnPass_blocks, codeOwnPass_symm, rfl⟩
  | left =>
    exact ⟨restrictProbePassage (L.codeAtomProbeChart DL.root)
        (successiveCablePassage (checkerboardSourceCrossing ((C.source DL.control t).mirrorSource DL.control).matrix)
          (checkerboardSourceCrossing ((C.source DL.control t).mirrorSource DL.control).matrix))ᴴ,
      restrictCable_blocks _ (checkerboardSourceCrossing_turn _)
        (checkerboardSourceCrossing_adjoint_blocks ((C.source DL.control t).mirrorSource DL.control).hadamard) _
        (L.codeAtomProbeChart_isometry DL.root)
        (L.signedMatrixEnd_keeps_code (crossingPassage DR.control ((C.source DL.control t).mirrorSource DL.control))
          DL.control DL.root DL.finiteHost),
      restrictCable_block_symm _ (checkerboardSourceCrossing_turn _) _ (codeAtomProbeChart_star_swap L DL.root),
      rfl⟩
  | classCode => exact (hc rfl).elim

/-- **The passages of the codes through `A_L` carry the COPY diagonal of the strand** (Lemma 14.24). -/
theorem codeStrandL_diag (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) (hc : c ≠ .classCode) :
    mixedProbePassage (codeStrandL D DL DR C t c) (codeStrandL D DL DR C t c) *
        ((1 : Matrix (EntranceCodeType D (L := L) (T := T) DR c) (EntranceCodeType D (L := L) (T := T) DR c) ℂ) ⊗ₖ
          coordinateCopy (C := Fin q)) =
      (coordinateCopy (C := Fin q) ⊗ₖ
        (1 : Matrix (EntranceCodeType D (L := L) (T := T) DR c) (EntranceCodeType D (L := L) (T := T) DR c) ℂ)) *
        codeStrandL D DL DR C t c := by
  obtain ⟨O, blocks, symm, e⟩ := codeStrandL_adjointBlocks (D := D) (DL := DL) (DR := DR) (C := C) t c hc
  rw [e]
  exact mixed_adjoint_diag O blocks symm

/-- **The passages of the codes through `A_R` carry the COPY diagonal of the strand** (Lemma 14.24). -/
theorem codeStrandR_diag (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) (hc : c ≠ .classCode) :
    mixedProbePassage (codeStrandR D DL DR C t c) (codeStrandR D DL DR C t c) *
        ((1 : Matrix (EntranceCodeType D (L := L) (T := T) DR c) (EntranceCodeType D (L := L) (T := T) DR c) ℂ) ⊗ₖ
          coordinateCopy (C := Fin q)) =
      (coordinateCopy (C := Fin q) ⊗ₖ
        (1 : Matrix (EntranceCodeType D (L := L) (T := T) DR c) (EntranceCodeType D (L := L) (T := T) DR c) ℂ)) *
        codeStrandR D DL DR C t c := by
  obtain ⟨O, blocks, symm, e⟩ := codeStrandR_adjointBlocks (D := D) (DL := DL) (DR := DR) (C := C) t c hc
  rw [e]
  exact mixed_adjoint_diag O blocks symm

/-- **The probe of a code through `A_L` is natural for the COPY of the strand** (Lemmas 13.4 and 14.13). -/
theorem probeL_copyRight (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) (hc : c ≠ .classCode) :
    MatrixPassNatural (successiveCablePassage (secondProbeExchange (E.probeL t c).passage)
      (secondProbeExchange (E.probeL t c).passage)) (secondProbeExchange (E.probeL t c).passage)
      (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨O, blocks, -, e⟩ := codeStrandL_adjointBlocks (D := D) (DL := DL) (DR := DR) (C := C) t c hc
  rw [E.probeL_pass t c, e]
  exact copyRight_of_adjointBlocks O blocks

/-- **The probe of a code through `A_R` is natural for the COPY of the strand** (Lemmas 13.4 and 14.13). -/
theorem probeR_copyRight (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) (hc : c ≠ .classCode) :
    MatrixPassNatural (successiveCablePassage (secondProbeExchange (E.probeR t c).passage)
      (secondProbeExchange (E.probeR t c).passage)) (secondProbeExchange (E.probeR t c).passage)
      (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨O, blocks, -, e⟩ := codeStrandR_adjointBlocks (D := D) (DL := DL) (DR := DR) (C := C) t c hc
  rw [E.probeR_pass t c, e]
  exact copyRight_of_adjointBlocks O blocks

/-- **The code passes the host of `A_L` by a placed exchange** (Lemma 14.24: the opposite gate): its probe placement
through `A_L` at the source `t`. -/
def exchangeL (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) (hc : c ≠ .classCode) :
    NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding (entranceCodeWord c)
      (fun _ : Fin 1 => false) (entranceCodeChart D DL DR C c)
      (physicalPinChart (singleHostNumbering (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q))) :=
  (E.probeL t c).toExchange (E.probeL_copyRight t c hc)

/-- The left exchange of a code other than the class code is its left code strand. -/
theorem exchangeL_exchange (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) (hc : c ≠ .classCode) :
    (E.exchangeL t c hc).exchange = codeStrandL D DL DR C t c :=
  E.probeL_pass t c

/-- **The code passes the host of `A_R` by a placed exchange** (Lemma 14.24: the opposite gate): its probe placement
through `A_R` at the source `t`. -/
def exchangeR (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) (hc : c ≠ .classCode) :
    NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding (entranceCodeWord c)
      (fun _ : Fin 1 => true) (entranceCodeChart D DL DR C c)
      (physicalPinChart (singleHostNumbering (FieldReaderCycle.rightCarryColour q q))) :=
  (E.probeR t c).toExchange (E.probeR_copyRight t c hc)

/-- The right exchange of a code other than the class code is its right code strand. -/
theorem exchangeR_exchange (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) (hc : c ≠ .classCode) :
    (E.exchangeR t c hc).exchange = codeStrandR D DL DR C t c :=
  E.probeR_pass t c

end EvenTableLetters

end SymPlGH.Record.Direct
