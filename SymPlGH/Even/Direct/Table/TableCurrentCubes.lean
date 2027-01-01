module

public import SymPlGH.Even.Direct.Table.TableCodeGates
public import SymPlGH.Even.Direct.Table.TableCodeLaws
public import SymPlGH.Even.Support.BankGates
public import SymPlGH.Problem.Native.NativeBankPathPacketRight

/-!
# The cubes of the packets of the currents for the codes

Lemma 14.24 (the opposite passages of `Q_s` do not depend on the source; the own gate and the
opposite gate). A current of a bank on the path `a → b` (a current at the
source one, a pad, a field current) passes its own strand by its own passage and the opposite strand by the
restriction of the mixed cable of the crossings at `a` and `b`; a code passes it by the restriction of the mixed
cable of its passages at `a` and `b` (Section 14). The own passage braids with the code from `c^a` to `c^b`
(`bankL_ownCube`, `bankR_ownCube`, from `bank_ownGate`); the opposite passage braids with the code with its passage
through the opposite strand at both ends (`bankL_oppositeCube`, `bankR_oppositeCube`, from `label_oppositeCube`),
which is the same at every source (`codeStrandL_eq`, `codeStrandR_eq`). So the packet of every current has the cubes
of both codes other than the class code with both strands (in TableCodeGatesOf: `EvenTableLetters.packetCodeCube_bankL`,
`packetCodeCube_bankR`, `packetCodeCube_padL`, `packetCodeCube_padR`, `packetCodeCube_fieldL`, `packetCodeCube_fieldR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Even.Support FieldReaderCycle
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

include fixed finite in
/-- **The passages of the codes through `A_L` do not depend on the source** (Lemma 14.24). -/
theorem codeStrandL_eq (a b : NativeSourceUnit period phasePeriod) (c : EntranceCode) (hc : c ≠ .classCode) :
    codeStrandL D DL DR C a c = codeStrandL D DL DR C b c := by
  cases c with
  | right => exact codeStrandL_right_eq D DL DR C fixed finite a b
  | left => rfl
  | classCode => exact (hc rfl).elim

include fixed finite in
/-- **The passages of the codes through `A_R` do not depend on the source** (Lemma 14.24). -/
theorem codeStrandR_eq (a b : NativeSourceUnit period phasePeriod) (c : EntranceCode) (hc : c ≠ .classCode) :
    codeStrandR D DL DR C a c = codeStrandR D DL DR C b c := by
  cases c with
  | right => rfl
  | left => exact codeStrandR_left_eq D DL DR C fixed finite a b
  | classCode => exact (hc rfl).elim

include E in
/-- **The own gate of a current of `Bank_L`** (Lemma 14.24: the own gate). -/
theorem bankL_ownCube (x : DL.Label) (a b : NativeSourceUnit period phasePeriod) (c : EntranceCode)
    (hc : c ≠ .classCode) :
    successiveCablePassage (ownPass D DL x)
        (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage (codeStrandL D DL DR C a c) (codeStrandL D DL DR C b c))) *
        (codeStrandL D DL DR C a c ⊗ₖ (1 : Matrix (Fin L.split.blockCount) (Fin L.split.blockCount) ℂ)) =
      ((1 : Matrix (Fin L.split.blockCount) (Fin L.split.blockCount) ℂ) ⊗ₖ codeStrandL D DL DR C b c) *
        successiveCablePassage (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage (codeStrandL D DL DR C a c) (codeStrandL D DL DR C b c))) (ownPass D DL x) := by
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR c) := entranceCodeType_nonempty D DL DR c
  have diag_a := codeStrandL_diag (D := D) (DL := DL) (DR := DR) (C := C) a c hc
  have diagB := codeStrandL_diag (D := D) (DL := DL) (DR := DR) (C := C) b c hc
  rw [← E.probeL_pass a c] at diag_a
  rw [← E.probeL_pass b c] at diagB
  have h := bank_ownGate D DL x (E.probeL a c) (E.probeL b c) diag_a diagB
  simpa only [E.probeL_pass] using h

include E in
/-- **The own gate of a current of `Bank_R`** (Lemma 14.24: the own gate). -/
theorem bankR_ownCube (y : DR.Label) (a b : NativeSourceUnit period phasePeriod) (c : EntranceCode)
    (hc : c ≠ .classCode) :
    successiveCablePassage (ownPass D DR y)
        (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage (codeStrandR D DL DR C a c) (codeStrandR D DL DR C b c))) *
        (codeStrandR D DL DR C a c ⊗ₖ (1 : Matrix (Fin T.split.blockCount) (Fin T.split.blockCount) ℂ)) =
      ((1 : Matrix (Fin T.split.blockCount) (Fin T.split.blockCount) ℂ) ⊗ₖ codeStrandR D DL DR C b c) *
        successiveCablePassage (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage (codeStrandR D DL DR C a c) (codeStrandR D DL DR C b c))) (ownPass D DR y) := by
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR c) := entranceCodeType_nonempty D DL DR c
  have diag_a := codeStrandR_diag (D := D) (DL := DL) (DR := DR) (C := C) a c hc
  have diagB := codeStrandR_diag (D := D) (DL := DL) (DR := DR) (C := C) b c hc
  rw [← E.probeR_pass a c] at diag_a
  rw [← E.probeR_pass b c] at diagB
  have h := bank_ownGate D DR y (E.probeR a c) (E.probeR b c) diag_a diagB
  simpa only [E.probeR_pass] using h

include fixed finite E in
/-- **The opposite gate of a current of `Bank_L`** (the square of a current with the opposite strand): the passage
of `A_R` through the current and the passage of the code braid, with the passage of the code through `A_R`, the same
at both ends. -/
theorem bankL_oppositeCube (x : DL.Label) (a b : NativeSourceUnit period phasePeriod) (c : EntranceCode)
    (hc : c ≠ .classCode) :
    successiveCablePassage
        (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control a).matrix)
            (checkerboardSourceCrossing (C.source DL.control b).matrix)))
        (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage (codeStrandL D DL DR C a c) (codeStrandL D DL DR C b c))) *
        (codeStrandR D DL DR C a c ⊗ₖ (1 : Matrix (Fin L.split.blockCount) (Fin L.split.blockCount) ℂ)) =
      ((1 : Matrix (Fin L.split.blockCount) (Fin L.split.blockCount) ℂ) ⊗ₖ codeStrandR D DL DR C b c) *
        successiveCablePassage
          (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
            (mixedProbePassage (codeStrandL D DL DR C a c) (codeStrandL D DL DR C b c)))
          (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
            (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control a).matrix)
              (checkerboardSourceCrossing (C.source DL.control b).matrix))) := by
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR c) := entranceCodeType_nonempty D DL DR c
  have h := D.label_oppositeCube DL x (fun t => E.probeL t c) (C.source DL.control) DR.control (E.exchangeR a c hc)
    a b (finite _ _)
  rw [E.exchangeR_exchange] at h
  simp only [E.probeL_pass] at h
  rw [codeStrandR_eq (D := D) (DL := DL) (DR := DR) (C := C) fixed finite b a c hc]
  exact h

include fixed finite E in
/-- **The opposite gate of a current of `Bank_R`** (the square of a current with the opposite strand): the passage
of `A_L` through the current and the passage of the code braid, with the passage of the code through `A_L`, the same
at both ends. -/
theorem bankR_oppositeCube (y : DR.Label) (a b : NativeSourceUnit period phasePeriod) (c : EntranceCode)
    (hc : c ≠ .classCode) :
    successiveCablePassage
        (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage (checkerboardSourceCrossing ((C.source DL.control a).mirrorSource DL.control).matrix)
            (checkerboardSourceCrossing ((C.source DL.control b).mirrorSource DL.control).matrix)))
        (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage (codeStrandR D DL DR C a c) (codeStrandR D DL DR C b c))) *
        (codeStrandL D DL DR C a c ⊗ₖ (1 : Matrix (Fin T.split.blockCount) (Fin T.split.blockCount) ℂ)) =
      ((1 : Matrix (Fin T.split.blockCount) (Fin T.split.blockCount) ℂ) ⊗ₖ codeStrandL D DL DR C b c) *
        successiveCablePassage
          (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
            (mixedProbePassage (codeStrandR D DL DR C a c) (codeStrandR D DL DR C b c)))
          (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
            (mixedProbePassage (checkerboardSourceCrossing ((C.source DL.control a).mirrorSource DL.control).matrix)
              (checkerboardSourceCrossing ((C.source DL.control b).mirrorSource DL.control).matrix))) := by
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR c) := entranceCodeType_nonempty D DL DR c
  have h := D.label_oppositeCube DR y (fun t => E.probeR t c) (fun t => (C.source DL.control t).mirrorSource DL.control)
    DL.control (E.exchangeL a c hc) a b (finite _ _)
  rw [E.exchangeL_exchange] at h
  simp only [E.probeR_pass] at h
  rw [codeStrandL_eq (D := D) (DL := DL) (DR := DR) (C := C) fixed finite b a c hc]
  exact h

end EvenTableLetters

end SymPlGH.Record.Direct
