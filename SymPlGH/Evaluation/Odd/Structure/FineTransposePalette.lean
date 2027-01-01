module

public import SymPlGH.Evaluation.Odd.Structure.SHostBraid

/-!
# The transposed fine palette and the T-form braid of `R_R` (Section 15)

Lemma 15.16, Section 15 (the shore exchange).

* `PlacedUnaryField.swapShoresR`: a placed right field read on the transposed palette, a left field of the same grade
  (the converse of `PlacedUnaryField.swapShores`);
* `SupportFinePalette.transpose`: the fine palette of the transposed presentation, for the core `Hᵀ` with the
  supports exchanged;
* `SupportFinePalette.braid_right`: **the T-form braid of `R_R`**: the library formula of the right fine
  self-passage at the left flat field satisfies the Step-2 braid with the four-cycle and the transit of the T-form,
  the braid of `R_L` on the transposed palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

section Swap

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A placed right field read on the transposed palette, where it is a left field of the same grade. -/
def PlacedUnaryField.swapShoresR {grade : ZMod (R.shoreOrder true)} {table : Fin r → P.field.K}
    (A : PlacedUnaryField R true grade (table ∘ rightUnaryIndex)) :
    PlacedUnaryField R.transpose false grade (table ∘ leftUnaryIndex) where
  gadget := A.gadget.swapShores (fun _ => rfl)
  scale := A.scale
  scaleLive := A.scaleLive
  compensated := by
    have h := A.compensated
    rw [ResidueBoundaryGadget.unaryCurrent_right] at h
    rw [ResidueBoundaryGadget.unaryCurrent_left]
    convert h using 2
    rw [ResidueBoundaryGadget.swapShores_portCurrent]
    rfl
  read x := by
    rcases x with ⟨a | b, typed⟩
    · have swap := A.gadget.swapShores_tensor (fun _ => rfl) (fun _ => Sum.inr a)
      have read := A.read ⟨Sum.inr a, rfl⟩
      exact swap.trans (read.trans rfl)
    · cases typed

end Swap

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MaskedDoubleHadamardForm
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Kronecker

variable {q : ℕ}

/-- **The transposed fine palette** (Section 15, the shore exchange): the fine palette of the transposed presentation
and palette, for the core `Hᵀ` with the supports exchanged; its right mask and flat field are the left ones of the
palette, and conversely. -/
def _root_.SymPlGH.TwoSorted.SupportFinePalette.transpose {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T) : SupportFinePalette Hᵀ T S where
  presentation := X.presentation.transpose
  palette := X.palette.transpose
  core := by
    ext i j
    exact congrFun (congrFun X.core j) i
  hadamard := X.hadamard.transpose
  common := X.common.symm
  periodic a b := by
    change X.presentation.block b a ^ X.palette.rightOrder = 1
    rw [X.common]
    exact X.periodic b a
  mirror := X.mirror.swapShores
  power a b := X.power b a
  edge a b := X.edge b a
  left := X.right
  right := X.left
  conj := X.conj
  keep := X.keep
  finite := fun word => ResidueBoundaryGadget.finite_rays_transpose X.palette (fun i => !word i) word
    (fun i => (Bool.not_not (word i)).symm) (X.finite _)
  sLive := X.tLive
  tLive := X.sLive
  rootL := X.rootR
  rootR := X.rootL
  readRootL := X.readRootR
  readRootR := X.readRootL
  maskR := X.maskL
  placedMaskR := X.placedMaskL.swapShores
  readMaskR := X.readMaskL
  fieldR := X.fieldL
  placedFieldR := X.placedFieldL.swapShores
  offR := X.offL
  unitR := X.unitL
  maskL := X.maskR
  placedMaskL := X.placedMaskR.swapShoresR
  readMaskL := X.readMaskR
  fieldL := X.fieldR
  placedFieldL := X.placedFieldR.swapShoresR
  offL := X.offR
  unitL := X.unitR

/-- **The T-form braid of the right fine self-passage** (Lemma 15.16): the library formula of `R_R` at
the left flat field satisfies the braid with the four-cycle and the transit of the T-form chart; it is the braid
of `R_L` on the transposed fine palette (`SupportFinePalette.braid`). -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.braid_right {H : Matrix (Fin q) (Fin q) ℂ}
    {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T) (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) (hadamard : H.IsHadamard)
    [Nonempty T] :
    ((1 : Matrix T T ℂ) ⊗ₖ fourCycleS CL FL hadamard.transpose) * (Carrier.assocMat T T (Fin q))ᴴ *
        (restrictProbePassage FL.referenceSourceEndInclusion (reverseEndPassage (checkerboardMatePassage
          (FL.chargedFineCrossing fun t : T => X.presentation.field.complexEmbedding
            (X.fieldL (CL.column.symm (CL.referenceClass, t)))))) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        Carrier.assocMat T T (Fin q) * ((1 : Matrix T T ℂ) ⊗ₖ (transitS CL FL hadamard.transpose)ᴴ) =
      (Carrier.assocMat T (Fin q) T)ᴴ * ((transitS CL FL hadamard.transpose)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
        Carrier.assocMat (Fin q) T T * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
          restrictProbePassage FL.referenceSourceEndInclusion (reverseEndPassage (checkerboardMatePassage
            (FL.chargedFineCrossing fun t : T => X.presentation.field.complexEmbedding
              (X.fieldL (CL.column.symm (CL.referenceClass, t))))))) *
        (Carrier.assocMat (Fin q) T T)ᴴ * (fourCycleS CL FL hadamard.transpose ⊗ₖ (1 : Matrix T T ℂ)) *
        Carrier.assocMat T (Fin q) T := by
  obtain ⟨F, h1, h2, -, -, -, -, -, -, hRL, -⟩ := X.transpose.exists_fineFamilyRL CL FL CR FR
  have hb := SupportFinePalette.braid X.transpose CL FL hadamard.transpose F h1 h2
  rw [hRL] at hb
  exact hb

end SymPlGH.Evaluation.Odd
