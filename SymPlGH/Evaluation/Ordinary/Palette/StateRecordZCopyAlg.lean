module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZReadXAlg
public import SymPlGH.Evaluation.Ordinary.Palette.StateProductPoints
public import SymPlGH.Evaluation.Symmetric.OpenedCodePowers

/-!
# The copy of the record code letter and the code blocks of its readers are algebraic

Theorem 17.23 (the scale of a component), Lemma 17.29 (the record field contains the entries of the tables).

The coproduct of the code reads as the copyable basis of the code atoms, so it is algebraic; with an algebraic
projection of the strand, the copy of the record code letter is a diagram of algebraic generators
(`copyDiag_twoSided`), and it has algebraic entries at a chart of the record code letter with algebraic entries
(`recordZCopy_mem_algNum`). The code block of a reader with algebraic entries for a copy with algebraic entries has
algebraic entries (`codeBlockH_mem_algNum`), and its powers have finitely many rays (`codeBlockH_finitePowerRays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum star_mem_algNum)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-! ## The copy of the record code letter -/

/-- The diagonal copy of a finite type has algebraic entries. -/
theorem copyMatrix_apply_mem_algNum {X : Type} [DecidableEq X] (i : X × X) (j : X) :
    SymPlGH.Evaluation.Frames.copyMatrix X i j ∈ algNum := by
  unfold SymPlGH.Evaluation.Frames.copyMatrix
  split_ifs
  exacts [one_mem _, zero_mem _]

section Gens

variable (Pz : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even : PLetter L.period))
  (Word.letter (some CompiledLetter.even : PLetter L.period)))

/-- The coproduct of the code reads with algebraic entries: the adjoint product of the copyable basis of the code
atoms. -/
theorem algGenX_copy : AlgGenX P words Pz (.old .copy) := by
  refine statePalette_read_mem_algNum P words _ fun i j => ?_
  change ((basisMul (codeIso P.atoms))ᴴ) i j ∈ algNum
  refine conjTranspose_apply_mem_algNum (fun a b => ?_) i j
  unfold basisMul
  exact mul_apply_mem_algNum (mul_apply_mem_algNum (codeIso_mem_algNum P)
    (conjTranspose_apply_mem_algNum copyMatrix_apply_mem_algNum))
    (kronecker_apply_mem_algNum (conjTranspose_apply_mem_algNum (codeIso_mem_algNum P))
      (conjTranspose_apply_mem_algNum (codeIso_mem_algNum P))) a b

/-- An algebraic projection of the strand reads with algebraic entries. -/
theorem algGenX_proj (hPz : ∀ i j, Pz.1 i j ∈ algNum) : AlgGenX P words Pz .proj := hPz

variable {P words}

/-- The exchange of the middle factors of two tensors is a diagram of algebraic generators. -/
theorem midSwap_twoSided (X₁ X₂ Y₁ Y₂ : Word (PLetter L.period)) :
    (midSwap (words := words) X₁ X₂ Y₁ Y₂).TwoSided (AlgGenX P words Pz) :=
  .comp (.assoc _ _ _) (.comp (.tensor (.id _) (.adjoint (.assoc _ _ _)))
    (.comp (.tensor (.id _) (.tensor (crossDiag_twoSided Pz _ _) (.id _)))
      (.comp (.tensor (.id _) (.assoc _ _ _)) (.adjoint (.assoc _ _ _)))))

/-- **The copy of the record code letter is a diagram of algebraic generators**, at an algebraic projection of the
strand. -/
theorem copyDiag_twoSided (hPz : ∀ i j, Pz.1 i j ∈ algNum) :
    (copyDiag (L := L) (words := words)).TwoSided (AlgGenX P words Pz) :=
  .comp (.tensor (.gen _ (algGenX_copy P words Pz))
      (.tensor (.comp (.adjoint (.gen _ (algGenX_mulA P words Pz)))
          (.tensor (.gen _ (algGenX_proj P words Pz hPz)) (.gen _ (algGenX_proj P words Pz hPz))))
        (.comp (.adjoint (.gen _ (algGenX_mulA P words Pz)))
          (.tensor (.gen _ (algGenX_proj P words Pz hPz)) (.gen _ (algGenX_proj P words Pz hPz))))))
    (.comp (.tensor (.id _) (midSwap_twoSided Pz _ _ _ _)) (midSwap_twoSided Pz _ _ _ _))

end Gens

/-- **The copy of the record code letter has algebraic entries** (Lemma 17.26), at a chart of the record code letter
with algebraic entries, an algebraic projection of the strand and an algebraic normalization. -/
theorem recordZCopy_mem_algNum (Z : ZChart P words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hPz : ∀ i j, Z.proj.1 i j ∈ algNum) {cCopy : ℂ} (hc : cCopy ∈ algNum) (cCounit : ℂ) (i j) :
    (recordZCodeOps P words Z cCopy cCounit).copy i j ∈ algNum := by
  change (cCopy • (recordZPalette P words Z).read' (X := Word.letter none)
    (Y := .tensor (Word.letter none) (Word.letter none)) (.gen copyDiag)) i j ∈ algNum
  rw [Matrix.smul_apply, smul_eq_mul]
  refine mul_mem hc ?_
  exact mul_apply_mem_algNum (mul_apply_mem_algNum
    (conjTranspose_apply_mem_algNum fun i j =>
      mem_algNum.mpr (zChartX_algebraic Z hZ (.tensor (Word.letter none) (Word.letter none)) i j))
    (read'_mem_algNum (recordPaletteX P words Z.proj) (fun _ h => h) (copyDiag_twoSided Z.proj hPz)))
    (fun i j => mem_algNum.mpr (zChartX_algebraic Z hZ (Word.letter none) i j)) i j

/-! ## The code blocks of the readers -/

section Blocks

variable {Λ : Type} {F : Alphabet (Option Λ)} {y : Λ}

/-- **The code block of a reader has algebraic entries** when the copy and the reader have. -/
theorem codeBlockH_mem_algNum (copy : F.homSpan (.letter none) (.tensor (.letter none) (.letter none)))
    (rd : F.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hcopy : ∀ i j, copy.1 i j ∈ algNum) (hrd : ∀ i j, rd.1 i j ∈ algNum) :
    ∀ i j, (GeneratedReading.codeBlockH copy rd).1 i j ∈ algNum :=
  mul_apply_mem_algNum (kronecker_apply_mem_algNum (conjTranspose_apply_mem_algNum hcopy) one_apply_mem_algNum)
    (mul_apply_mem_algNum (conjTranspose_apply_mem_algNum fun i j => ofEquiv_mem_algNum _ i j)
      (kronecker_apply_mem_algNum one_apply_mem_algNum hrd))

/-- **The powers of the code block of a ray-realized reader have finitely many rays** for a ray-realized copy, in a
palette with finitely many rays of diagrams at the word of the block. -/
theorem codeBlockH_finitePowerRays (copy : F.homSpan (.letter none) (.tensor (.letter none) (.letter none)))
    (rd : F.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hcopy : RReal (F := F) copy.1) (hrd : RReal (F := F) rd.1)
    (raw : (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen (.tensor (.letter none) (.letter (some y)))
      (.tensor (.letter none) (.letter (some y))) → _)).Finite) :
    SymPlGH.Evaluation.Frames.FinitePowerRays (GeneratedReading.codeBlockH copy rd).1 :=
  finitePowerRays_of_rReal (GeneratedReading.codeBlockH_rReal copy rd hcopy hrd) raw

end Blocks

end SymPlGH.Evaluation.Ordinary.Palette
