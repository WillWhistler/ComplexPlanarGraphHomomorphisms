module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZReadAlg
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZReadX

/-!
# The controlled projectors of the odd strands have algebraic entries

Lemma 17.29 (the record field contains the entries of the tables),
Theorem 17.23 (the total grade reader `Π_k` of the pair).

The hosts of the total grade reader of an odd strand (`readXM`: the group law of the code, the cabled passage of a pair
and the grade readers of the strand) and of the split of an odd strand and of its dual are algebraic. So the reader of
an odd strand at the refined tags is a diagram of algebraic generators (`rqDiagX_twoSided`), and the controlled
projector of an odd strand has algebraic entries at a chart of the record code letter with algebraic entries, when its
normalization is algebraic (`recordZReadX_mem_algNum`).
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
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-! ## The hosts -/

/-- The cabled passage of the code past a pair has algebraic entries. -/
theorem pairCrossM_mem_algNum : ∀ i j, pairCrossM P.tri i j ∈ algNum := fun _ _ =>
  sum_mem fun _ _ => mul_mem (fourCycle_mem_algNum P _ _) (fourCycle_mem_algNum P _ _)

/-- The action of a code leg on a strand has algebraic entries. -/
theorem actM_mem_algNum : ∀ i j, actM (n := L.order) i j ∈ algNum :=
  mul_apply_mem_algNum (ofEquiv_mem_algNum _)
    (mul_apply_mem_algNum (kronecker_apply_mem_algNum one_apply_mem_algNum
      (conjTranspose_apply_mem_algNum (classDiag_mem_algNum L.order))) (ofEquiv_mem_algNum _))

/-- The group law of the code has algebraic entries. -/
theorem addM_mem_algNum : ∀ i j, addM P.tri i j ∈ algNum :=
  mul_apply_mem_algNum (kronecker_apply_mem_algNum (conjTranspose_apply_mem_algNum (copyMatrix_mem_algNum L.order))
      one_apply_mem_algNum)
    (mul_apply_mem_algNum (kronecker_apply_mem_algNum
        (kronecker_apply_mem_algNum (actM_mem_algNum (L := L)) (actM_mem_algNum (L := L))) one_apply_mem_algNum)
      (mul_apply_mem_algNum (ofEquiv_mem_algNum _)
        (mul_apply_mem_algNum (kronecker_apply_mem_algNum one_apply_mem_algNum
            (kronecker_apply_mem_algNum (pairCrossM_mem_algNum P) one_apply_mem_algNum))
          (mul_apply_mem_algNum (ofEquiv_mem_algNum _)
            (mul_apply_mem_algNum (kronecker_apply_mem_algNum one_apply_mem_algNum
                (kronecker_apply_mem_algNum (copyMatrix_mem_algNum L.order) one_apply_mem_algNum))
              (mul_apply_mem_algNum (kronecker_apply_mem_algNum one_apply_mem_algNum
                  (classDiag_mem_algNum L.order))
                (conjTranspose_apply_mem_algNum (ofEquiv_mem_algNum _))))))))

/-- **The total grade reader of the pair has algebraic entries** (Lemma 17.8, `Π_k`). -/
theorem readXM_mem_algNum : ∀ i j, readXM P.tri P.atoms i j ∈ algNum :=
  mul_apply_mem_algNum (kronecker_apply_mem_algNum (addM_mem_algNum P) one_apply_mem_algNum)
    (mul_apply_mem_algNum (ofEquiv_mem_algNum _)
      (mul_apply_mem_algNum (kronecker_apply_mem_algNum one_apply_mem_algNum
          (kronecker_apply_mem_algNum (conjTranspose_apply_mem_algNum (pairCrossM_mem_algNum P))
            one_apply_mem_algNum))
        (mul_apply_mem_algNum (ofEquiv_mem_algNum _)
          (kronecker_apply_mem_algNum (readAM_mem_algNum P) (readAM_mem_algNum P)))))

/-- The entries of the class copy are algebraic. -/
theorem classCopy_mem_algNum (n : ℕ) (p : Fin n × Fin n) (C : Fin n) : classCopy (n := n) p C ∈ algNum := by
  unfold classCopy
  split_ifs
  exacts [one_mem _, zero_mem _]

/-- The split of an odd strand has algebraic entries. -/
theorem splitTilde_mem_algNum : ∀ i j, splitTilde P.tri P.φ₀ i j ∈ algNum :=
  mul_apply_mem_algNum (mul_apply_mem_algNum (kronecker_apply_mem_algNum (oddIso_mem_algNum P) one_apply_mem_algNum)
    (classCopy_mem_algNum L.order)) (conjTranspose_apply_mem_algNum (oddIso_mem_algNum P))

/-- The split of the dual odd strand has algebraic entries. -/
theorem splitDualTilde_mem_algNum (i : (Fin L.order × Fin L.order) × Fin L.order) (j : Fin L.order × Fin L.order) :
    splitDualTilde (n := L.order) i j ∈ algNum := by
  unfold splitDualTilde
  split_ifs
  exacts [one_mem _, zero_mem _]

/-! ## The reader of an odd strand -/

section Gens

variable (Pz : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even : PLetter L.period))
  (Word.letter (some CompiledLetter.even : PLetter L.period)))

/-- The total grade reader of an odd strand reads with algebraic entries. -/
theorem algGenX_readX : ∀ o : Bool, AlgGenX P words Pz (.old (.pal (.readX o)))
  | true => algGenX_pal P words Pz (.readX true) (readXM_mem_algNum P)
  | false => algGenX_pal P words Pz (.readX false) (readXM_mem_algNum P)

/-- The split of an odd strand reads with algebraic entries. -/
theorem algGenX_split : ∀ o : Bool, AlgGenX P words Pz (.old (.pal (.role (.split o) trivial)))
  | true => algGenX_pal P words Pz (.role (.split true) trivial) (by
      intro i j
      simp only [host, TypedRecord.CompiledRole.input, TypedRecord.CompiledRole.output, roleHost]
      exact retype_mem_algNum _ _ _ (splitTilde_mem_algNum P) i j)
  | false => algGenX_pal P words Pz (.role (.split false) trivial) (by
      intro i j
      simp only [host, TypedRecord.CompiledRole.input, TypedRecord.CompiledRole.output, roleHost]
      exact retype_mem_algNum _ _ _ (splitDualTilde_mem_algNum (L := L)) i j)

/-- The read projections of an odd strand into its pair and back read with algebraic entries. -/
theorem algGenX_pairOpen (o : Bool) : AlgGenX P words Pz (.pairOpen o) :=
  statePalette_read_mem_algNum P words (pairOpenG P words o)
    fun i j => mul_apply_mem_algNum (fun i j => iota_mem_algNum P (some (CompiledLetter.odd o)) i j)
      (conjTranspose_apply_mem_algNum fun i j => iota_mem_algNum P (some (CompiledLetter.odd o)) i j) i j

/-- The pair closing generator has algebraic entries. -/
theorem algGenX_pairClose (o : Bool) : AlgGenX P words Pz (.pairClose o) :=
  statePalette_read_mem_algNum P words (pairCloseG P words o)
    fun i j => mul_apply_mem_algNum (fun i j => iota_mem_algNum P (some (CompiledLetter.odd o)) i j)
      (conjTranspose_apply_mem_algNum fun i j => iota_mem_algNum P (some (CompiledLetter.odd o)) i j) i j

/-- The left action of the strand on the dual odd strand reads with algebraic entries. -/
theorem algGenX_leftDual : AlgGenX P words Pz .leftDual :=
  statePalette_read_mem_algNum P words (leftActDualG P words) fun i j => by
    change leftActDualTilde P.tri P.φ₀ i j ∈ algNum
    unfold leftActDualTilde
    refine mul_apply_mem_algNum (mul_apply_mem_algNum (oddDualIso_mem_algNum P) (fun C p => ?_))
      (conjTranspose_apply_mem_algNum (kronecker_apply_mem_algNum one_apply_mem_algNum (oddDualIso_mem_algNum P))) i j
    unfold classLeftAct
    split_ifs
    exacts [one_mem _, zero_mem _]

variable {P words}

/-- The split of an odd strand is a diagram of algebraic generators. -/
theorem splitDiag_twoSided (o : Bool) : (splitDiag L words o).TwoSided (AlgGenX P words Pz) :=
  .comp (.adjoint (.unitR _)) (.comp (.gen _ (algGenX_split P words Pz o)) (.tensor (.id _) (.unitR _)))

/-- The left action of the strand on an odd strand is a diagram of algebraic generators. -/
theorem leftActDiagX_twoSided : ∀ o : Bool, (leftActDiagX L words o).TwoSided (AlgGenX P words Pz)
  | true => .comp (.tensor (.id _) (.gen _ (algGenX_pairOpen P words Pz true)))
      (.comp (.adjoint (.assoc _ _ _)) (.comp (.tensor (.gen _ (algGenX_mulA P words Pz)) (.id _))
        (.gen _ (algGenX_pairClose P words Pz true))))
  | false => .gen _ (algGenX_leftDual P words Pz)

/-- The two centre readers of an odd strand are a diagram of algebraic generators. -/
theorem rqSplitDiag_twoSided (o : Bool) : (rqSplitDiag L words o).TwoSided (AlgGenX P words Pz) :=
  .comp (.adjoint (leftActDiagX_twoSided Pz o))
    (.comp (.tensor (.id _) (.comp (splitDiag_twoSided Pz o) (.adjoint (crossDiag_twoSided Pz _ _))))
      (.adjoint (.assoc _ _ _)))

/-- **The reader of an odd strand at the refined tags is a diagram of algebraic generators.** -/
theorem rqDiagX_twoSided (o : Bool) : (rqDiagX L words o).TwoSided (AlgGenX P words Pz) :=
  .comp (.gen _ (algGenX_readX P words Pz o))
    (.comp (.tensor (.id _) (rqSplitDiag_twoSided Pz o)) (.adjoint (.assoc _ _ _)))

end Gens

variable {P words}

/-- **The controlled projector of an odd strand at the refined tags has algebraic entries** (Lemma 17.26), at a chart of
the record code letter with algebraic entries and an algebraic normalization. -/
theorem recordZReadX_mem_algNum (Z : ZChart P words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a)) (o : Bool) {cX : ℂ}
    (hc : cX ∈ algNum) (i j) : recordZReadX P words Z o cX i j ∈ algNum := by
  rw [recordZReadX, Matrix.smul_apply, smul_eq_mul]
  refine mul_mem hc ?_
  exact mul_apply_mem_algNum (mul_apply_mem_algNum
    (conjTranspose_apply_mem_algNum fun i j =>
      mem_algNum.mpr (zChartX_algebraic Z hZ (.tensor (Word.letter none) (.letter (some (CompiledLetter.odd o)))) i j))
    (read'_mem_algNum (recordPaletteX P words Z.proj) (fun _ h => h) (rqDiagX_twoSided Z.proj o)))
    (fun i j => mem_algNum.mpr (zChartX_algebraic Z hZ (.letter (some (CompiledLetter.odd o))) i j)) i j

end SymPlGH.Evaluation.Ordinary.Palette
