module

public import SymPlGH.Evaluation.Ordinary.Record.StrandFold
public import SymPlGH.Statement.SquareMatrixFoldProgram
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Problem.Planar.PlanarHomAnswerWriter
public import SymPlGH.Evaluation.Ordinary.Record.Flatten

/-!
# The value of a strand program as one costed program

Lemma 17.27, matrix summands: for a fixed table of matrices over a presented field, the value
of a valid closed strand program, given by its move codes, is computed by one costed program
(`strandValueProgram`): the list steps (`stepFoldProgram`), then the trace of the word of every
closed curve (`squareMatrixWordTraceProgram`), the product of the curve values, and the sign of the
constant (`strandValueProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured PlanarCounting.Statement

namespace Strand

variable {m : ℕ}

/-- The list step does not depend on the dimension. -/
theorem stepL_indep {d : ℕ} [NeZero d] (c : CState m) (μ : SMove m × ZMod 2) :
    c.stepL (d := d) μ = c.stepL (d := 1) μ := by
  obtain ⟨mv, s⟩ := μ
  cases mv <;> simp only [CState.stepL, mergeLam_eq]

/-- Folding list steps does not depend on the dimension. -/
theorem foldl_stepL_indep {d : ℕ} [NeZero d] (ms : List (SMove m × ZMod 2)) (c : CState m) :
    ms.foldl (fun c μ => c.stepL (d := d) μ) c = ms.foldl (fun c μ => c.stepL (d := 1) μ) c := by
  induction ms generalizing c with
  | nil => rfl
  | cons μ ms ih => simp only [List.foldl_cons, stepL_indep]

variable (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K)

/-- The index of a letter. -/
def letterIndex (m : ℕ) : Letter m ≃ Fin (Fintype.card (Letter m)) := Fintype.equivFin _

/-- The matrices of the letters, by index. -/
def letterTable : Fin (Fintype.card (Letter m)) → Matrix (Fin d) (Fin d) L.toValueCodecPresentation.K :=
  fun j => letterMat (K := L.K) par T ((letterIndex m).symm j)

/-- **The trace of the matrix of a word.** -/
def wordTraceProgram : Program (List (Letter m)) L.K (wordBits m) L.toValueCodecPresentation.bitEncoding :=
  (SymPlGH.Statement.squareMatrixWordTraceProgram L.toValueCodecPresentation d (letterTable L par T)).comp
    (mapFramedList (ofFiniteDomain (letterBits m) (finBitEncoding _) (letterIndex m)))

set_option backward.isDefEq.respectTransparency false in
/-- The word trace program computes the trace of the word matrix. -/
theorem wordTraceProgram_run (w : List (Letter m)) :
    (wordTraceProgram L par T).run w = (wordMat (K := L.K) par T w).trace := by
  simp only [wordTraceProgram, Program.comp_run, mapFramedList_run,
    SymPlGH.Statement.squareMatrixWordTraceProgram_run, List.map_map, wordMat]
  congr 3
  funext l
  simp only [Function.comp, ofFiniteDomain_run, letterTable, Equiv.symm_apply_apply]

/-- **The value of a closed curve.** -/
def curveProgram : Program (List (Letter m) × ZMod 2) L.K (arcBits m)
    L.toValueCodecPresentation.bitEncoding := by
  let V := L.toValueCodecPresentation.bitEncoding
  let tr := (wordTraceProgram L par T).comp (projectFirst (wordBits m) zBits)
  let zero := (ofFiniteDomain zBits boolBitEncoding fun z : ZMod 2 => decide (z = 0)).comp
    (projectSecond (wordBits m) zBits)
  exact (selectByBool V).comp (zero.fanout (tr.fanout (L.toValueCodecPresentation.negationProgram.comp tr)))

set_option backward.isDefEq.respectTransparency false in
/-- The curve program computes the value of a closed curve. -/
theorem curveProgram_run (c : List (Letter m) × ZMod 2) :
    (curveProgram L par T).run c = curveVal (K := L.K) par T c := by
  have key : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases key c.2 with h | h <;>
    simp [curveProgram, wordTraceProgram_run, curveVal, bitSign, h,
      SymPlGH.Statement.Presentation.negationProgram]

/-- **The value of the final list state**: the product of the curve values times the sign of the
constant. -/
def finalValueProgram : Program (CState m) L.K (cstateBits m) L.toValueCodecPresentation.bitEncoding := by
  let V := L.toValueCodecPresentation.bitEncoding
  let curves : Program (CState m) _ (cstateBits m) _ :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond (listBitEncoding slotBits) _))
  let const : Program (CState m) _ (cstateBits m) zBits :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond (listBitEncoding slotBits) _))
  let prod := L.toValueCodecPresentation.fieldListProduct.comp ((mapFramedList (curveProgram L par T)).comp curves)
  let zero := (ofFiniteDomain zBits boolBitEncoding fun z : ZMod 2 => decide (z = 0)).comp const
  exact (selectByBool V).comp (zero.fanout (prod.fanout (L.toValueCodecPresentation.negationProgram.comp prod)))

set_option backward.isDefEq.respectTransparency false in
/-- The final value program computes the product of the curve values. -/
theorem finalValueProgram_run (c : CState m) :
    (finalValueProgram L par T).run c =
      (c.2.2.1.map (curveVal (K := L.K) par T)).prod * bitSign c.2.2.2 := by
  have key : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hm : c.2.2.1.map (curveProgram L par T).run = c.2.2.1.map (curveVal (K := L.K) par T) :=
    List.map_congr_left fun x _ => curveProgram_run L par T x
  rcases key c.2.2.2 with h | h <;>
    simp [finalValueProgram, hm, bitSign, h, SymPlGH.Statement.Presentation.negationProgram]

/-- **The value of a strand program from its move codes.** -/
def strandValueProgram : Program (List (MoveCode m)) L.K (listBitEncoding (moveCodeBits m))
    L.toValueCodecPresentation.bitEncoding :=
  (finalValueProgram L par T).comp (stepFoldProgram.comp
    ((constant (listBitEncoding (moveCodeBits m)) (cstateBits m) CState.empty).fanout
      (Program.identity (listBitEncoding (moveCodeBits m)))))

set_option backward.isDefEq.respectTransparency false in
/-- The strand value program computes the value of a valid strand program. -/
theorem strandValueProgram_run (codes : List (MoveCode m))
    (hv : ValidProg (par := par) ((SymState.empty (m := m)).interp par T)
      ((codes.map MoveCode.decode).map fun μ => (μ.1.toMove T, μ.2)))
    (hclosed : ((codes.map MoveCode.decode).foldl (fun σ μ => σ.advance (d := d) μ) SymState.empty).len = 0) :
    (strandValueProgram L par T).run codes =
      value par ((codes.map MoveCode.decode).map fun μ => μ.1.toMove T) := by
  rw [value_eq_stepL par T _ hv hclosed, foldl_stepL_indep]
  simp only [strandValueProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    stepFoldProgram_run, finalValueProgram_run]

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
