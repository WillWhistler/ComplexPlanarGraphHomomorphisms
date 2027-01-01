module

public import SymPlGH.Evaluation.Odd.Record.Compiler
public import SymPlGH.Problem.BlackFace.BlackFaceEdgelessRouting
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# The factor `q^{n_E/2}`

See Section 15. The program reads the edge list of a connected input, replaces every edge by the fixed
root and multiplies the list in the record field (`Presentation.fieldListProduct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

/-- The fielded input underlying a context. -/
def contextInputProgram (ι : D.presentation.field.K →ₐ[ℚ] L.K) :
    Program (OddContext D period ι) (FieldedInput (recordPresentation D ι))
      (oddContextBits D period ι) (fieldedInputBits (recordPresentation D ι)) :=
  (Program.eraseSubtype _ _).comp ((Program.eraseSubtype _ _).comp
    ((Program.eraseSubtype _ _).comp (Program.eraseSubtype _ _)))

/-- **The factor program** `x ↦ root^{n_E}` (Section 15). -/
def factorProgram (ι : D.presentation.field.K →ₐ[ℚ] L.K) (root : L.K) :
    Program (OddContext D period ι) L.K (oddContextBits D period ι) (fieldBits L) :=
  let edges := GraphCode.edgeRowsProgram.comp
    (PlaneInput.publicToNumericProgram.comp
      ((fieldedGraphProgram (recordPresentation D ι)).comp (contextInputProgram ι)))
  L.toValueCodecPresentation.fieldListProduct.comp
    ((mapFramedList (constant (prodBitEncoding natBitEncoding natBitEncoding) (fieldBits L) root)).comp
      edges)

/-- The factor program returns the root to the power of the number of edges. -/
theorem factorProgram_run (ι : D.presentation.field.K →ₐ[ℚ] L.K) (root : L.K)
    (x : OddContext D period ι) : (factorProgram ι root).run x = root ^ edgeCount x := by
  change (List.map (fun _ => root) _).prod = _
  rw [List.map_const', List.prod_replicate]
  rfl

end SymPlGH.Evaluation.Odd.Record
