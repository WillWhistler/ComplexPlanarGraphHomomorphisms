module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreShapes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoBits
public import SymPlGH.Evaluation.Summation.Labelling
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram

/-!
# The codes of the values of the readings of an island core, as a program

Lemma 14.36 (the readings of the nested fold of an island core), with
the quotient lemma of Lemma 12.4 (the label of a reading read at a complete assignment, in
polynomial time).

The label of a reading of the nested fold of a core is the code of its value: the position of the value in the values
of its shape (`valueCode`). As a program on a shape and a value (`coreCoderP`), it lists the values of the shape off a
finite table of the shapes and finds the first position of the value in that list (`coreCoderProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {n : ℕ} (readers : Fin n → ℕ) (d : ℕ) {Kmax Omax : ℕ}

/-- **The bits of a value of a reading**: its codes, the code of its label and its selected word. -/
abbrev coreValueBits : BitEncoding (CoreValue readers d) :=
  prodBitEncoding (listBitEncoding (finBitEncoding d))
    (prodBitEncoding natBitEncoding (listBitEncoding (finiteTypeBitEncoding (Σ a : Fin n, Fin (readers a)))))

/-- **The bits of a shape with a value.** -/
abbrev coreShapeValueBits : BitEncoding (CoreShape Kmax Omax × CoreValue readers d) :=
  prodBitEncoding (SymPlGH.Record.Direct.finTypeBits (CoreShape Kmax Omax)) (coreValueBits readers d)

/-- **The code of a value of a shape, as a program** (`valueCode`, Section 12): the first position of the value in
the values of the shape, read off a finite table of the shapes, as an element of `Fin r`. -/
def coreCoderP (r : ℕ) (hr : 0 < r) :
    Program (CoreShape Kmax Omax × CoreValue readers d) (Fin r) (coreShapeValueBits readers d) (finBitEncoding r) :=
  (Summation.toFinProgram r hr).comp ((firstIndexFramedList (coreValueBits readers d)).comp
    ((projectSecond _ _).fanout ((ofFiniteDomain (SymPlGH.Record.Direct.finTypeBits (CoreShape Kmax Omax))
      (listBitEncoding (coreValueBits readers d)) (shapeValues readers d)).comp (projectFirst _ _))))

/-- **The program reads the code of a value of a shape**, when the values of the shape have codes below `r`. -/
theorem coreCoderProgram_run (r : ℕ) (hr : 0 < r) {ξ : CoreShape Kmax Omax} {a : CoreValue readers d}
    (ha : a ∈ shapeValues readers d ξ) (hcount : shapeCount readers d ξ ≤ r) :
    ((coreCoderP readers d r hr).run (ξ, a) : ℕ) = valueCode readers d ξ a := by
  have hlt : valueCode readers d ξ a < r := lt_of_lt_of_le (valueCode_lt readers d ha) hcount
  simp only [coreCoderP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, firstIndexFramedList_run]
  change ((Summation.toFinProgram r hr).run (valueCode readers d ξ a) : ℕ) = valueCode readers d ξ a
  rw [Summation.toFinProgram_run r hr _ hlt]

end SymPlGH.Evaluation.Odd.Record
