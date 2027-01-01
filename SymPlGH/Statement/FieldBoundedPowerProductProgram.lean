module

public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid products of bounded field powers

For a fixed exponent bound, a finite table prints the unary marker
list for each numeric exponent. The field-power and field-
product machines then multiply an arbitrarily long physical term row.
This is the arithmetic component of the radical phase check; the
separate source compiler supplies its phase and Gram terms.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

abbrev FieldBoundedPowerProductProgram.N := natBitEncoding
open FieldBoundedPowerProductProgram
abbrev FieldBoundedPowerProductProgram.Markers := listBitEncoding unitBitEncoding
noncomputable abbrev FieldBoundedPowerProductProgram.Term (P : Presentation d) :=
  prodBitEncoding P.bitEncoding N

/-- Fixed exponent lookup, with an empty default outside the bound.
All semantic clients supply a strict bound before using exactness. -/
noncomputable def boundedPowerMarkersProgram
    (bound : ℕ) : Program ℕ (List Unit) N Markers :=
  fixedFiniteValueTableProgram N Markers
    (List.range bound) (fun exponent =>
      List.replicate exponent ()) []

/-- Below the bound, the markers program writes one marker per unit of the exponent. -/
theorem boundedPowerMarkersProgram_canonical
    (bound exponent : ℕ) (hbound : exponent < bound) :
    (boundedPowerMarkersProgram bound).run exponent =
      List.replicate exponent () := by
  exact fixedFiniteValueTableProgram_mem N Markers
    (List.range bound)
    (fun value => List.replicate value ()) []
    exponent (List.mem_range.mpr hbound)

/-- Evaluate one physically supplied field value and bounded numeric
exponent by a unary marker row and the checked field-power machine. -/
noncomputable def Presentation.fieldBoundedPowerTermProgram
    (bound : ℕ) :
    Program (P.K × ℕ) P.K (Term P) P.bitEncoding := by
  let value : Program _ P.K (Term P) P.bitEncoding :=
    projectFirst P.bitEncoding N
  let exponent : Program _ ℕ (Term P) N :=
    projectSecond P.bitEncoding N
  let markers : Program _ (List Unit) (Term P) Markers :=
    (boundedPowerMarkersProgram bound).comp exponent
  exact P.fieldPowerMarkersProgram.comp
    (value.fanout markers)

/-- Below the bound, the power term program computes the power. -/
theorem Presentation.fieldBoundedPowerTermProgram_canonical
    (bound : ℕ) (value : P.K) (exponent : ℕ)
    (hbound : exponent < bound) :
    (P.fieldBoundedPowerTermProgram bound).run
      (value, exponent) = value ^ exponent := by
  simp only [fieldBoundedPowerTermProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    P.fieldPowerMarkersProgram_run,
    boundedPowerMarkersProgram_canonical
      bound exponent hbound,
    List.length_replicate]

/-- Multiply a physically framed list of bounded field powers in
standard polynomial time over the fixed presented number field. -/
noncomputable def Presentation.fieldBoundedPowerProductProgram
    (bound : ℕ) :
    Program (List (P.K × ℕ)) P.K
      (listBitEncoding (Term P)) P.bitEncoding :=
  P.fieldListProduct.comp
    (mapFramedList (P.fieldBoundedPowerTermProgram bound))

/-- When all exponents are below the bound, the program computes the product of the powers. -/
theorem Presentation.fieldBoundedPowerProductProgram_exact
    (bound : ℕ) (terms : List (P.K × ℕ))
    (hbounded : ∀ term ∈ terms, term.2 < bound) :
    (P.fieldBoundedPowerProductProgram bound).run terms =
      (terms.map fun term => term.1 ^ term.2).prod := by
  simp only [Presentation.fieldBoundedPowerProductProgram,
    Program.comp_run, P.fieldListProduct_run,
    mapFramedList_run]
  congr 1
  apply List.map_congr_left
  intro term hterm
  exact P.fieldBoundedPowerTermProgram_canonical
    bound term.1 term.2 (hbounded term hterm)

end SymPlGH.Statement
