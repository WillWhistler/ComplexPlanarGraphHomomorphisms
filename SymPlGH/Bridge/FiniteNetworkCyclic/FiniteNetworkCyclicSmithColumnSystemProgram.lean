module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnRowProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSystem
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid cyclic column addition on a complete system

The fixed-modulus standard TM2 reads the scalar and both column
indices as binary controls. It maps the checked sparse row writer
over every framed equation and retains the unary dimension field.
Each source term pays for one appended target term.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev Term := prodBitEncoding N N
private abbrev Terms := listBitEncoding Term
private abbrev Row := prodBitEncoding Terms N
private abbrev Rows := listBitEncoding Row
private abbrev Control := prodBitEncoding (prodBitEncoding N N) N
private noncomputable abbrev Input :=
  prodBitEncoding Control sizedSystemEncoding

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
