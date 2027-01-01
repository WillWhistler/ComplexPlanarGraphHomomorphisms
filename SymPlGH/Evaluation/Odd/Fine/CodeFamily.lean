module

public import SymPlGH.Evaluation.Odd.Fine.CodeBraid
public import SymPlGH.Evaluation.Odd.Fine.CodeDiagonal
public import SymPlGH.Evaluation.Frames.CodeFamily

/-!
# The two maximal fine codes as a code family (Lemmas 15.16 and 13.19)

See Section 14.

`FineCodeData.codeFamily`: the code family on `Bool` (`false` = `K_(D_L)`, `true` = `K_(D_R)`) whose
physical bases are the atoms of the two maximal codes and whose crossings are the code passages `σ`
of Lemma 15.16 (`FineCodeData.cross`), with every law of `Frames.CodeFamily`.
`FineCodeData.strandCarrier p`: each fine strand is a carrier of the family, passed by the codes by
the passages `γ` (`FineCodeData.pass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The fine code family** Lemma 15.16, Section 13: the atoms of the maximal codes of `D_L` and `D_R`
with the code passages of Lemma 15.16. -/
def codeFamily : Frames.CodeFamily Bool where
  X b := Fin (d.s b)
  cross := d.cross
  unitary := d.cross_unitary
  magic := d.cross_magic
  unitFlip := d.cross_unitFlip
  opposite := d.cross_opposite
  braid := d.cross_braid
  fixesCopy := d.cross_fixesCopy

/-- The points of the code of shore `b` are `Fin (s b)`. -/
@[simp] theorem codeFamily_X (b : Bool) : d.codeFamily.X b = Fin (d.s b) := rfl

/-- The crossing of the fine code family is the crossing of the codes. -/
@[simp] theorem codeFamily_cross (s t : Bool) : d.codeFamily.cross s t = d.cross s t := rfl

/-- **A fine strand is a carrier of the fine code family** (for Lemma 14.24): the codes pass it
by the passages `γ`. -/
def strandCarrier (p : Bool) : d.codeFamily.Carrier (FineProbeLabel S T p) where
  pass c := d.pass c p
  unitary c := d.pass_unitary c p
  magic c := d.pass_magic c p
  braid s t := d.pass_pass_braid s t p

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
