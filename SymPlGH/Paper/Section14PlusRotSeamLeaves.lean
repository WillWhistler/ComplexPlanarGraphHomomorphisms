module

public import SymPlGH.Paper.Section14PlusRotSeamDLeaves

/-!
# The variables of the disc of a rotated form with the seams are keyed (Lemma 14.36, with Lemma 14.43)

The disc of the map of a rotated form with the seams (`rotMapDisc'`) has, between the wraps by its ports, at each seam
of each side that is a map `β`, the adjoint of the inclusion of the current on that segment and the inclusion, at the
counters of the adjoint and of the inclusion of the side (`seamJA`, `seamJI`); the reader at the source of the
inclusion reads the current. The variables of the term of the disc are keyed by `rotDiscKeysS` with these counters
(`rotDiscKeysS_ok`, from `rotDiscKeysS_ok'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- The counter of the adjoint at a seam: that of the adjoint of the inclusion of the side. -/
abbrev seamJA : Bool → ℕ → ℕ := seamCtrA

/-- The counter of the inclusion at a seam: that of the inclusion of the side. -/
abbrev seamJI : Bool → ℕ → ℕ := seamCtrI

/-- **The variables of the disc of the map of a rotated form with the seams are keyed by `rotDiscKeysS`**
(`RotDiscLeavesOKWith` at `rotMapDisc'`, at the legs of the discs). -/
theorem rotDiscKeysS_ok (cands : Bool → List Letter) :
    RotDiscLeavesOKWith Cat K r (Record.discLeg Cat K r) (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K
        (r.exprLegs K))
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamJA seamJI) :=
  rotDiscKeysS_ok' Cat K r cands

end SymPlGH.Paper.Section14Record
