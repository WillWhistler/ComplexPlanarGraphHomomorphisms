module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandPass
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transported adjoint passage of the strand through a word in the wire, in the chart of all the shores
(Lemmas 15.17 and 15.16)

Lemma 15.17 (at the pair of the cell the transported lift is the lift).

* `carriedAt_pair₀_of_adjoint`, `carriedAt_pair₀_adjoint`: **a map carried to the pair of the cell has its adjoint
  carried** (`copyTransport_adjoint_of`: the transport of the adjoint of a map of copy words is the adjoint of its
  transport);
* `carriedAt_pair₀_strandAdj_wire`: **the adjoint passage of the strand of the vacuum lift `x` through the word of a
  list in the wire is carried to the pair of the cell** (the adjoint of `carriedAt_pair₀_strandPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.FamY Notation.StrandY_2 Notation.CTY Notation.CTadjY Notation.EDagY Notation.AWY Notation.UcY

/-- **A map carried to the pair of the cell has its adjoint carried**, for any maps whose transports are the
adjoints of the transports of the carried pair. -/
theorem carriedAt_pair₀_of_adjoint {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {h : UcY[cellPair₀ Y, U] ⟶ UcY[cellPair₀ Y, W]} (g' : W ⟶ U) (h' : UcY[cellPair₀ Y, W] ⟶ UcY[cellPair₀ Y, U])
    (hc : CarriedAt Y (cellPair₀ Y) g h) (hg : (CTY) g' = ((CTY) g)ᴴ)
    (hh : copyTransport Y h' = (copyTransport Y h)ᴴ) : CarriedAt Y (cellPair₀ Y) g' h' := by
  have e := (carriedAt_pair₀_iff Y g h).mp hc
  refine (carriedAt_pair₀_iff Y g' h').mpr ?_
  rw [hh, hg, ← e, Matrix.conjTranspose_submatrix]

open scoped Notation.FAlphY

/-- **The transport of a map of copy words whose underlying map is the adjoint of another's is the adjoint of the
transport.** -/
theorem copyTransport_adjoint_of {A B : CopyWords Y} (f : A ⟶ B) (f' : B ⟶ A)
    (hf : f'.hom = (ReadWords.dagger _ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one
      Y.O.res)))).adjoint f.hom) :
    copyTransport Y f' = (copyTransport Y f)ᴴ := by
  have e := (Detectors.Alpha.Realized.realize_adjoint (FAlphY) f.hom).symm
  have a := copyTransportE_adjoint Y ((FAlphY).realize f.hom)
  exact (congrArg (fun φ => copyTransportE Y ((FAlphY).realize φ)) hf).trans ((congrArg (copyTransportE Y) e).trans a)

/-- **A map carried to the pair of the cell has its adjoint carried.** -/
theorem carriedAt_pair₀_adjoint {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {h : UcY[cellPair₀ Y, U] ⟶ UcY[cellPair₀ Y, W]} (g' : W ⟶ U) (h' : UcY[cellPair₀ Y, W] ⟶ UcY[cellPair₀ Y, U])
    (hc : CarriedAt Y (cellPair₀ Y) g h) (hg : g' = (AWY).adjoint g)
    (hh : h'.hom = (ReadWords.dagger _ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one
      Y.O.res)))).adjoint h.hom) : CarriedAt Y (cellPair₀ Y) g' h' :=
  carriedAt_pair₀_of_adjoint Y g' h' hc ((congrArg (CTY) hg).trans ((CTadjY) g)) (copyTransport_adjoint_of Y h h' hh)

/-- **The adjoint passage of the strand of the vacuum lift `x` through the word of a list in the wire is carried to
the pair of the cell** (the adjoint of `carriedAt_pair₀_strandPass`). -/
theorem carriedAt_pair₀_strandAdj_wire (x : Bool) (l : List Bool) :
    CarriedAt Y (cellPair₀ Y) (detectorPassAdj (StrandY x) (wireListWord Y l))
      (copyStrandPassFAdj Y x (copyWordAt Y (cellPair₀ Y) (wireListWord Y l))) := by
  have k := carriedAt_pair₀_strandPass Y x l
  exact carriedAt_pair₀_adjoint Y _ _ k rfl rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
