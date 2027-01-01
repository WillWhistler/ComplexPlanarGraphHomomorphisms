module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Products of transports read on other coordinates (Lemma 15.17 of the base change)

* `CopyWords`: the words over the alphabet of all the shores;
* `copyTransport_mul_submatrix`: the transport of `p` after that of `κ`, both read through bijections of the
  coordinates, is the transport of `κ ≫ p` read through them (`copyTransport_comp`);
* `copyTransport_tie`: the transport of a tie of maps of words: if `κ ≫ p = φ` and the transport of `φ` agrees with
  `E` after `M`, so does the transport of `p` after that of `κ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FVacY Notation.FObjY

/-- **The words over the alphabet of all the shores.** -/
abbrev CopyWords := Detectors.Alpha.AWords (FObjY)

/-- **The transport of `p` after that of `κ`, read through bijections of the coordinates, is the transport of `κ ≫ p`
read through them.** -/
theorem copyTransport_mul_submatrix {A B : Detectors.Alpha.AWords (FObjY)} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (p : B ⟶ A) (κ : A ⟶ B) (eA : I ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y A))
    (eB : J ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y B)) :
    (copyTransport Y p).submatrix eA eB * (copyTransport Y κ).submatrix eB eA =
      (copyTransport Y (κ ≫ p)).submatrix eA eA :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    (congrArg (fun M => M.submatrix eA eA) (copyTransport_comp Y κ p).symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
