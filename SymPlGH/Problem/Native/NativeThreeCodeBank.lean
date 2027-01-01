module

public import SymPlGH.Problem.Native.NativePositiveBankRegularReference
public import SymPlGH.Problem.Native.NativeThreeCodeSectors

/-!
# The three regular code factors of an original bank current

The occupied code charts and their one-site probes are fixed
before the bank label is read. The three projections have the
code cardinalities, and the two original rails use the same
selected current support for every code.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {U C : Type} [Fintype C] [DecidableEq C] [Nonempty C]

/-- Original fixed-chart data for one code of the regular bundle.
The five-rail test is on the physical boundary of this code and
the selected bank shore. -/
structure NativeRegularBankFactor (D : FramedProductData P R) (side : Bool)
    (colour : I ↪ Fin l ⊕ Fin r) (U C : Type) [Fintype C] [DecidableEq C] where
  width : ℕ
  shore : Bool
  seed : CodeDiagramSeed C
  placement : NativeCodeDiagramPlacement D.residuePalette shore width D.presentation.field.complexEmbedding seed
  probes : U → NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side
    (fun _ : Fin (width*1) => shore)
    (Matrix.submatrix (placement.inclusion 1) id (Equiv.symm (oneCodeIndex C)))
  exchange : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
    (fun _ : Fin (width*1) => shore) (fun _ : Fin (width*1) => shore)
    (Matrix.submatrix (placement.inclusion 1) id (Equiv.symm (oneCodeIndex C)))
    (Matrix.submatrix (placement.inclusion 1) id (Equiv.symm (oneCodeIndex C)))
  exchangeRead : exchange.exchange.submatrix (twoCodeIndex C) (twoCodeIndex C) = seed.exchange
  square : seed.exchange * seed.exchange = 1
  braid : SatisfiesAdjacentBraid seed.exchange
  adjoint : seed.exchangeᴴ = seed.exchange
  fixed : ∀ c x, seed.exchange x (fun _ => c) = if x = (fun _ => c) then 1 else 0
  copyRead : CodeDiagramWord.CopyRead seed
  natural : SatisfiesCopyNaturality seed.exchange
  finite : (ResidueBoundaryGadget.rays D.residuePalette
    (operatorContour
      (fiveRailWord (fun _ : Fin (width*1) => shore) (fun _ : Fin (width*1) => shore) (fun _ : Fin 1 => side))
      (fiveRailWord (fun _ : Fin (width*1) => shore) (fun _ : Fin (width*1) => shore) (fun _ : Fin 1 => side)))).Finite

namespace NativeRegularBankFactor

variable {D : FramedProductData P R} (F : NativeRegularBankFactor D side colour U C)

/-- The regular word uses exactly one copy per code coordinate. -/
def reference : NativeReferenceChart D.residuePalette D.presentation.field.complexEmbedding :=
  F.placement.occupiedReference ((Fintype.card C).pred + 1)

/-- The simultaneous projection is read on the original word. -/
def projection (control : CheckerboardEncoderControl D.residuePalette side colour
    D.presentation.field.complexEmbedding) : NativeReferenceProjection F.reference :=
  F.placement.regularReferenceAt (Fintype.card C).pred control
    F.square F.braid F.adjoint F.fixed F.copyRead F.natural

variable {start stop : U}

end NativeRegularBankFactor

namespace FramedProductData

variable {D : FramedProductData P R} {start stop : U}
  {A B C : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C] [Nonempty C]
  {Q : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (T : NativeBankShoreData Q) (x : T.Label)
  (F : NativeRegularBankFactor D side colour U A) (G : NativeRegularBankFactor D side colour U B)
  (H : NativeRegularBankFactor D side colour U C)

end FramedProductData

end SymPlGH.TwoSorted
