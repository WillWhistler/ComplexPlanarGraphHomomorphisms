module

public import SymPlGH.Problem.Native.NativeBankRegularReference
public import SymPlGH.Problem.Native.NativeRegularBundleProjection
public import SymPlGH.Core.Physical.PhysicalRegularOrderedUnit
public import SymPlGH.Core.JointTransparentCablePoint

/-!
# A regular code factor on either original bank

The one-position factor uses its occupied identity. Longer factors
use the fixed field table from the original COPY tests. Both source
rails of a selected current are retained on the original cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCodeDiagramPlacement

open SymPlGH CopyPartition Matrix
open scoped Matrix

section Operations

variable {C : Type} [Fintype C] [DecidableEq C] {S : CodeDiagramSeed C}
  (square : S.exchange * S.exchange = 1) (braid : SatisfiesAdjacentBraid S.exchange)
  (self : S.exchangeᴴ = S.exchange)
  (fixed : ∀ c p, S.exchange p (fun _ => c) = if p = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality S.exchange)

/-- The COPY of a positive-length original code word uses the
original grouping exchange whenever more than one site is present. -/
def bankReferenceCopy (last : ℕ) :
    Matrix ((Fin (last+1) → C) × (Fin (last+1) → C)) (Fin (last+1) → C) ℂ :=
  match last with
  | 0 => (interleavedCableCopy (C := C) 1).submatrix (Fin.appendEquiv 1 1) id
  | m+1 => physicalCableCopy (n := m) S.exchange square braid

/-- The transparent unit of the occupied code word. -/
def bankReferenceUnit (last : ℕ) : Matrix (Fin (last+1) → C) Unit ℂ :=
  match last with
  | 0 => Matrix.of fun _ _ => 1
  | m+1 => physicalRegularProductUnit (n := m) S.exchange square braid self fixed natural

end Operations

variable {l r width : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Nonempty C]
  {side codeSide : Bool} {colour : I ↪ Fin l ⊕ Fin r} {S : CodeDiagramSeed C}
  (A : NativeCodeDiagramPlacement R codeSide width emb S)

/-- The regular projection at a positive length uses the exact
occupied identity or the original finite field COPY tests. -/
def regularReferenceAt (last : ℕ) (control : CheckerboardEncoderControl R side colour emb)
    (square : S.exchange * S.exchange = 1) (braid : SatisfiesAdjacentBraid S.exchange)
    (self : S.exchangeᴴ = S.exchange)
    (fixed : ∀ c x, S.exchange x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
    (copy : CodeDiagramWord.CopyRead S) (natural : SatisfiesCopyNaturality S.exchange) :
    NativeReferenceProjection (A.occupiedReference (last+1)) :=
  match last with
  | 0 => NativeReferenceProjection.identity (A.occupiedReference 1)
  | m+1 => A.regularReferenceProjection (m := m) square braid self fixed copy control.mirror
      control.conjugate
      (fun x y => emb.injective ((control.edge x y).trans (control.compatible _).symm))
      (fun k x => emb.injective ((control.left k x).trans (control.compatible _).symm))
      (fun k x => emb.injective ((control.right k x).trans (control.compatible _).symm))
      control.compatible natural

end SymPlGH.TwoSorted.NativeCodeDiagramPlacement

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix

variable {l r width : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I C U : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype C] [DecidableEq C] [Nonempty C]
  {side codeSide : Bool} {colour : I ↪ Fin l ⊕ Fin r} {start stop : U}
  {S : CodeDiagramSeed C}

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "site" => (fun _ : Fin 1 => side)
local notation "word" => (fun _ : Fin (width*1) => codeSide)

variable {Q : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData Q) (x : B.Label)
  (A : NativeCodeDiagramPlacement D.residuePalette codeSide width D.presentation.field.complexEmbedding S)

local notation "J" => (Matrix.submatrix (A.inclusion 1) id (Equiv.symm (oneCodeIndex C)))
local notation "Probe" => NativeProbePlacement (I := I) (D := C) pal colour emb side word J
local notation "Code[" i "]" => (NativeCodeDiagramPlacement.occupiedReference A i)
local notation "bankPass[" V "]" => D.bankLetterCodePassage B x A (start := start) (stop := stop) V

end SymPlGH.TwoSorted.FramedProductData
