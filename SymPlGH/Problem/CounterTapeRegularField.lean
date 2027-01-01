module

public import SymPlGH.Problem.CounterTapeReferenceChart
public import SymPlGH.Problem.Native.NativeRegularColumnExtension

/-!
# One exact field for the three code factors on the issued tape
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeRegularBankFactor

open SymPlGH.CopyPartition Matrix
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {U I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} (F : NativeRegularBankFactor D side colour U X)
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

/-- The original factor is a self-adjoint projection also when
its regular word has just one position. -/
theorem projection_adjoint : (F.projection control).operatorᴴ = (F.projection control).operator := by
  have adjoint (m : ℕ) :
      (F.placement.regularReferenceAt m control F.square F.braid F.adjoint F.fixed F.copyRead F.natural).operatorᴴ =
      (F.placement.regularReferenceAt m control F.square F.braid F.adjoint F.fixed F.copyRead F.natural).operator := by
    cases m with
    | zero => exact Matrix.conjTranspose_one
    | succ m =>
      exact physicalDistinctTupleProjection_adjoint (n := m) F.seed.exchange F.square F.braid F.adjoint F.fixed
          F.natural
  exact adjoint (Fintype.card X).pred

end SymPlGH.TwoSorted.NativeRegularBankFactor

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.CopyPartition SymPlGH.NativeOwner Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I U A B C : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C] {lc rc : I ↪ Fin l ⊕ Fin r}
  {Q : NativeUniformCodeModel D.residuePalette true rc D.presentation.field.complexEmbedding}
  (left : CheckerboardEncoderControl D.residuePalette false lc D.presentation.field.complexEmbedding)
  (right : NativeBankShoreData Q)
  {sources : U → PlacedCheckerboardSource D.residuePalette false true lc rc D.presentation.field.complexEmbedding}
  {one : U}
  (F₁ : NativeRegularBankFactor D true rc U A) (F₂ : NativeRegularBankFactor D true rc U B)
  (F₃ : NativeRegularBankFactor D true rc U C)

local notation "K" => D.presentation.field.K
local notation "emb" => D.presentation.field.complexEmbedding
local notation "Segment" => NativeSourceOneSegment sources one
local notation "Pass[" E "," O "]" => TypedMarkedReferenceComparison (fun _ : U => E) (fun _ : U => E)
  (fun _ => (NativeReferenceProjection.operator O)) one one
local notation "O₁" => F₁.projection right.control
local notation "O₂" => F₂.projection right.control
local notation "O₃" => F₃.projection right.control
local notation "reference" => F₁.reference.pair (F₂.reference.pair F₃.reference)
local notation "project" => (O₁).tensor ((O₂).tensor (O₃))

end SymPlGH.TwoSorted.NativeSourceOneSegment
