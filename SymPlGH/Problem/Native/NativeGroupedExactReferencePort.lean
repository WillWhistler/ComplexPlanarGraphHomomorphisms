module

public import SymPlGH.Core.JointTransparentCablePoint
public import SymPlGH.Problem.Native.NativeThreeCodeOperations
public import SymPlGH.Problem.Native.NativeJointReferencePassage
public import SymPlGH.Problem.Native.NativeCodePowerPassage
public import SymPlGH.Problem.Native.NativePaidExactReferencePort

/-!
# The exact port of the original mixed reference word

The three marked passages use one original carrier. The same
marked COPYs and mixed exchanges give the COPY square after the
fixed regular read. The exchanged and unexchanged port orders
are the ones retained by the paid table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {A B C X : NativeReferenceChart R emb}
  {f : Matrix (X.Label × A.Label) (A.Label × X.Label) ℂ}
  {g : Matrix (X.Label × B.Label) (B.Label × X.Label) ℂ}
  {h : Matrix (X.Label × C.Label) (C.Label × X.Label) ℂ}
  (left : (A.cut.tensor X.cut).PaidMap (X.cut.tensor A.cut) f)
  (middle : (B.cut.tensor X.cut).PaidMap (X.cut.tensor B.cut) g)
  (right : (C.cut.tensor X.cut).PaidMap (X.cut.tensor C.cut) h)
  (OA : NativeReferenceProjection A) (OB : NativeReferenceProjection B) (OC : NativeReferenceProjection C)
  {a : Matrix (A.Label × A.Label) A.Label ℂ} {b : Matrix (B.Label × B.Label) B.Label ℂ}
  {c : Matrix (C.Label × C.Label) C.Label ℂ}
  {ab : Matrix (B.Label × A.Label) (A.Label × B.Label) ℂ}
  {ac : Matrix (C.Label × A.Label) (A.Label × C.Label) ℂ}
  {bc : Matrix (C.Label × B.Label) (B.Label × C.Label) ℂ}
  {u : Matrix A.Label Unit ℂ} {v : Matrix B.Label Unit ℂ} {w : Matrix C.Label Unit ℂ}
  (F : ExactFieldPresentation) (lift : P.field.K →+* F.K)
  (readLift : ∀ z, F.complexEmbedding (lift z) = emb z)
  (conjugate : F.K →+* F.K)
  (compatible : ∀ z, F.complexEmbedding (conjugate z) = star (F.complexEmbedding z))

local notation "R₀" => A.pair (B.pair C)
local notation "Colour" => Fin l ⊕ Fin r
local notation "χ" => F.complexEmbedding
local notation "P₀" => OA.operator ⊗ₖ (OB.operator ⊗ₖ OC.operator)
local notation "T₀" => referenceBundlePass f (referenceBundlePass g h)
local notation "C₀" => groupedReferenceCopy a (groupedReferenceCopy b c bc) (referenceCarrierWordPass ab ac)
local notation "ports" => left.referenceThroughBundle (middle.referenceThroughBundle right)

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
