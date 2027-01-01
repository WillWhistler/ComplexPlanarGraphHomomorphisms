module

public import SymPlGH.Problem.Native.NativeLiftedPaidColumn
public import SymPlGH.Problem.Native.NativeCopyColumnAlgebraic
public import SymPlGH.Problem.Native.NativeThreeCodeBank
public import SymPlGH.Problem.Native.NativeRegularBundleProjection
public import SymPlGH.Problem.Native.NativePaidOccupiedFieldMatrix
public import SymPlGH.Problem.ReferenceFieldCoefficients
public import SymPlGH.Problem.ConjugateClosedExtension

/-!
# Read the selected regular column of the original paid tape
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH.Record (exactOpeningAdjoint)
open SymPlGH.GHStatement (conjugateClosedExactFieldConj conjugateClosedExactFieldConj_complex)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding
local notation "K" => P.field.K

namespace NativeReferenceChart

variable {A B : NativeReferenceChart R P.field.complexEmbedding}

end NativeReferenceChart

namespace TypedMarkedReferenceComparison

variable {A : NativeReferenceChart R P.field.complexEmbedding} (O : NativeReferenceProjection A)
  {Source : Type} {start stop : Source}
  (G : TypedMarkedReferenceComparison (fun _ => A) (fun _ => A) (fun _ => O.operator) start stop)

local notation "X" => G.carrier.Label
local notation "Y" => A.Label
local notation "carrier" => G.carrier.cut
local notation "code" => A.cut
local notation "ProjectIn" => orderedFieldTensor O.table (carrier).fieldIdentity
local notation "ProjectOut" => orderedFieldTensor (carrier).fieldIdentity O.table

variable (E : ExactFieldPresentation) (lift : P.field.K →ₐ[ℚ] E.K)
  (keep : ∀ z : P.field.K, E.complexEmbedding (lift z) = P.field.complexEmbedding z)
  (conjugate : E.K →+* E.K)
  (compatible : ∀ z, E.complexEmbedding (conjugate z) = star (E.complexEmbedding z))
  (columns : Matrix (Fin A.width → Fin l ⊕ Fin r) A.Label E.K)
  (fixed : columns.map E.complexEmbedding = (A.cut.gauge : ℂ) • A.cut.chart)
  (rows : G.carrier.cut.FieldBasisColumns)

end TypedMarkedReferenceComparison

end SymPlGH.TwoSorted
