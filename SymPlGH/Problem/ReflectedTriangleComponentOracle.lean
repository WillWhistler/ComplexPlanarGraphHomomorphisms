module

public import SymPlGH.Problem.Paid.PaidClassReturnMaskPalette
public import SymPlGH.Problem.ChargedClassTriangle
public import SymPlGH.Problem.Source.SourceTypedEntryProducts
public import SymPlGH.Problem.Paid.PaidPlacedUnitLevel
public import SymPlGH.Problem.BoundaryFrameCoefficientExtension
public import SymPlGH.Problem.Balanced.BalancedClassFiniteQuery
public import SymPlGH.Problem.Mixed.MixedTriangleFiniteQuery
public import SymPlGH.Problem.Balanced.BalancedComponentQueries
public import SymPlGH.Problem.ClassReturnPaidExtensions
public import SymPlGH.Problem.ConjugateClosedExtension

@[expose] public section

attribute [local simp] Function.swap

/-!
# A joint oracle for the direct triangles, their mirrors and the distance points

One exact conjugation-closed field supports the whole finite palette.
The original typed query pays the distance labels, the charged
adjoints and the normalized return on the same domain. The
component compiler then uses the literal direct and reflected words.
-/

noncomputable section

namespace SymPlGH.GHStatement.TwinSplitDatum

open PlanarCounting.Statement
open SymPlGH.MixedTriangles SymPlGH.MixedRootedClass SymPlGH.SheetSelector
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {Q W I : Type} {q m b u d a z : ℕ} {P : Presentation q}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}
variable {D : TwinSplitDatum P m}
variable {M : Fin b → Matrix (Fin q) (Fin q) P.field.K}
variable {U : Fin u → Fin q → P.field.K}
variable {domains : Fin d → Set (Fin q)} {B : Fin b → Fin d → Fin d → Prop}
variable {T : Fin u → Fin d → Prop} {tag : Fin d} {t : ℕ}
variable {V mate : Matrix (Fin m) (Fin m) P.field.K} {part : Fin m → I}

namespace ClassReturnMaskPalette

end ClassReturnMaskPalette

end SymPlGH.GHStatement.TwinSplitDatum
