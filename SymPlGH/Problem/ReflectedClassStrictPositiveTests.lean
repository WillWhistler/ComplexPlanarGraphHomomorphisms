module

public import SymPlGH.Problem.ReflectedTriangleComponentOracle
public import SymPlGH.Problem.Paid.PaidStrictMixedPositiveTests

@[expose] public section

attribute [local simp] Function.swap

/-!
# The paid strict chart of a reflected return component

The normalized return is already an available neutral label.
Its restriction fixes the common cube for positive symmetric
tests of the entire reflected class palette, with coincident
weights allowed in the return.
-/

noncomputable section

namespace SymPlGH.GHStatement.TwinSplitDatum.ClassReturnMaskPalette

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.IsingProbes SymPlGH.MixedRootedClass
open PlanarHom.Boolean (Cube tensor)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {I : Type} [Fintype I] {h q m b u d a z e : ℕ} {P : Presentation q}
variable {D : TwinSplitDatum P m}
variable {M : Fin b → Matrix (Fin q) (Fin q) P.field.K} {U : Fin u → Fin q → P.field.K}
variable {domains : Fin d → Set (Fin q)} {B : Fin b → Fin d → Fin d → Prop}
variable {T : Fin u → Fin d → Prop} {tag : Fin d} {t : ℕ}
variable {V mate : Matrix (Fin m) (Fin m) P.field.K} {part : Fin m → I}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

end SymPlGH.GHStatement.TwinSplitDatum.ClassReturnMaskPalette
