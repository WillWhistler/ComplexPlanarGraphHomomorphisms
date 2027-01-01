module

public import SymPlGH.Problem.ClassReturnPaletteTransport
public import SymPlGH.Problem.Source.SourceDomainAdjointFamily
public import SymPlGH.Problem.SheetPowerPayment

@[expose] public section

attribute [local simp] Function.swap

/-!
# Distance points and adjoints in a paid return language

Finite families of distance specializations and reversed conjugate
edges retain the original charged pair and both neutral return labels.
Torsion of the endpoint amplitudes makes the physical adjoint read
the class adjoint with the original charge convention.
-/

noncomputable section

namespace SymPlGH.GHStatement.TwinSplitDatum

open PlanarCounting.Statement
open SymPlGH.SheetSelector SymPlGH.TypedPendant
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open scoped Matrix

variable {q m : ℕ} {P : Presentation q} (D : TwinSplitDatum P m)

variable {Q W I : Type} {b u d : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}
variable {D : TwinSplitDatum P m}
variable {M : Fin b → Matrix (Fin q) (Fin q) P.field.K} {U : Fin u → Fin q → P.field.K}
variable {domains : Fin d → Set (Fin q)} {B : Fin b → Fin d → Fin d → Prop}
variable {T : Fin u → Fin d → Prop} {tag : Fin d} {t : ℕ}
variable {V mate : Matrix (Fin m) (Fin m) P.field.K} {part : Fin m → I}

namespace ClassReturnMaskPalette

end ClassReturnMaskPalette

end SymPlGH.GHStatement.TwinSplitDatum
