module

public import SymPlGH.Core.Finite.FiniteProductInverseCompatibility
public import SymPlGH.Problem.Actual.ActualFullDomainPayment
public import SymPlGH.Problem.ChargedNormalizedReturn
public import SymPlGH.Problem.Paid.PaidReturnSeries
public import SymPlGH.Problem.ChargedClassTriangle
public import SymPlGH.Problem.Paid.PaidBinarySupport
/-!
# One typed palette for a class return and its support mask

The original charged tables, the normalized return and the binary
class equality stay available in the same language. This permits
mixed triangles with arbitrary occurrences of the earlier labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.TwinSplitDatum

open SymPlGH.SheetSelector
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped Matrix

variable {Q W : Type} {q m b u dt : ℕ} {P : Presentation q}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}
variable {I : Type}

/-- The paid language that contains the charged pair and the two
neutral labels, with the original binary labels and policies retained. -/
structure ClassReturnMaskPalette
    (D : TwinSplitDatum P m)
    (M : Fin b → Matrix (Fin q) (Fin q) P.field.K) (U : Fin u → Fin q → P.field.K)
    (domains : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop)
    (T : Fin u → Fin dt → Prop) (tag : Fin dt) (t : ℕ)
    (V A : Matrix (Fin m) (Fin m) P.field.K) (part : Fin m → I)
    (qbits : SymPlGH.BitEncoding Q) (wbits : SymPlGH.BitEncoding W) (oracle : Q → W) where
  size : ℕ
  tables : Fin size → Matrix (Fin q) (Fin q) P.field.K
  rules : Fin size → Fin dt → Fin dt → Prop
  keep : Fin b → Fin size
  forward : Fin size
  mate : Fin size
  normal : Fin size
  mask : Fin size
  retained : ∀ i, tables (keep i) = M i ∧ rules (keep i) = B i
  forwardRead : tables forward = D.chargedEdge t V
  mateRead : tables mate = D.chargedEdge t A
  normalRead : tables normal = (normalizedClassReturn (P := P) (V * A)).submatrix D.classOf D.classOf
  maskRead : tables mask = classComponentMask D part
  forwardAt : rules forward tag tag
  mateAt : rules mate tag tag
  normalAt : rules normal tag tag
  maskAt : rules mask tag tag
  access : DomainProductQuery P.field.planarHomBasis tables U (fun _ => 1)
    domains rules T qbits wbits oracle

end SymPlGH.GHStatement.TwinSplitDatum
