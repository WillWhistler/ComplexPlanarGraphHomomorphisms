module

public import SymPlGH.Problem.Native.NativeCoringFineRead
public import SymPlGH.Problem.Native.NativeRecordReferenceProjection

/-!
# Read the paid regular unit on the original occupied cut

The original nullary placement has an actual field scale. The
fixed regular projection acts on its occupied coordinates
before the ordinary algebra unit is read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeReferenceProjection

open Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {A : NativeReferenceChart R emb} (O : NativeReferenceProjection A)
  {Reg : Type*} [Ring Reg] [Algebra P.field.K Reg]

local notation "K" => P.field.K
local notation "Out" => PortState P A.width
local notation "Empty" => (NativePacketCut.empty R emb)

end SymPlGH.TwoSorted.NativeReferenceProjection
